// SPDX-License-Identifier: Apache-2.0
//! Arrival, required and slack search over a delay-calculated graph, for one clock — propagated,
//! or ideal (launched at its edge, captured with no network latency) — with input and output delays, setup checks and common-path pessimism removal (CRPR).
//!
//! Stages in order: [`Search::find_arrivals`] (per vertex in level order: fanin paths, CRPR
//! pruning, seeds), [`Search::find_requireds`] (per vertex in reverse level order: fanout paths,
//! then the endpoint's path ends), and the slack reads [`Search::vertex_slack`] /
//! [`Search::net_slack`].
//!
//! Rules kept here:
//! - a vertex holds one PATH per TAG; a tag is (transition, min/max, clock edge, is-clock, CRPR
//!   clock vertex). Paths are ordered by transition, min/max, clock-edge index
//!   (none first), data before clock, then the CRPR clock vertex's id — and every fold over a
//!   vertex's paths runs in that order, because every comparison is fuzzy ([`crate::fuzzy`]);
//! - arrivals are `float` sums `from + arc delay`; requireds `float` differences `to − arc delay`;
//!   a path's slack is `required − arrival` (max);
//! - a clock tag entering a register clock pin over an arc whose min and max delays are fuzzily
//!   equal records the DRIVING path as its CRPR clock path, and a clock-to-Q launch keeps it — so launched data tags are distinguished by the clock net's driver, not by each flop;
//! - a setup check's required gains the CRPR credit: the capture clock path backed up to the first
//!   pin the launch clock path has (either transition), the smaller of the two `|max − min|` there.

use std::collections::HashMap;

use crate::graph::{EdgeKind, Graph};
use crate::liberty::{Role, MAX, MIN};
use crate::sdc::{PortDelay, Sdc, States, ACCT_HOLD, ACCT_LATCH_SETUP, ACCT_SETUP};

/// The min/max initial value (`INF` = 1e30).
pub(crate) const INF: f32 = 1e30;

/// A slack with no path: [`INF`].
pub const INF_SLACK: f32 = INF;

/// A tag's CRPR clock path: the vertex (its id orders tags) and that path's own tag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CrprPath {
    pub vertex: usize,
    pub rf: usize,
    pub mm: usize,
    pub clk_edge: usize,
}

/// [`Tag::key`]: transition, min/max, clock edge, is-clock, segment start, CRPR vertex id, states.
pub(crate) type TagKey = (usize, usize, i64, bool, bool, i64, (u32, u64));

/// What a [`Tag`] says.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TagData {
    pub rf: usize,
    pub mm: usize,
    /// The clock edge (index = its transition: one clock), none for an unclocked path.
    pub clk_edge: Option<usize>,
    pub is_clock: bool,
    pub crpr: Option<CrprPath>,
    /// The path delays the path is under (`Tag::states`).
    pub states: States,
    /// `ClkInfo::latency` as bits: an ideal clock's network latency set on a pin of its network
    /// (`set_clock_latency`), carried from that pin on. Part of the tag's identity (`Tag::cmp`),
    /// never of its match (`Tag::matchCmp`): paths that differ only in it merge.
    pub latency: u32,
    /// `Tag::isSegmentStart`: an unclocked path seeded at a register clock pin no clock reaches
    /// (it alone launches through the register's clock-to-Q).
    pub segment_start: bool,
}

/// A path's tag: one of the [`TagData`] held once each, and read through this (`Search::findTag`:
/// the reference's tags are a set, and a path has an index into it). A design has few tags and
/// each vertex several paths, every one naming two tags — its own and its fanin path's — so the
/// tags written out were most of a path. Two tags are equal when they are the same entry.
///
/// The set is the process's and entries are never let go, as the reference's are kept until its
/// search is deleted.
#[derive(Clone, Copy)]
pub struct Tag(&'static TagData);

/// The tags' hash: a multiply and rotate per word, for a key read per arc of the search.
#[derive(Default, Clone, Copy)]
struct TagHasher(u64);

impl std::hash::Hasher for TagHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.write_u64(u64::from(*b));
        }
    }
    fn write_u8(&mut self, n: u8) {
        self.write_u64(u64::from(n));
    }
    fn write_u32(&mut self, n: u32) {
        self.write_u64(u64::from(n));
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
    fn write_isize(&mut self, n: isize) {
        self.write_u64(n as u64);
    }
}

type TagSet = std::collections::HashSet<&'static TagData, std::hash::BuildHasherDefault<TagHasher>>;

impl Tag {
    /// The tag that says `data`: this thread's copy of the set first (the visitor's `tag_cache_`),
    /// then the one set under its lock.
    pub fn new(data: TagData) -> Tag {
        static TAGS: std::sync::Mutex<Option<TagSet>> = std::sync::Mutex::new(None);
        thread_local! {
            static CACHE: std::cell::RefCell<TagSet> = std::cell::RefCell::default();
        }
        CACHE.with_borrow_mut(|cache| {
            if let Some(t) = cache.get(&data) {
                return Tag(t);
            }
            // an insert is all that is done under the lock: a panic elsewhere leaves the set whole
            let mut tags = TAGS.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
            let tags = tags.get_or_insert_default();
            let t: &'static TagData = match tags.get(&data) {
                Some(t) => t,
                None => {
                    let t: &'static TagData = Box::leak(Box::new(data));
                    tags.insert(t);
                    t
                }
            };
            cache.insert(t);
            Tag(t)
        })
    }
}

impl std::ops::Deref for Tag {
    type Target = TagData;
    fn deref(&self) -> &TagData {
        self.0
    }
}

impl PartialEq for Tag {
    fn eq(&self, other: &Tag) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

impl Eq for Tag {}

impl std::hash::Hash for Tag {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::ptr::from_ref(self.0).hash(state);
    }
}

impl std::fmt::Debug for Tag {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl Tag {
    /// `TagMatchLess(match_crpr_clk_pin = true)` key: the CRPR path compares by its vertex's id;
    /// the exception states last (`Tag::stateCmp`).
    pub(crate) fn key(&self, vertex_id: &[usize]) -> TagKey {
        (self.rf, self.mm, self.clk_edge.map_or(-1, |e| e as i64), self.is_clock, self.segment_start, self.crpr.map_or(-1, |c| vertex_id[c.vertex] as i64), self.states.key())
    }

    /// Tags equal, the CRPR clock vertex and the states included.
    fn matches(&self, other: &Tag) -> bool {
        self.rf == other.rf && self.mm == other.mm && self.clk_edge == other.clk_edge && self.is_clock == other.is_clock && self.segment_start == other.segment_start && self.crpr.map(|c| c.vertex) == other.crpr.map(|c| c.vertex) && self.states == other.states
    }

    /// Everything but the CRPR clock pin (`Tag::matchNoCrpr`: the states included, the segment
    /// start not).
    pub(crate) fn matches_no_crpr(&self, other: &Tag) -> bool {
        self.rf == other.rf && self.mm == other.mm && self.clk_edge == other.clk_edge && self.is_clock == other.is_clock && self.states == other.states
    }

    /// Transition, clock edge, is-clock — NOT min/max, and not the states: `stateEqualCrpr`
    /// compares loop states only, and there are none here.
    fn matches_crpr(&self, other: &Tag) -> bool {
        self.rf == other.rf && self.clk_edge == other.clk_edge && self.is_clock == other.is_clock && self.segment_start == other.segment_start
    }
}

/// Where a path's arrival came from: the fanin vertex's path (by tag), the edge and the arc.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Prev {
    pub vertex: usize,
    pub tag: Tag,
    pub edge: usize,
    pub arc: usize,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Path {
    pub tag: Tag,
    pub arrival: f32,
    pub required: f32,
    pub prev: Option<Prev>,
}

/// One arc of an edge as the search walks it.
pub(crate) struct ArcRef {
    pub(crate) index: usize,
    pub(crate) to_rf: usize,
}

/// `Search::arrivalsChanged`: no stored paths — changed when there are new ones; otherwise
/// changed unless the tags are the same and every path keeps its arrival (fuzzy equal) and the
/// fanin path, edge and arc it came from.
fn arrivals_changed(old: &[Path], new: &[Path]) -> bool {
    if old.is_empty() {
        return !new.is_empty();
    }
    if old.len() != new.len() {
        return true;
    }
    old.iter().any(|p1| match new.iter().find(|p2| p2.tag == p1.tag) {
        None => true,
        Some(p2) => !crate::fuzzy::equal(p1.arrival, p2.arrival) || p1.prev != p2.prev,
    })
}

/// Paths keyed by tag, in insertion order until sorted.
#[derive(Default)]
struct Bldr {
    paths: Vec<Path>,
}

impl Bldr {
    fn find(&self, tag: &Tag) -> Option<usize> {
        self.paths.iter().position(|p| p.tag.matches(tag))
    }
}

/// The no-CRPR shadow builder (`tag_bldr_no_crpr_`): keyed by the tag without its CRPR pin, it
/// keeps the latest winning tag and its arrival.
#[derive(Default)]
struct NoCrprBldr {
    paths: Vec<(Tag, f32)>,
}

impl NoCrprBldr {
    fn find(&self, tag: &Tag) -> Option<usize> {
        self.paths.iter().position(|(t, _)| t.matches_no_crpr(tag))
    }
}

/// One `PathEndCheck` of a vertex ([`Search::check_ends`]).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CheckEnd {
    /// The data path: an index into the vertex's paths.
    pub path: usize,
    /// The check edge and its arc.
    pub edge: usize,
    pub arc: usize,
    /// The target clock path: the check edge's from vertex and an index into its paths.
    pub tgt_vertex: usize,
    pub tgt_path: usize,
    /// `PathEndCheck::requiredTime`, or a path delay end's `PathEndPathDelay::requiredTime`.
    pub required: f32,
    /// A `PathEndPathDelay` with this check's arc (a path delay completing at the pin): its id.
    pub path_delay: Option<usize>,
    /// `PathEnd::ignoreClkLatency`: the path delay ignores clock latency and the path is not a
    /// clock path.
    pub ignore_clk_latency: bool,
}

impl CheckEnd {
    /// `PathEnd::slack`: required − arrival for a max path, arrival − required for a min one.
    pub fn slack(&self, data: &Path) -> f32 {
        if data.tag.mm == MAX {
            self.required - data.arrival
        } else {
            data.arrival - self.required
        }
    }
}

pub struct Search<'g, 'a> {
    pub graph: &'g Graph<'a>,
    pub sdc: &'g Sdc,
    /// Each vertex's paths, in tag order.
    pub paths: Vec<Vec<Path>>,
    /// Vertex id order (the order vertices were created in), which orders CRPR tags.
    pub(crate) vertex_id: Vec<usize>,
    /// Each port's input delays, one per clock (indices into [`Sdc::input_delays`]), in the
    /// order they were made.
    input_delay: HashMap<String, Vec<usize>>,
    /// Each port's output delays, one per clock, likewise.
    output_delay: HashMap<String, Vec<usize>>,
    /// A vertex whose out-edges include a clock-to-Q arc.
    is_reg_clk: Vec<bool>,
    /// `Sdc::isPathDelayInternalFrom` / `…FromBreak` / `…To` / `…ToBreak`: a path delay's
    /// `-from` pin that is not an exception startpoint (a top input or a register clock pin), its
    /// `-to` pin with no timing check that is not a top port; "break" unless `-probe`.
    internal_from: Vec<bool>,
    internal_from_break: Vec<bool>,
    internal_to: Vec<bool>,
    internal_to_break: Vec<bool>,
    /// The SDC's exceptions by `-to` pin and clock ([`crate::sdc::Sdc::first_to`]), as the
    /// reference keeps them (`first_to_pin_exceptions_`): looked up, not scanned, at every path end.
    first_to: crate::sdc::FirstTo,
    /// Per edge, `Sim::isDisabledCond` and `Sim::simTimingSense` on instances with a constant pin.
    sim: SimEdges,
    /// Per latch D -> Q edge, the enable vertex and edge (`LibertyCell::latchEnable`).
    latch_en: HashMap<usize, (usize, usize)>,
    /// A latch's data pin (`LibertyPort::isLatchData`): it has a D -> Q edge with an enable.
    latch_data: Vec<bool>,
    /// `ClkNetwork::isClock`: the vertices the clocks reach from their sources over wires and
    /// combinational arcs.
    clk_network: Vec<bool>,
    /// `Sdc::isLeafPinClock`: a clock's source pin — a port or any instance pin, both vertices of
    /// a bidirect one.
    clock_leaf: Vec<bool>,
    /// `ArrivalVisitor::clks_only_` while [`Search::find_clk_arrivals`] runs: a register clock
    /// pin's fanout is not queued.
    clks_only: bool,
    /// `GatedClk::isGatedClkEnable`: an enable pin, its gate's clock pin and whether the gate's
    /// active value is 1 (AND-like) or 0 (OR-like) — when the clock pin reaches a register clock
    /// pin (`hasDownstreamClkPin`).
    gated: HashMap<usize, (usize, bool)>,
    /// When this search's paths ARE the timer's state ([`crate::incr::IncTimer::hold_paths`]): for
    /// each vertex, the timer's last generation when its paths were stored ([`NO_PATHS`]: none
    /// were). Empty: the timer keeps the paths by name.
    pub(crate) stored_at: Vec<u64>,
}

/// [`Search::stored_at`] of a vertex that never had its paths stored.
pub(crate) const NO_PATHS: u64 = u64::MAX;

/// Is `q`, a path's link to its fanin from vertex `v`, still an edge of the graph?
pub(crate) fn prev_stands(graph: &Graph<'_>, v: usize, q: &Prev) -> bool {
    graph.edges.get(q.edge).is_some_and(|e| !matches!(e.kind, EdgeKind::Free) && e.to == v && e.from == q.vertex)
}

/// [`prev_stands`], and the link's arc is the object it was: a swapped cell's arc sets are the new
/// cell's even where its edges stand, so no link over one of its arcs is.
pub(crate) fn link_stands(graph: &Graph<'_>, v: usize, q: &Prev, edited: &crate::graph::Edited) -> bool {
    prev_stands(graph, v, q) && !(edited.swapped.contains(&v) && matches!(graph.edges[q.edge].kind, EdgeKind::Gate { .. }))
}

/// `ClkNetwork`: from every clock's source, over wires and combinational arcs, never into another
/// clock's source.
fn clock_network(graph: &Graph<'_>, sdc: &Sdc) -> Vec<bool> {
    clock_network_of(graph, sdc, |_| true)
}

/// `ClkNetwork::isIdealClock` as membership: the [`clock_network`] of the clocks that are not
/// propagated — what [`Graph::ideal_clock`] holds for a timer that is not told otherwise.
pub fn ideal_clock_pins(graph: &Graph<'_>, sdc: &Sdc) -> std::collections::HashSet<usize> {
    let net = clock_network_of(graph, sdc, |c| !c.propagated);
    net.iter().enumerate().filter(|(_, &on)| on).map(|(v, _)| v).collect()
}

/// `ClkNetwork::idealClkSlew` at every ideal clock pin, when any clock has a
/// `set_clock_transition`: per transition and min/max, of the ideal clocks reaching the pin the
/// largest slew for max and the smallest for min (`MinMax::compare` from `initValue`), an unset
/// one counting 0 (`Clock::slew`). Empty with no clock transition: every pin takes 0.
pub fn ideal_clock_slews(graph: &Graph<'_>, sdc: &Sdc) -> HashMap<usize, [[f32; 2]; 2]> {
    let mut out: HashMap<usize, [[f32; 2]; 2]> = HashMap::new();
    if !sdc.clocks.iter().any(|c| c.slew.iter().flatten().any(Option::is_some)) {
        return out;
    }
    // `MinMax::initValue`: INF for min, -INF for max
    let mut init = [[0.0f32; 2]; 2];
    for row in &mut init {
        (row[MIN], row[MAX]) = (INF, -INF);
    }
    for (k, c) in sdc.clocks.iter().enumerate().filter(|(_, c)| !c.propagated) {
        let net = clock_network_of(graph, sdc, |o| o.name == sdc.clocks[k].name);
        for v in (0..net.len()).filter(|&v| net[v]) {
            let s = out.entry(v).or_insert(init);
            for rf in [0, 1] {
                for mm in [MIN, MAX] {
                    let slew = c.slew[rf][mm].unwrap_or(0.0);
                    if (mm == MAX && slew > s[rf][mm]) || (mm == MIN && slew < s[rf][mm]) {
                        s[rf][mm] = slew;
                    }
                }
            }
        }
    }
    out
}

/// `ClkNetwork::clocks(pin)` as the fastest period: per vertex, the least period of the clocks
/// whose network ([`clock_network`] from that clock's source alone) holds it; `None` off every
/// clock network. What a register's sampling period reads at its clock pin (`regClkPeriod`).
pub fn clock_network_periods(graph: &Graph<'_>, sdc: &Sdc) -> Vec<Option<f32>> {
    let mut out: Vec<Option<f32>> = vec![None; graph.vertices.len()];
    for c in &sdc.clocks {
        let net = clock_network_of(graph, sdc, |o| o.name == c.name);
        for (v, on) in net.iter().enumerate() {
            if *on && out[v].is_none_or(|p| c.period < p) {
                out[v] = Some(c.period);
            }
        }
    }
    out
}

/// [`clock_network`] from the sources of the clocks `want` keeps.
fn clock_network_of(graph: &Graph<'_>, sdc: &Sdc, want: impl Fn(&crate::sdc::Clock) -> bool) -> Vec<bool> {
    let n = graph.vertices.len();
    let mut seen = vec![false; n];
    let sources: Vec<usize> = sdc.clocks.iter().filter(|c| !c.source.is_empty() && want(c)).filter_map(|c| (0..graph.vertices.len()).position(|v| graph.vname(v) == c.source)).collect();
    let mut queue: std::collections::VecDeque<usize> = sources.iter().copied().collect();
    for &v in &sources {
        seen[v] = true;
    }
    while let Some(v) = queue.pop_front() {
        for &e in &graph.out_edges[v] {
            let thru = match graph.edges[e].kind {
                EdgeKind::Wire => true,
                EdgeKind::Free => false,
                EdgeKind::Gate { set } => graph.arc_set(e, set).role == Role::Combinational,
            };
            let to = graph.edges[e].to;
            if thru && !sources.contains(&to) && !seen[to] {
                seen[to] = true;
                queue.push_back(to);
            }
        }
    }
    seen
}

/// `GatedClk::isClkGatingFunc`: under its outer negations the function is an AND (active value 1)
/// or an OR (0) whose operands — the maximal subexpressions of another operator — include the
/// clock port, or its negation (which flips the active value), and an operand naming the enable
/// port. Returns the active value.
fn clk_gating_func(func: &crate::func_expr::FuncExpr, enable: &str, clk: &str) -> Option<bool> {
    use crate::func_expr::FuncExpr as F;
    let mut f = func;
    while let F::Not(a) = f {
        f = a;
    }
    let mut one = match f {
        F::And(..) => true,
        F::Or(..) => false,
        _ => return None,
    };
    fn operands<'e>(root: &F, e: &'e F, out: &mut Vec<&'e F>) {
        match (root, e) {
            (F::And(..), F::And(a, b)) | (F::Or(..), F::Or(a, b)) => {
                operands(root, a, out);
                operands(root, b, out);
            }
            _ => out.push(e),
        }
    }
    let mut ops = Vec::new();
    if let F::And(a, b) | F::Or(a, b) = f {
        operands(f, a, &mut ops);
        operands(f, b, &mut ops);
    }
    let mut need = false;
    for e in &ops {
        match e {
            F::Not(a) if matches!(a.as_ref(), F::Port(p) if p == clk) => {
                need = true;
                one = !one;
            }
            F::Port(p) if p == clk => need = true,
            _ => {}
        }
    }
    if need && ops.iter().any(|e| {
        let mut ports = Vec::new();
        func_ports(e, &mut ports);
        ports.iter().any(|p| p == enable)
    }) {
        return Some(one);
    }
    None
}

/// `Sim::functionSense`'s answer for an edge.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SimSense {
    Unknown,
    Positive,
    Negative,
    NonUnate,
    None,
}

/// The edges `Sim::findDisabledEdges` annotates.
#[derive(Debug, Clone, Default)]
struct SimEdges {
    disabled_cond: Vec<bool>,
    sense: Vec<SimSense>,
    /// What could not be annotated (too many free inputs to enumerate).
    error: Option<String>,
}

/// `LibertyCell::makeLatchEnables` → `latchEnable(d_to_q)` for every latch D -> Q edge: the latch
/// EN -> Q arc set to the same Q (one whose `when` matches the D -> Q's preferred), its from port as
/// the enable and its edge (`rising_edge` / `falling_edge`); and each such D pin.
fn latch_enables(graph: &Graph<'_>) -> (HashMap<usize, (usize, usize)>, Vec<bool>) {
    let mut en = HashMap::new();
    let mut data = vec![false; graph.vertices.len()];
    let d_q: Vec<usize> = (0..graph.edges.len()).filter(|&e| matches!(graph.edges[e].kind, EdgeKind::Gate { set } if graph.arc_set(e, set).role == Role::LatchDtoQ)).collect();
    if d_q.is_empty() {
        return (en, data);
    }
    let index = graph.pin_index();
    for e in d_q {
        let EdgeKind::Gate { set } = graph.edges[e].kind else { continue };
        let to = &graph.vertices[graph.edges[e].to];
        let (Some(lib), Some(cell_name), crate::netlist::Conn::Inst(i, _)) = (to.lib, to.cell.as_deref(), &to.conn) else { continue };
        let cell = &graph.libs[lib].cells[cell_name];
        let dq = graph.arc_set(e, set);
        let ens: Vec<&crate::liberty::ArcSet> = cell.arc_sets.iter().filter(|a| a.role == Role::LatchEnToQ && a.to == dq.to).collect();
        let Some(en_to_q) = ens.iter().find(|a| a.cond == dq.cond).or(ens.last()) else { continue };
        let en_rf = match en_to_q.timing_type.as_str() {
            "rising_edge" => crate::liberty::RISE,
            "falling_edge" => crate::liberty::FALL,
            _ => continue,
        };
        let Some(&en_v) = index.get(&format!("{}/{}", graph.netlist.insts[*i].0, en_to_q.from)) else { continue };
        en.insert(e, (en_v, en_rf));
        data[graph.edges[e].from] = true;
    }
    (en, data)
}

/// A function's value with every port given (`value`).
fn eval_func(e: &crate::func_expr::FuncExpr, value: &dyn Fn(&str) -> bool) -> bool {
    use crate::func_expr::FuncExpr as F;
    match e {
        F::Port(p) => value(p),
        F::One => true,
        F::Zero => false,
        F::Not(a) => !eval_func(a, value),
        F::And(a, b) => eval_func(a, value) && eval_func(b, value),
        F::Or(a, b) => eval_func(a, value) || eval_func(b, value),
        F::Xor(a, b) => eval_func(a, value) != eval_func(b, value),
    }
}

fn func_ports(e: &crate::func_expr::FuncExpr, out: &mut Vec<String>) {
    use crate::func_expr::FuncExpr as F;
    match e {
        F::Port(p) => {
            if !out.contains(p) {
                out.push(p.clone());
            }
        }
        F::Not(a) => func_ports(a, out),
        F::And(a, b) | F::Or(a, b) | F::Xor(a, b) => {
            func_ports(a, out);
            func_ports(b, out);
        }
        F::One | F::Zero => {}
    }
}

/// Every assignment of the ports `fixed` leaves free (but `skip`), as a lookup.
const MAX_FREE: usize = 16;

fn free_ports(e: &crate::func_expr::FuncExpr, fixed: &dyn Fn(&str) -> Option<bool>, skip: Option<&str>) -> Result<Vec<String>, String> {
    let mut ports = Vec::new();
    func_ports(e, &mut ports);
    ports.retain(|p| fixed(p).is_none() && Some(p.as_str()) != skip);
    if ports.len() > MAX_FREE {
        return Err(format!("{} free inputs", ports.len()));
    }
    Ok(ports)
}

/// `Sim::evalExpr`: the function's value under the constants — 0 or 1 when every assignment of the
/// free ports agrees (the BDD is a constant), else unknown.
pub(crate) fn eval_exact(e: &crate::func_expr::FuncExpr, fixed: &dyn Fn(&str) -> Option<bool>) -> Result<Option<bool>, String> {
    let free = free_ports(e, fixed, None)?;
    let mut seen = [false; 2];
    for bits in 0..1u32 << free.len() {
        let v = eval_func(e, &|p| free.iter().position(|f| f == p).map_or_else(|| fixed(p).unwrap_or(false), |k| (bits >> k) & 1 == 1));
        seen[usize::from(v)] = true;
    }
    Ok(match seen {
        [true, false] => Some(false),
        [false, true] => Some(true),
        _ => None,
    })
}

/// `Sim::functionSense`: increasing and decreasing in `input` over every assignment of the other
/// free ports (`Cudd_Increasing` / `Cudd_Decreasing`); both — independent — is none.
fn function_sense(e: &crate::func_expr::FuncExpr, input: &str, fixed: &dyn Fn(&str) -> Option<bool>) -> Result<SimSense, String> {
    let free = free_ports(e, fixed, Some(input))?;
    let (mut increasing, mut decreasing) = (true, true);
    for bits in 0..1u32 << free.len() {
        let at = |x: bool| eval_func(e, &|p| if p == input { x } else { free.iter().position(|f| f == p).map_or_else(|| fixed(p).unwrap_or(false), |k| (bits >> k) & 1 == 1) });
        let (lo, hi) = (at(false), at(true));
        increasing &= !lo || hi;
        decreasing &= lo || !hi;
    }
    Ok(match (increasing, decreasing) {
        (true, true) => SimSense::None,
        (true, false) => SimSense::Positive,
        (false, true) => SimSense::Negative,
        (false, false) => SimSense::NonUnate,
    })
}

/// `Sim::findDisabledEdges` over the instances with a constant pin: per gate edge, its sense
/// (`functionSense`: none from a constant; the to-port function's sense in the from-port when the
/// function names it; else unknown) and, unless none, `isDisabledCond` (its `when` evaluates to 0;
/// a default arc set — no `when` — when another arc set between the same ports evaluates to 1).
fn sim_edges(graph: &Graph<'_>) -> SimEdges {
    let n = graph.edges.len();
    let mut sim = SimEdges { disabled_cond: vec![false; n], sense: vec![SimSense::Unknown; n], error: None };
    let constants = &graph.sdc.constants;
    if constants.is_empty() {
        return sim;
    }
    let annotated: std::collections::HashSet<&str> = (0..graph.vertices.len()).filter(|&v| constants.contains_key(&graph.vname(v))).filter_map(|v| sim_inst_name(graph, v)).collect();
    for e in 0..n {
        let EdgeKind::Gate { .. } = graph.edges[e].kind else { continue };
        let Some(inst) = sim_inst_name(graph, graph.edges[e].to) else { continue };
        if !annotated.contains(inst) {
            continue;
        }
        match sim_edge(graph, e, inst) {
            Ok(None) => {}
            Ok(Some((sense, disabled))) => {
                sim.sense[e] = sense;
                sim.disabled_cond[e] = disabled;
            }
            Err((sense, why)) => {
                if let Some(sense) = sense {
                    sim.sense[e] = sense;
                }
                sim.error.get_or_insert(why);
            }
        }
    }
    sim
}

/// The instance a vertex is a pin of (none for a top port).
fn sim_inst_name<'g>(graph: &'g Graph<'_>, v: usize) -> Option<&'g str> {
    match &graph.vertices[v].conn {
        crate::netlist::Conn::Inst(i, _) => Some(graph.netlist.insts[*i].0.as_str()),
        crate::netlist::Conn::Port(_) => None,
    }
}

/// One gate edge of an instance with a constant pin, as `Sim::findDisabledEdges` annotates it:
/// `(sense, isDisabledCond)`, `None` for an edge with no liberty cell. The error carries the sense
/// when that much was found.
#[allow(clippy::type_complexity)]
fn sim_edge(graph: &Graph<'_>, e: usize, inst: &str) -> Result<Option<(SimSense, bool)>, (Option<SimSense>, String)> {
    let constants = &graph.sdc.constants;
    let ed = &graph.edges[e];
    let EdgeKind::Gate { set } = ed.kind else { return Ok(None) };
    let to = &graph.vertices[ed.to];
    let (Some(lib), Some(cell_name)) = (to.lib, to.cell.as_deref()) else { return Ok(None) };
    let cell = &graph.libs[lib].cells[cell_name];
    let arc_set = &cell.arc_sets[graph.scene_set(lib, cell_name, set)];
    let fixed = |p: &str| constants.get(&format!("{inst}/{p}")).copied();
    let parse = |f: &str| crate::func_expr::FuncExpr::parse(f).ok();
    let sense = if graph.is_constant(ed.from) {
        Ok(SimSense::None)
    } else {
        match cell.ports.iter().find(|p| p.name == arc_set.to).and_then(|p| p.function.as_deref()).and_then(parse) {
            Some(f) => {
                let mut ports = Vec::new();
                func_ports(&f, &mut ports);
                if ports.contains(&arc_set.from) {
                    function_sense(&f, &arc_set.from, &fixed)
                } else {
                    Ok(SimSense::Unknown)
                }
            }
            None => Ok(SimSense::Unknown),
        }
    };
    let sense = sense.map_err(|why| (None, format!("{inst}/{}: {why} under constants", arc_set.to)))?;
    if sense == SimSense::None {
        return Ok(Some((sense, false)));
    }
    let cond_is = |c: &str, want: bool| -> Result<bool, String> { Ok(parse(c).map(|f| eval_exact(&f, &fixed)).transpose()?.flatten() == Some(want)) };
    let disabled = match arc_set.cond.as_deref() {
        Some(c) => cond_is(c, false),
        // A true conditional set disables the default set only when it has an arc to every
        // output edge the default set has (`arcEdgesMatch`: asap7's ICG conditional
        // CLK->GCLK set has the fall arc alone, and the rise arc stays timed).
        None => cell
            .arc_sets
            .iter()
            .filter(|o| o.from == arc_set.from && o.to == arc_set.to && arc_edges_match(arc_to_edges(arc_set), arc_to_edges(o)))
            .filter_map(|o| o.cond.as_deref())
            .try_fold(false, |d, c| Ok::<bool, String>(d || cond_is(c, true)?)),
    };
    disabled.map(|d| Some((sense, d))).map_err(|why| (Some(sense), format!("{inst}: a when condition: {why} under constants")))
}

/// Gate edge `e` under the constants, as delay calculation reads it (OpenSTA `7515b043` +
/// `564d3efb`, in the f11b4276 pin): `(sense, isDisabledCond)` on an instance with a constant pin,
/// `(Unknown, false)` elsewhere. A sim error leaves the edge timed (the search reports it).
pub(crate) fn dcalc_edge_sim(graph: &Graph<'_>, e: usize) -> (SimSense, bool) {
    let constants = &graph.sdc.constants;
    if constants.is_empty() {
        return (SimSense::Unknown, false);
    }
    let ed = &graph.edges[e];
    let Some(inst) = sim_inst_name(graph, ed.to) else { return (SimSense::Unknown, false) };
    let to = &graph.vertices[ed.to];
    let (Some(lib), Some(cell_name)) = (to.lib, to.cell.as_deref()) else { return (SimSense::Unknown, false) };
    // `instances_to_annotate_`: an instance with a constant pin (a pin is a vertex by its name).
    if !graph.libs[lib].cells[cell_name].ports.iter().any(|p| constants.contains_key(&format!("{inst}/{}", p.name))) {
        return (SimSense::Unknown, false);
    }
    match sim_edge(graph, e, inst) {
        Ok(Some(x)) => x,
        Err((Some(sense), _)) => (sense, false),
        Ok(None) | Err((None, _)) => (SimSense::Unknown, false),
    }
}

/// `Resizer::driveResistance(drvr_pin)` for an instance's driver pin at the f11b4276 pin
/// (OpenROAD #12109): the largest `TimingArc::driveResistance` over the arcs of the driver
/// vertex's fanin gate edges that `EvalPred` searches (`visitFaninEdges`: the vertex searched
/// from, then per edge `searchThru` and its from vertex searched from). `None` when no arc is seen
/// (the caller then falls back to the liberty port's `driveResistance`).
///
/// ⛔ The arcs are the LINK cell's (`edge->timingArcSet()->arcs()`, no `sceneArc`): a repair at a
/// violation's corner still reads the drive of the library the design was linked to. `link` is
/// those libraries ([`Graph::link_arc_set`]), not the scene's.
///
/// `EvalPred` as this timer has it (one mode; `set_disable_timing` is refused at load): nothing
/// from or to a constant pin; no timing check; no edge whose `when` the constants disable or whose
/// sense they make none; no register preset / clear edge (`preset_clr_arcs_enabled` off by
/// default); no bidirect instance path (off by default); no loop-breaking edge
/// (`dynamic_loop_breaking` off by default). A latch D -> Q edge is searched (open), as the
/// arrival search here takes it.
pub fn eval_drive_resistance(graph: &Graph<'_>, link: &[crate::liberty::Library], v: usize) -> Option<f32> {
    if graph.is_constant(v) {
        return None;
    }
    let mut max_res = f32::NEG_INFINITY;
    for &e in graph.in_edges[v].iter() {
        let ed = &graph.edges[e];
        let EdgeKind::Gate { set } = ed.kind else { continue };
        if graph.is_check(e) || graph.is_constant(ed.from) || graph.bidirect_inst_paths.contains(&e) || graph.is_disabled_loop(e) {
            continue;
        }
        let Some(arc_set) = graph.link_arc_set(link, e, set) else { continue };
        if arc_set.role == Role::RegSetClr {
            continue;
        }
        let (sense, disabled_cond) = dcalc_edge_sim(graph, e);
        if disabled_cond || sense == SimSense::None {
            continue;
        }
        for arc in &arc_set.arcs {
            let drive = match &arc.model {
                crate::liberty::Model::Gate(m) => m.drive_resistance(),
                _ => 0.0,
            };
            max_res = max_res.max(drive);
        }
    }
    max_res.is_finite().then_some(max_res)
}

/// Whether `findDriverEdgeDelays` times arc `from_rf -> to_rf` of gate edge `e` (OpenSTA
/// `7515b043` + `564d3efb`, in the f11b4276 pin): `searchThru(edge, arc, mode)` —
/// `searchThruTimingSense` under the edge's sense and `searchThruSimEdge` at both ends (a pin a
/// rising / falling case value holds) — and the edge's `when` not disabled (`Sim::isDisabledCond`).
/// An arc not timed merges no slew into its driver or loads. `sim` is [`dcalc_edge_sim`].
pub(crate) fn dcalc_thru_arc(graph: &Graph<'_>, e: usize, sim: (SimSense, bool), from_rf: usize, to_rf: usize) -> bool {
    let held = &graph.sdc.sim_transitions;
    let ed = &graph.edges[e];
    let sim_edge_ok = |v: usize, rf: usize| held.is_empty() || held.get(&graph.vname(v)).is_none_or(|&only| only == rf);
    let (sense, disabled_cond) = sim;
    !disabled_cond
        && sim_edge_ok(ed.from, from_rf)
        && sim_edge_ok(ed.to, to_rf)
        && match sense {
            SimSense::Positive => from_rf == to_rf,
            SimSense::Negative => from_rf != to_rf,
            SimSense::None => false,
            SimSense::Unknown | SimSense::NonUnate => true,
        }
}

/// The output edges (rise, fall) an arc set has an arc to (`TimingArcSet::arcTo(rf)`).
fn arc_to_edges(set: &crate::liberty::ArcSet) -> [bool; 2] {
    [0, 1].map(|rf| set.arcs.iter().any(|a| a.to_rf == rf))
}

/// `arcEdgesMatch` (OpenSTA fdb00f48, c2f099ca): the conditional set has an arc to every output
/// edge the default set has one to.
fn arc_edges_match(default_to: [bool; 2], cond_to: [bool; 2]) -> bool {
    (0..2).all(|rf| !default_to[rf] || cond_to[rf])
}

/// `TimingRole::isTimingCheck`: the `Other` checks (width, period, non-sequential) included —
/// no search passes through any check edge.
fn is_check_role(r: Role) -> bool {
    r.is_timing_check()
}

/// A [`Search`] with its graph let go, kept while the graph is edited in place ([`Search::hold`],
/// [`HeldSearch::resume`]): the reference has one search, whose paths stand until an edit or a visit
/// changes them.
pub struct HeldSearch {
    paths: Vec<Vec<Path>>,
    vertex_id: Vec<usize>,
    input_delay: HashMap<String, Vec<usize>>,
    output_delay: HashMap<String, Vec<usize>>,
    is_reg_clk: Vec<bool>,
    internal_from: Vec<bool>,
    internal_from_break: Vec<bool>,
    internal_to: Vec<bool>,
    internal_to_break: Vec<bool>,
    first_to: crate::sdc::FirstTo,
    sim: SimEdges,
    latch_en: HashMap<usize, (usize, usize)>,
    latch_data: Vec<bool>,
    clk_network: Vec<bool>,
    clock_leaf: Vec<bool>,
    gated: HashMap<usize, (usize, bool)>,
    pub(crate) stored_at: Vec<u64>,
}

impl HeldSearch {
    /// Each vertex's paths as they stand, by id.
    pub(crate) fn paths(&self) -> &[Vec<Path>] {
        &self.paths
    }

    /// Why the search cannot stand over the graph as `edited` left it.
    fn cannot_resume(&self, graph: &Graph<'_>, sdc: &Sdc, edited: &crate::graph::Edited) -> Option<&'static str> {
        let before = self.paths.len();
        if !edited.vertices.is_empty() && sdc.path_delays.iter().any(|pd| pd.is_path_delay()) {
            return Some("path delays");
        }
        // an edge into or out of the clock network moves it
        if edited.vertices.iter().any(|&v| v < before && self.clk_network[v]) {
            return Some("a clock pin edited");
        }
        let gate_edges = |v: usize| graph.in_edges[v].iter().chain(graph.out_edges[v].iter()).filter_map(|&e| matches!(graph.edges[e].kind, EdgeKind::Gate { .. }).then_some(e));
        for &v in &edited.remade {
            if v < before && (self.is_reg_clk[v] || self.latch_data[v] || self.clock_leaf[v] || self.gated.contains_key(&v)) {
                return Some("a register, latch, clock source or clock gate deleted");
            }
            if graph.is_free_vertex(v) {
                continue;
            }
            if gate_edges(v).any(|e| !matches!(graph.edges[e].kind, EdgeKind::Gate { set } if graph.arc_set(e, set).role == Role::Combinational)) {
                return Some("a cell with more than combinational arcs made");
            }
            if graph.is_constant(v) || sdc.clocks.iter().any(|c| !c.source.is_empty() && graph.vname_is(v, &c.source)) {
                return Some("a constant or clock source made");
            }
        }
        // A resized cell keeps its pins: what the search reads of a cell is its registers, latches and clock
        // gates, the clock network through it and its arcs under constants. A plain gate off all of them
        // changes none.
        for &v in &edited.swapped {
            if v < before && (self.clk_network[v] || self.is_reg_clk[v] || self.latch_data[v] || self.clock_leaf[v] || self.gated.contains_key(&v)) {
                return Some("a register, latch or clock cell swapped");
            }
            if graph.is_free_vertex(v) {
                continue;
            }
            if graph.is_constant(v) {
                return Some("a cell with a constant pin swapped");
            }
            if gate_edges(v).any(|e| !matches!(graph.edges[e].kind, EdgeKind::Gate { set } if graph.arc_set(e, set).role == Role::Combinational)) {
                return Some("a cell with more than combinational arcs swapped");
            }
        }
        None
    }

    /// The search again over its graph, as `edited` ([`Graph::take_edited`]) left it, and with the
    /// constraints it was made with. A search that holds the timer's paths keeps those of every
    /// vertex but the ones deleted or made; one that does not has the edited vertices' empty (the
    /// timer gives them back). Either way [`crate::incr::IncTimer::import_paths_of`] follows.
    /// `Err`: what was edited is more than plain combinational cells off the clock network, so the
    /// search is made again ([`Search::in_graph_order`]); this one is handed back as it was, for
    /// the timer to read its paths ([`crate::incr::IncTimer::release_paths`]).
    pub fn resume<'g, 'a>(self, graph: &'g Graph<'a>, sdc: &'g Sdc, edited: &crate::graph::Edited) -> Result<Search<'g, 'a>, (Box<HeldSearch>, &'static str)> {
        if let Some(why) = self.cannot_resume(graph, sdc, edited) {
            return Err((Box::new(self), why));
        }
        let HeldSearch { mut paths, mut vertex_id, input_delay, output_delay, mut is_reg_clk, mut internal_from, mut internal_from_break, mut internal_to, mut internal_to_break, first_to, mut sim, latch_en, mut latch_data, mut clk_network, mut clock_leaf, gated, mut stored_at } = self;
        let before = paths.len();
        let (n, e) = (graph.vertices.len(), graph.edges.len());
        paths.resize(n, Vec::new());
        vertex_id.extend(before..n);
        for flags in [&mut is_reg_clk, &mut internal_from, &mut internal_from_break, &mut internal_to, &mut internal_to_break, &mut latch_data, &mut clk_network, &mut clock_leaf] {
            flags.resize(n, false);
        }
        sim.disabled_cond.resize(e, false);
        sim.sense.resize(e, SimSense::Unknown);
        let holds_paths = !stored_at.is_empty();
        if holds_paths {
            stored_at.resize(n, NO_PATHS);
        }
        for &v in &edited.vertices {
            if !holds_paths {
                paths[v].clear();
            } else if edited.remade.contains(&v) {
                // the id's next vertex is another pin
                paths[v].clear();
                stored_at[v] = NO_PATHS;
            } else {
                for p in paths[v].iter_mut() {
                    p.prev = p.prev.filter(|q| link_stands(graph, v, q, edited));
                }
            }
            // an edge id made again: no instance made has a constant pin, and a wire has no sense
            if edited.remade.contains(&v) || edited.swapped.contains(&v) {
                for &e in graph.in_edges[v].iter().chain(graph.out_edges[v].iter()) {
                    sim.disabled_cond[e] = false;
                    sim.sense[e] = SimSense::Unknown;
                }
            }
            for &e in graph.in_edges[v].iter().filter(|&&e| matches!(graph.edges[e].kind, EdgeKind::Wire)) {
                sim.disabled_cond[e] = false;
                sim.sense[e] = SimSense::Unknown;
            }
        }
        Ok(Search { graph, sdc, paths, vertex_id, input_delay, output_delay, is_reg_clk, internal_from, internal_from_break, internal_to, internal_to_break, first_to, sim, latch_en, latch_data, clk_network, clock_leaf, clks_only: false, gated, stored_at })
    }
}

impl<'g, 'a> Search<'g, 'a> {
    /// The search's state with its graph let go ([`HeldSearch`]).
    pub fn hold(self) -> HeldSearch {
        let Search { graph: _, sdc: _, paths, vertex_id, input_delay, output_delay, is_reg_clk, internal_from, internal_from_break, internal_to, internal_to_break, first_to, sim, latch_en, latch_data, clk_network, clock_leaf, clks_only: _, gated, stored_at } = self;
        HeldSearch { paths, vertex_id, input_delay, output_delay, is_reg_clk, internal_from, internal_from_break, internal_to, internal_to_break, first_to, sim, latch_en, latch_data, clk_network, clock_leaf, gated, stored_at }
    }

    /// How this search differs from `fresh`, made over the same design and given the same stored
    /// paths, by name: the check a held search is held to. `None`: it does not.
    pub fn differs_from_fresh(&self, fresh: &Search<'_, '_>) -> Option<String> {
        let (g, f) = (self.graph, fresh.graph);
        let at = f.pin_index();
        let crpr = |g: &Graph<'_>, t: &Tag| t.crpr.map(|c| (g.vname(c.vertex), c.rf, c.mm, c.clk_edge));
        let tag = |g: &Graph<'_>, t: &Tag| format!("{:?}", (t.rf, t.mm, t.clk_edge, t.is_clock, crpr(g, t), &t.states, t.latency, t.segment_start));
        let path = |g: &Graph<'_>, p: &Path| {
            let prev = p.prev.map(|q| (g.vname(q.vertex), tag(g, &q.tag), format!("{:?}", crate::incr::IncTimer::edge_key(g, q.edge)), q.arc));
            format!("{} {:08x} {:08x} {prev:?}", tag(g, &p.tag), p.arrival.to_bits(), p.required.to_bits())
        };
        for v in (0..g.vertices.len()).filter(|&v| !g.is_free_vertex(v)) {
            let name = g.vname(v);
            let Some(&u) = at.get(&name) else { return Some(format!("{name}: not in the fresh search")) };
            let flags = |s: &Search<'_, '_>, v: usize| [s.is_reg_clk[v], s.internal_from[v], s.internal_from_break[v], s.internal_to[v], s.internal_to_break[v], s.latch_data[v], s.clk_network[v], s.clock_leaf[v], s.gated.contains_key(&v)];
            if flags(self, v) != flags(fresh, u) {
                return Some(format!("{name}: flags {:?}, fresh {:?}", flags(self, v), flags(fresh, u)));
            }
            let of = |g: &Graph<'_>, ps: &[Path]| ps.iter().map(|p| path(g, p)).collect::<Vec<_>>();
            let (ours, theirs) = (of(g, &self.paths[v]), of(f, &fresh.paths[u]));
            if ours != theirs {
                return Some(format!("{name}: paths {ours:?}, fresh {theirs:?}"));
            }
            // each in-edge's sense and condition under the constants, by key
            let edges = |s: &Search<'_, '_>, g: &Graph<'_>, v: usize| {
                let mut e: Vec<String> = g.in_edges[v].iter().map(|&e| format!("{:?} {} {:?} {}", crate::incr::IncTimer::edge_key(g, e), s.sim.disabled_cond[e], s.sim.sense[e], s.latch_en.contains_key(&e))).collect();
                e.sort();
                e
            };
            if edges(self, g, v) != edges(fresh, f, u) {
                return Some(format!("{name}: edges under constants"));
            }
        }
        None
    }

    /// Search in the graph's own vertex order — the order vertices were created in: instances in
    /// netlist order (each cell's pins in library order), then the top ports.
    pub fn in_graph_order(graph: &'g Graph<'a>, sdc: &'g Sdc) -> Search<'g, 'a> {
        Search::new(graph, sdc, (0..graph.vertices.len()).collect())
    }

    /// `vertex_id[v]`: the creation-order id of vertex `v`.
    pub fn new(graph: &'g Graph<'a>, sdc: &'g Sdc, vertex_id: Vec<usize>) -> Search<'g, 'a> {
        let n = graph.vertices.len();
        let mut is_reg_clk = vec![false; n];
        for (e, ed) in graph.edges.iter().enumerate() {
            if let EdgeKind::Gate { set } = ed.kind {
                if matches!(graph.arc_set(e, set).role, Role::RegClkToQ | Role::LatchEnToQ) {
                    is_reg_clk[ed.from] = true;
                }
            }
        }
        let input_delay = port_delays(&sdc.input_delays);
        let output_delay = port_delays(&sdc.output_delays);
        let (mut internal_from, mut internal_from_break, mut internal_to, mut internal_to_break) = (vec![false; n], vec![false; n], vec![false; n], vec![false; n]);
        if !sdc.path_delays.is_empty() {
            // the graph's own name index (built once; the last vertex of a repeated name, as a
            // collect here would keep)
            let index = graph.index();
            let has_check = |v: usize| graph.in_edges[v].iter().any(|&e| matches!(graph.edges[e].kind, EdgeKind::Gate { set } if is_check_role(graph.arc_set(e, set).role)));
            // `recordPathDelayInternalFrom` / `To` are made for path delays only (`makePathDelay`).
            for pd in sdc.path_delays.iter().filter(|pd| pd.is_path_delay()) {
                // `recordPathDelayInternalFrom`: not `isExceptionStartpoint`.
                for &v in pd.from_pins.iter().filter_map(|p| index.get(p.as_str())) {
                    let top_input = graph.is_port(v) && graph.vertices[v].is_driver;
                    if !(top_input || is_reg_clk[v]) {
                        internal_from[v] = true;
                        internal_from_break[v] |= pd.break_path;
                    }
                }
                // `recordPathDelayInternalTo`: not `hasLibertyCheckTo` nor a top port.
                for &v in pd.to_pins.iter().filter_map(|p| index.get(p.as_str())) {
                    if !(has_check(v) || graph.is_port(v)) {
                        internal_to[v] = true;
                        internal_to_break[v] |= pd.break_path;
                    }
                }
            }
        }
        let sim = sim_edges(graph);
        let (latch_en, latch_data) = latch_enables(graph);
        let clk_network = clock_network(graph, sdc);
        let clock_leaf = (0..graph.vertices.len()).map(|v| { let name = graph.vname(v); sdc.clocks.iter().any(|c| !c.source.is_empty() && name == c.source) }).collect();
        let mut search = Search { graph, sdc, paths: vec![Vec::new(); n], vertex_id, input_delay, output_delay, is_reg_clk, internal_from, internal_from_break, internal_to, internal_to_break, sim, latch_en, latch_data, clk_network, clock_leaf, clks_only: false, gated: HashMap::new(), first_to: sdc.first_to(), stored_at: Vec::new() };
        search.gated = search.gated_clk_enables();
        search
    }

    /// `GatedClk::isGatedClkEnable` for every instance input pin (gated clock checks are on by
    /// default): not in the clock network, searched from; a combinational arc to an output in the
    /// clock network whose function gates another port's clock (`isClkGatingFunc`, ports in cell
    /// order) — that clock pin in the clock network; kept when the clock pin has a register clock
    /// pin downstream in the clock network (`hasDownstreamClkPin`).
    fn gated_clk_enables(&self) -> HashMap<usize, (usize, bool)> {
        let g = self.graph;
        let mut out = HashMap::new();
        if self.sdc.clocks.is_empty() {
            return out;
        }
        let index = g.pin_index();
        for (v, vx) in g.vertices.iter().enumerate() {
            let (Some(lib), Some(cell_name), Some(port), crate::netlist::Conn::Inst(i, _)) = (vx.lib, vx.cell.as_deref(), vx.port(), &vx.conn) else { continue };
            let cell = &g.libs[lib].cells[cell_name];
            if vx.is_driver || self.clk_network[v] || !self.search_from(v) || cell.port(port).is_none_or(|p| p.direction != crate::liberty::Direction::Input) {
                continue;
            }
            let inst = &g.netlist.insts[*i].0;
            'edges: for &e in &g.out_edges[v] {
                let EdgeKind::Gate { set } = g.edges[e].kind else { continue };
                let gclk = g.edges[e].to;
                if g.arc_set(e, set).role != Role::Combinational || !self.search_to(gclk) || !self.search_thru(e) || !self.clk_network[gclk] {
                    continue;
                }
                let Some(f) = g.vertices[gclk].port().and_then(|op| cell.port(op)).and_then(|p| p.function.as_deref()).and_then(|f| crate::func_expr::FuncExpr::parse(f).ok()) else { continue };
                let mut fports = Vec::new();
                func_ports(&f, &mut fports);
                for clk_port in cell.ports.iter().map(|p| p.name.as_str()).filter(|p| fports.iter().any(|f| f == p) && *p != port) {
                    let Some(one) = clk_gating_func(&f, port, clk_port) else { continue };
                    let Some(&clk_v) = index.get(&format!("{inst}/{clk_port}")) else { continue };
                    if self.clk_network[clk_v] {
                        if self.has_downstream_clk_pin(clk_v) {
                            out.insert(v, (clk_v, one));
                        }
                        break 'edges;
                    }
                }
            }
        }
        out
    }

    /// `Vertex::hasDownstreamClkPin`: a register clock pin reachable in the clock network.
    fn has_downstream_clk_pin(&self, v: usize) -> bool {
        let mut seen = vec![false; self.graph.vertices.len()];
        let mut stack = vec![v];
        while let Some(u) = stack.pop() {
            if self.is_reg_clk[u] {
                return true;
            }
            for &e in &self.graph.out_edges[u] {
                let to = self.graph.edges[e].to;
                if self.clk_network[to] && !seen[to] && !self.is_check(e) {
                    seen[to] = true;
                    stack.push(to);
                }
            }
        }
        false
    }

    /// Whether `v` is a gated clock enable pin (an end: `Search::isEndpoint`).
    pub fn is_gated_clk_enable(&self, v: usize) -> bool {
        self.gated.contains_key(&v)
    }

    /// `VisitPathEnds::visitGatedClkEnd` → `PathEndGatedClock` (no `set_clock_gating_check`:
    /// margin 0): a clocked data path at a gated clock enable, against the gate's clock pin clock
    /// paths of the target min/max and the active value's transition (`gatedClkActiveTrans`: its
    /// leading edge for max, the trailing for min); required by the gated clock setup (setup's
    /// cycle) or hold (same cycle as the setup) accounting, + the target's network delay, ± CRPR.
    fn gated_clk_ends(&self, i: usize, path: &Path, src_edge: usize, clk_v: usize, one: bool, req: &mut [f32]) {
        let mm = path.tag.mm;
        let leading = if one { crate::liberty::RISE } else { crate::liberty::FALL };
        let clk_rf = if mm == MAX { leading } else { 1 - leading };
        for tgt in &self.paths[clk_v] {
            let Some(tgt_edge) = tgt.tag.clk_edge else { continue };
            // `visitGatedClkEnd`: `sameClockGroup(src_clk, clk)`
            if tgt.tag.mm != 1 - mm || tgt.tag.rf != clk_rf || !tgt.tag.is_clock || !self.sdc.same_clock_group(src_edge / 2, tgt_edge / 2) {
                continue;
            }
            let acct = self.accting(src_edge, tgt_edge);
            let latency = self.tgt_clk_delay(tgt);
            let crpr = self.check_crpr(path, clk_v, tgt);
            // `clockGatingMargin`: no `set_clock_gating_check`, 0.
            let margin = 0.0f32;
            let unc = self.sdc.check_clk_uncertainty(Some(src_edge), tgt_edge, mm);
            if mm == MAX {
                let tgt_clk_arrival = ((0.0 + latency) + acct.required[ACCT_SETUP]) + unc;
                Self::required_set(req, i, (tgt_clk_arrival - margin) + crpr, MAX);
            } else {
                let tgt_clk_arrival = ((0.0 + latency) + acct.required[crate::sdc::ACCT_GCLK_HOLD]) + unc;
                Self::required_set(req, i, (tgt_clk_arrival + margin) + (0.0 - crpr), MIN);
            }
        }
    }

    /// `SearchThru::searchTo`: fanin paths are broken at a path delay's internal `-from` pin, and
    /// a constant is never entered (`SearchPred0::searchTo`).
    /// `EvalPred::searchTo`: not a constant, not a clock's source pin (its arrival is the clock's
    /// own) unless a path delay ends there, not a breaking path delay `-from` pin.
    fn search_to(&self, v: usize) -> bool {
        !self.internal_from_break[v] && !self.graph.is_constant(v) && !(self.clock_leaf[v] && !self.internal_to[v])
    }

    /// `SearchPred0::searchFrom`: nothing leaves a constant.
    fn search_from(&self, v: usize) -> bool {
        !self.graph.is_constant(v)
    }

    /// `hasFanin(vertex, search_thru_)`: searched to, over a non-check edge.
    fn has_fanin(&self, v: usize) -> bool {
        self.search_to(v) && self.graph.in_edges[v].iter().any(|&e| self.search_thru(e) && self.search_from(self.graph.edges[e].from))
    }

    /// `SearchPred0::searchThru`: not a check, not disabled by a `when` under the constants, not of
    /// sense none, and not a register's preset/clear arc — those are disabled by default
    /// (`preset_clr_arcs_enabled` false, which no job here changes), so no path runs from an
    /// asynchronous reset through to the register's output.
    fn search_thru(&self, e: usize) -> bool {
        !self.is_check(e) && !self.sim.disabled_cond[e] && self.sim.sense[e] != SimSense::None && self.role(e) != Some(Role::RegSetClr) && !self.graph.is_disabled_loop(e)
    }

    /// `searchThru(from, from_rf, edge, to, to_rf)`: `searchThruTimingSense`, then
    /// `searchThruSimEdge` at both ends — a pin a rising / falling case value holds is searched
    /// from and to in that transition only.
    fn search_thru_sense(&self, e: usize, from_rf: usize, to_rf: usize) -> bool {
        let held = &self.graph.sdc.sim_transitions;
        let sim_edge = |v: usize, rf: usize| held.is_empty() || held.get(&self.graph.vname(v)).is_none_or(|&only| only == rf);
        let ed = &self.graph.edges[e];
        self.search_thru_timing_sense(e, from_rf, to_rf) && sim_edge(ed.from, from_rf) && sim_edge(ed.to, to_rf)
    }

    /// `searchThruTimingSense`: the arc's transitions against the edge's sense under constants.
    fn search_thru_timing_sense(&self, e: usize, from_rf: usize, to_rf: usize) -> bool {
        match self.sim.sense[e] {
            SimSense::Positive => from_rf == to_rf,
            SimSense::Negative => from_rf != to_rf,
            SimSense::None => false,
            SimSense::Unknown | SimSense::NonUnate => true,
        }
    }

    /// `SearchPred0::searchFrom` / `searchTo` as the resizer's cone search asks them: not a
    /// constant (no `set_disable_timing` pin is modelled). Unlike the arrival search's `searchTo`,
    /// no clock source or path delay pin is excluded.
    pub fn pred0_from(&self, v: usize) -> bool {
        !self.graph.is_constant(v)
    }

    pub fn pred0_to(&self, v: usize) -> bool {
        !self.graph.is_constant(v)
    }

    /// `SearchPredCombLogic::searchThru` (the resizer's fan-in / fan-out cones): `SearchPred1` —
    /// `SearchPred0::searchThru` (not a check, not disabled under the constants, not of sense none,
    /// not a preset/clear arc, not a bidirect instance path while those are off by default) and no
    /// disabled loop (a levelized graph has none) — and not a register clock-to-Q or latch D-to-Q
    /// edge, so a cone stops at sequential cells.
    pub fn comb_logic_thru(&self, e: usize) -> bool {
        self.search_thru(e)
            && !self.graph.bidirect_inst_paths.contains(&e)
            && !matches!(self.role(e), Some(Role::RegClkToQ) | Some(Role::LatchDtoQ))
    }

    /// Whether a gate edge into `v` is a register clock-to-Q arc (the resizer's `isRegOutput`).
    pub fn is_reg_output(&self, v: usize) -> bool {
        self.graph.in_edges[v].iter().any(|&e| self.role(e) == Some(Role::RegClkToQ))
    }

    /// `hasFanout(vertex, search_thru_)`: a non-check edge to a vertex searched to.
    pub fn has_fanout(&self, v: usize) -> bool {
        self.search_from(v) && self.graph.out_edges[v].iter().any(|&e| self.search_thru(e) && self.search_to(self.graph.edges[e].to))
    }

    /// `Search::isEndpoint`: with fanin, and an enabled timing check (`hasEnabledChecks`), or a constrained end (a top output, an
    /// output delay), or no fanout, or a path delay's internal `-to` pin.
    pub fn is_endpoint(&self, v: usize) -> bool {
        let vx = &self.graph.vertices[v];
        let constrained = self.graph.is_port(v) && (!vx.is_driver || self.output_delay.contains_key(&self.graph.vname(v)));
        let checks = self.graph.in_edges[v].iter().any(|&e| self.check_edge_enabled(e));
        self.has_fanin(v) && (checks || constrained || !self.has_fanout(v) || self.internal_to[v] || self.gated.contains_key(&v))
    }

    /// Whether every searched fanout edge of `v` is a latch D -> Q edge — across which no required
    /// time propagates (`RequiredVisitor::visitFromToPath`), so an end there takes its slack from
    /// its own checks alone.
    pub fn fanout_only_latch_d_to_q(&self, v: usize) -> bool {
        self.graph.out_edges[v].iter().filter(|&&e| self.search_thru(e) && self.search_to(self.graph.edges[e].to)).all(|&e| self.role(e) == Some(Role::LatchDtoQ))
    }

    /// `LibertyPort::isLatchOutput`: the Q of a latch D -> Q edge with an enable.
    pub fn is_latch_output(&self, v: usize) -> bool {
        self.latch_en.keys().any(|&e| self.graph.edges[e].to == v)
    }

    /// The latch outputs a latch data pin drives through its D -> Q edges.
    pub fn latch_outputs_of(&self, v: usize) -> Vec<usize> {
        let mut out: Vec<usize> = self.latch_en.keys().filter(|&&e| self.graph.edges[e].from == v).map(|&e| self.graph.edges[e].to).collect();
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Whether `v` is a path delay's internal `-to` pin whose fanout the search breaks.
    pub fn is_path_delay_internal_to_break(&self, v: usize) -> bool {
        self.internal_to_break[v]
    }

    /// `ClkNetwork::isClock`: the vertex is on a clock's network.
    pub fn is_clock(&self, v: usize) -> bool {
        self.clk_network[v]
    }

    /// `Sta::vertexWorstSlackPath(vertex, min_max)`: of the vertex's paths of that min/max, in tag
    /// order, the first with the fuzzily least slack — strictly less than `INF`, so an
    /// unconstrained vertex has none.
    pub fn worst_slack_path(&self, v: usize, mm: usize) -> Option<&Path> {
        let mut worst = None;
        let mut min_slack = INF;
        for p in self.paths[v].iter().filter(|p| p.tag.mm == mm) {
            let s = if mm == MAX { p.required - p.arrival } else { p.arrival - p.required };
            if crate::fuzzy::less(s, min_slack) {
                min_slack = s;
                worst = Some(p);
            }
        }
        worst
    }

    /// `Sta::vertexWorstArrivalPath(vertex, min_max)`: the first path of that min/max with the
    /// fuzzily latest arrival (earliest, for min), from the min/max's initial value.
    pub fn worst_arrival_path(&self, v: usize, mm: usize) -> Option<&Path> {
        let mut worst = None;
        let mut worst_arrival = if mm == MAX { -INF } else { INF };
        for p in self.paths[v].iter().filter(|p| p.tag.mm == mm) {
            let later = if mm == MAX { crate::fuzzy::greater(p.arrival, worst_arrival) } else { crate::fuzzy::less(p.arrival, worst_arrival) };
            if later {
                worst_arrival = p.arrival;
                worst = Some(p);
            }
        }
        worst
    }

    /// `Sta::arrival(vertex, rf, scenes, min_max)` for one transition: the latest arrival of its
    /// paths (the earliest, for min); the min/max's initial value (±`INF`) with none.
    pub fn arrival_rf(&self, v: usize, rf: usize, mm: usize) -> f32 {
        let mut arrival = if mm == MAX { -INF } else { INF };
        for p in self.paths[v].iter().filter(|p| p.tag.mm == mm && p.tag.rf == rf) {
            let later = if mm == MAX { crate::fuzzy::greater(p.arrival, arrival) } else { crate::fuzzy::less(p.arrival, arrival) };
            if later {
                arrival = p.arrival;
            }
        }
        arrival
    }

    /// `Sta::required(vertex, rf, scenes, min_max)` for one transition: the earliest required of
    /// its max paths (the latest, for min) — the OPPOSITE min/max's order; its initial value
    /// (±`INF`) with none.
    pub fn required_rf(&self, v: usize, rf: usize, mm: usize) -> f32 {
        let mut required = if mm == MAX { INF } else { -INF };
        for p in self.paths[v].iter().filter(|p| p.tag.mm == mm && p.tag.rf == rf) {
            let first = if mm == MAX { crate::fuzzy::less(p.required, required) } else { crate::fuzzy::greater(p.required, required) };
            if first {
                required = p.required;
            }
        }
        required
    }

    /// `PathExpanded::size()` (generated clock sources not expanded): the path and every path
    /// before it, back to the first — through the launching clock's own path. Before the start is
    /// found (a register clock-to-Q or latch enable-to-Q arc), a latch D-to-Q arc ends it after
    /// the latch's D path.
    pub fn expanded_size(&self, p: &Path) -> usize {
        let mut n = 0;
        let mut found_start = false;
        let mut cur = Some(p);
        while let Some(q) = cur {
            let prev = self.prev_path(q);
            if let (false, Some(_), Some(pv)) = (found_start, prev, q.prev) {
                match self.role(pv.edge) {
                    Some(Role::RegClkToQ) | Some(Role::LatchEnToQ) => found_start = true,
                    Some(Role::LatchDtoQ) => return n + 2,
                    _ => {}
                }
            }
            n += 1;
            cur = prev.map(|(_, q)| q);
        }
        n
    }

    /// Whether a CLOCK arrival reaches `v` (`Search::clocks(vertex)` is not empty): a data path's
    /// tag carries its launching clock too, and does not count.
    pub fn has_clock_arrival(&self, v: usize) -> bool {
        self.paths[v].iter().any(|p| p.tag.is_clock)
    }

    /// `Power::findClk`: the fastest clock among the vertex's arrivals — strictly faster, so of
    /// equal periods the first path's clock.
    pub fn find_clk(&self, v: usize) -> Option<&crate::sdc::Clock> {
        let mut clk: Option<&crate::sdc::Clock> = None;
        for p in &self.paths[v] {
            if let Some(e) = p.tag.clk_edge {
                let c = self.edge_clock(e);
                if clk.is_none_or(|k| c.period < k.period) {
                    clk = Some(c);
                }
            }
        }
        clk
    }

    /// The clock of clock edge `e` (`ClockEdge::index`: clock × 2 + transition).
    pub fn edge_clock(&self, e: usize) -> &crate::sdc::Clock {
        &self.sdc.clocks[e / 2]
    }

    /// Whether clock edge `e`'s clock is propagated (`ClkInfo::isPropagated`).
    /// `StaState::crprActive`: the analysis type is on-chip variation (the reference's default,
    /// the only one modelled) AND CRPR is enabled ([`crate::graph::SdcEnv::crpr_disabled`]).
    /// Inactive, no tag carries a CRPR clock path (`clkInfoWithCrprClkPath`, `thruClkInfo`, the
    /// latch enable's in `latchOutArrival`), so no check gets a credit and nothing is pruned.
    pub fn crpr_active(&self) -> bool {
        !self.graph.sdc.crpr_disabled
    }

    pub fn propagated(&self, e: usize) -> bool {
        self.sdc.clocks.get(e / 2).is_some_and(|c| c.propagated)
    }

    /// The time of clock edge `e`.
    pub fn edge_time(&self, e: usize) -> f32 {
        self.sdc.clocks.get(e / 2).map_or(0.0, |c| c.edge_time(e % 2))
    }

    /// `CycleAccting` from source clock edge `src` to target clock edge `tgt`.
    fn accting(&self, src: usize, tgt: usize) -> crate::sdc::Accting {
        crate::sdc::cycle_accting(self.edge_clock(src), src % 2, self.edge_clock(tgt), tgt % 2)
    }

    pub(crate) fn role(&self, e: usize) -> Option<Role> {
        match self.graph.edges[e].kind {
            EdgeKind::Gate { set } => Some(self.graph.arc_set(e, set).role),
            EdgeKind::Wire | EdgeKind::Free => None,
        }
    }

    pub(crate) fn is_check(&self, e: usize) -> bool {
        self.role(e).is_some_and(is_check_role)
    }

    /// `VisitPathEnds::checkEdgeEnabled`: a timing check that is made — not from a constant pin
    /// (`EvalPred::searchFrom`), and not off by its `when` under the constants
    /// (`Sim::isDisabledCond`). A memory states one check per mode and gives an unused mode a
    /// placeholder of hundreds of ns, which must not be checked with the mode pins tied.
    pub(crate) fn check_edge_enabled(&self, e: usize) -> bool {
        self.graph.is_timed_check(e) && !self.sim.disabled_cond[e] && (self.graph.sdc.constants.is_empty() || !self.graph.is_constant(self.graph.edges[e].from))
    }

    /// The (at most two) arcs from `from_rf`, in arc order.
    pub(crate) fn arcs_from(&self, e: usize, from_rf: usize) -> Vec<ArcRef> {
        match self.graph.edges[e].kind {
            EdgeKind::Wire => vec![ArcRef { index: from_rf, to_rf: from_rf }],
            EdgeKind::Free => Vec::new(),
            EdgeKind::Gate { set } => self.graph.arc_set(e, set).arcs.iter().enumerate().filter(|(_, a)| a.from_rf == from_rf).map(|(k, a)| ArcRef { index: k, to_rf: a.to_rf }).collect(),
        }
    }

    fn arc_delay(&self, e: usize, arc: usize, mm: usize) -> f32 {
        self.graph.delay[e][arc][mm]
    }

    /// `Search::deratedDelay`: the arc's delay at the analysis point of `dcalc_mm` times the
    /// `set_timing_derate` factor of a clock (`is_clk`) or data path of min/max `mm`
    /// (`delayProduct`). With no derate the factor is 1 and the delay unchanged.
    pub(crate) fn derated_delay(&self, e: usize, arc: usize, is_clk: bool, mm: usize, dcalc_mm: usize) -> f32 {
        self.graph.delay[e][arc][dcalc_mm] * self.graph.timing_derate(e, arc, is_clk, mm)
    }

    /// A timing check arc's margin (`PathEndCheck::margin` and the like): the derated delay of a
    /// data path (`is_clk` false).
    fn check_margin(&self, e: usize, arc: usize, mm: usize) -> f32 {
        self.derated_delay(e, arc, false, mm, mm)
    }

    /// The clock-tree delay a macro states for its own clock pin, where its clock is ideal: 0 at any
    /// other pin. The library's times include that tree and an ideal clock has none, so the
    /// reference takes it out of the clock-to-Q (`PathVisitor::visitFromPath`) and of a check's
    /// required time (`PathEndCheck::macroClkTreeDelay`). Read at the clock PATH's slew, the
    /// vertex's own (`Path::slew`), not at the ideal clock's, which the clock-to-Q and the check are.
    fn macro_clk_tree_delay(&self, ck_v: usize, ck: &Path) -> f32 {
        if ck.tag.clk_edge.is_none_or(|e| self.propagated(e)) {
            return 0.0;
        }
        let vx = &self.graph.vertices[ck_v];
        let (Some(lib), Some(name), Some(port)) = (vx.lib, vx.cell.as_deref(), vx.port()) else { return 0.0 };
        let cell = &self.graph.libs[lib].cells[name];
        if !cell.is_macro {
            return 0.0;
        }
        cell.clk_tree_delay(port, self.graph.slew[ck_v][ck.tag.rf][ck.tag.mm], ck.tag.rf, ck.tag.mm)
    }

    /// `Graph::arcDelay`: edge `e`'s delay on arc `arc` (an index into its arc set) for min/max `mm`.
    pub fn edge_arc_delay(&self, e: usize, arc: usize, mm: usize) -> f32 {
        self.arc_delay(e, arc, mm)
    }

    /// `Search::thruTag`: the tag a path tagged `from` takes through edge `e` to transition
    /// `to_rf`, as a DATA path — `mutateTag` with the clock info kept, `to_is_clk` and
    /// `to_is_segment_start` false and no input delay (so a clock tag comes out a data tag on the
    /// same clock). No search predicate is applied (the caller walks the edges it wants). None
    /// (the reference's null): a false path completes on the edge.
    pub fn thru_tag(&self, from: &Tag, e: usize, to_rf: usize) -> Option<Tag> {
        // `thruTag` passes `from_is_clk` false.
        let states = self.mutate_states(from.states, e, false, from.mm)?;
        Some(Tag::new(TagData { rf: to_rf, states, is_clock: false, segment_start: false, ..**from }))
    }

    /// `Path::vertexPath(vertex, tag)`: the path of `v` with exactly this tag.
    pub fn vertex_path(&self, v: usize, tag: &Tag) -> Option<&Path> {
        self.paths[v].iter().find(|p| p.tag == *tag)
    }

    /// The arcs of edge `e` from transition `from_rf`, in arc order: (arc index, to transition).
    pub fn edge_arcs_from(&self, e: usize, from_rf: usize) -> Vec<(usize, usize)> {
        self.arcs_from(e, from_rf).into_iter().map(|a| (a.index, a.to_rf)).collect()
    }

    /// For the roles this subset has: the tag a path takes through
    /// one arc, the arc's delay, and the arrival it arrives with.
    pub(crate) fn visit_from_path(&self, from_v: usize, from: &Path, e: usize, arc: &ArcRef) -> Option<(Tag, f32, f32)> {
        let to_v = self.graph.edges[e].to;
        if !self.search_from(from_v) || !self.search_to(to_v) || !self.search_thru(e) || !self.search_thru_sense(e, from.tag.rf, arc.to_rf) {
            return None;
        }
        let mm = from.tag.mm;
        let role = self.role(e);
        // `ArrivalVisitor::visitFromPath`: a clock path through the clock network derates as clock
        // (`to_propagates_clk`, no stop here); a launch, a latch D->Q and a data path as data.
        let is_clk = from.tag.is_clock && !matches!(role, Some(Role::RegClkToQ | Role::LatchEnToQ | Role::LatchDtoQ));
        let delay = self.derated_delay(e, arc.index, is_clk, mm, mm);
        match role {
            // A latch's EN -> Q launches as a register's CLK -> Q (`genericRole() == regClkToQ`).
            Some(Role::RegClkToQ | Role::LatchEnToQ) => {
                // Only clocked clock paths launch, keeping the clock path's CRPR
                // path — or taking this clock path when it has none. ⛔ `ClkInfo` keeps a CRPR
                // path only for a PROPAGATED clock (`crpr_clk_path_(is_propagated ? … :
                // nullptr)`): under an ideal clock every register's launch shares one tag.
                // `(clk_edge == nullptr && isSegmentStart())`: an unclocked register clock pin's
                // seed launches too, unclocked, at its arrival (`clkPathArrival` of a non-clock path).
                if from.tag.clk_edge.is_none() && from.tag.segment_start {
                    // `exceptionFromStates` false: a false path from the pin starts nothing.
                    let states = self.sdc.from_states(&self.thru_pin(from_v, false, &self.graph.vname(from_v)), false, mm)?;
                    let states = self.mutate_states(states, e, false, mm)?;
                    let tag = Tag::new(TagData { rf: arc.to_rf, mm, clk_edge: None, is_clock: false, crpr: None, states, latency: 0, segment_start: false });
                    return Some((tag, delay, from.arrival + delay));
                }
                if !from.tag.is_clock || from.tag.clk_edge.is_none() {
                    return None;
                }
                let delay = delay - self.macro_clk_tree_delay(from_v, from);
                // `clkInfoWithCrprClkPath`: only while CRPR is active
                let crpr = from.tag.crpr.or(Some(CrprPath { vertex: from_v, rf: from.tag.rf, mm, clk_edge: from.tag.clk_edge.unwrap() })).filter(|c| self.crpr_active() && self.propagated(c.clk_edge));
                // `fromRegClkTag`: the states of the path delays from the clock pin (or the
                // clock), then `thruTag` over the clock-to-Q edge — no tag when a false path from
                // the pin is complete there.
                let states = self.sdc.from_states(&self.thru_pin(from_v, false, &self.graph.vname(from_v)), true, mm)?;
                let states = self.mutate_states(states, e, false, mm)?;
                let tag = Tag::new(TagData { rf: arc.to_rf, mm, clk_edge: from.tag.clk_edge, is_clock: false, crpr, states, latency: from.tag.latency, segment_start: false });
                // `clkPathArrival`: an IDEAL clock launches at its edge + its latency (no insertion
                // set), whatever the clock network's delays.
                let launch = if self.propagated(from.tag.clk_edge.unwrap()) { from.arrival } else { self.ideal_clk_arrival(&from.tag) };
                Some((tag, delay, launch + delay))
            }
            // `Latches::latchOutArrival`: max data paths only, clocked.
            Some(Role::LatchDtoQ) => {
                if mm != MAX || from.tag.clk_edge.is_none() {
                    return None;
                }
                self.latch_out_arrival(from_v, from, e, arc)
            }
            _ if from.tag.is_clock => {
                // A clock path through a clock-network arc.
                let to_is_clk = matches!(role, None | Some(Role::Combinational));
                // `arc_delay_opp`: the other analysis point's delay, derated for THIS min/max
                let opp = self.derated_delay(e, arc.index, is_clk, mm, 1 - mm);
                let min_max_eq = crate::fuzzy::equal(delay, opp);
                let from_is_reg_clk = self.is_reg_clk[from_v];
                // `thruClkInfo`: the CRPR path set here is dropped again by `ClkInfo` for a clock
                // that is not propagated.
                let crpr = if self.crpr_active() && ((!to_is_clk && !from_is_reg_clk) || (self.is_reg_clk[to_v] && min_max_eq)) {
                    Some(CrprPath { vertex: from_v, rf: from.tag.rf, mm, clk_edge: from.tag.clk_edge.unwrap() })
                } else {
                    from.tag.crpr
                }
                .filter(|c| self.propagated(c.clk_edge));
                // `thruClkTag`: `from_is_clk` is the tag's (a clock's).
                let states = self.mutate_states(from.tag.states, e, true, mm)?;
                // `thruClkInfo`: a latency on the pin (for the clock EDGE's transition) replaces
                // the one carried (pin before hierarchical pin; no hierarchy here).
                let edge = from.tag.clk_edge.unwrap();
                let latency = self.edge_clock(edge).pin_latency(&self.graph.vname(to_v), edge % 2, mm).map_or(from.tag.latency, f32::to_bits);
                let tag = Tag::new(TagData { rf: arc.to_rf, mm, clk_edge: from.tag.clk_edge, is_clock: to_is_clk, crpr, states, latency, segment_start: false });
                Some((tag, delay, from.arrival + delay))
            }
            // `visitFromPath`: a data arc out of an internal `-to` pin is broken (and into an
            // internal `-from` pin, above).
            _ if self.internal_to_break[from_v] => None,
            _ => {
                // A data path keeps its tag, its states mutated.
                let states = self.mutate_states(from.tag.states, e, false, mm)?;
                let tag = Tag::new(TagData { rf: arc.to_rf, states, ..*from.tag });
                Some((tag, delay, from.arrival + delay))
            }
        }
    }

    /// `Search::mutateTag`'s states over edge `e` ([`Sdc::mutate`]); None stops the path.
    fn mutate_states(&self, states: States, e: usize, from_is_clk: bool, mm: usize) -> Option<States> {
        if states == States::NONE && !self.sdc.has_thrus() {
            return Some(states);
        }
        let edge = &self.graph.edges[e];
        let wire = matches!(edge.kind, crate::graph::EdgeKind::Wire);
        self.sdc.mutate(states, &self.thru_pin(edge.from, false, &self.graph.vname(edge.from)), &self.thru_pin(edge.to, wire, &self.graph.vname(edge.to)), from_is_clk, mm)
    }

    /// Vertex `v` as a `-through` point sees it: its pin, net and instance; `wire`: the edge into
    /// it is a wire edge (a net's driver-to-load pair).
    pub(crate) fn thru_pin<'s>(&'s self, v: usize, wire: bool, name: &'s str) -> crate::sdc::ThruPin<'s> {
        let vx = &self.graph.vertices[v];
        let net = self.graph.vertex_net[v].map(|n| self.graph.netlist.nets[n].name.as_str());
        let inst = match &vx.conn {
            crate::netlist::Conn::Inst(i, _) => Some(self.graph.netlist.insts[*i].0.as_str()),
            crate::netlist::Conn::Port(_) => None,
        };
        // `direction(to_pin)->isAnyOutput() || isLatchData(to_pin)`: latch data pins are outside
        // the subset an exception is modelled on (`exception_modelled`).
        crate::sdc::ThruPin { pin: name, net, inst, wire, output_or_latch_data: vx.is_driver && inst.is_some() }
    }

    /// The first vertex named `pin` (a bidirect pin's two share the name; the first is its load),
    /// as a scan in vertex order finds it, from the graph's name index: a lookup, not a scan per
    /// name, which on a design of millions of pins and an exception naming hundreds would be
    /// billions of names made.
    fn vertex_named(&self, pin: &str) -> Option<usize> {
        self.graph.index().get(pin).map(|&v| *self.graph.vertices_named(v).start())
    }

    /// Whether every path delay is of the form this search models, else what is not: `-from` pins
    /// or the clock, `-to` pins or the clock, never an output delay; a max delay without
    /// `-ignore_clock_latency` only with no clock; an internal `-from` to a checked pin only with no
    /// clock; at most 64.
    pub fn constraints_modelled(&self) -> Result<(), String> {
        if let Some(why) = &self.sim.error {
            return Err(format!("{why}: not modelled"));
        }
        // One state slot per exception, one more per `-through` after the first point.
        if self.sdc.state_slots() > 64 {
            return Err(format!("{} exception states: not modelled (64 are)", self.sdc.state_slots()));
        }
        // `latchBorrowInfo` reads the enable's insertion as well, which `latch_required` does not.
        let inserted = self.sdc.clocks.iter().any(|c| c.insertion.iter().flatten().flatten().any(Option::is_some));
        if inserted && self.latch_data.iter().any(|&l| l) {
            return Err("set_clock_latency -source on a design with latches: not modelled".into());
        }
        let find = |pin: &str| self.vertex_named(pin);
        for pd in &self.sdc.path_delays {
            for t in &pd.thrus {
                if let Some(p) = t.pins.iter().find(|p| find(p).is_none()) {
                    return Err(format!("-through {p}: no such pin"));
                }
            }
            if !pd.is_path_delay() {
                self.exception_modelled(pd)?;
                continue;
            }
            let cmd = if pd.min_max == MAX { "set_max_delay" } else { "set_min_delay" };
            // `-from` / `-to` "the clock" names no clock among several.
            if (pd.from_clock || pd.to_clock) && self.sdc.clocks.len() > 1 {
                return Err(format!("{cmd} -from / -to a clock with several clocks: not modelled"));
            }
            if (pd.from_pins.is_empty() && !pd.from_clock) || (pd.to_pins.is_empty() && !pd.to_clock) || (pd.from_clock && !pd.from_pins.is_empty()) || (pd.to_clock && !pd.to_pins.is_empty()) {
                return Err(format!("{cmd} without -from / -to, or -from / -to both pins and the clock: not modelled"));
            }
            // A path delay ending at an output delay (`visitOutputDelayEnd1`) is not modelled.
            // To model it: since OpenSTA `1e3a919` (#585) its target clock delay is the output
            // delay end's (source insertion unless the delay includes source latency, plus the
            // ideal `set_clock_latency` unless propagated or network latency is included), not 0.
            if (pd.to_clock && !self.sdc.output_delays.is_empty()) || pd.to_pins.iter().any(|p| self.output_delay.contains_key(p)) {
                return Err(format!("{cmd} -to an output delay: not modelled"));
            }
            let mut internal_from = false;
            for pin in &pd.from_pins {
                let Some(v) = find(pin) else { return Err(format!("{cmd} -from {pin}: no such pin")) };
                internal_from |= self.internal_from[v];
            }
            for pin in &pd.to_pins {
                let Some(v) = find(pin) else { return Err(format!("{cmd} -to {pin}: no such pin")) };
                // An unclocked path into a clocked check would read the target clock's latency.
                let check = self.graph.in_edges[v].iter().any(|&e| self.graph.is_timed_check(e));
                if internal_from && check && !self.sdc.clocks.is_empty() {
                    return Err(format!("{cmd} -from an internal pin -to the checked pin {pin} on a clocked design: not modelled"));
                }
            }
        }
        Ok(())
    }

    /// Whether a false path or multicycle path is of the form modelled: `-from` top inputs or
    /// register clock pins (where `exceptionFromStates` is asked) that no clock is defined on,
    /// `-to` top ports or checked pins (where ends are visited); a false path never the clock, a
    /// multicycle path the one clock only; no latch on the design (`latchOutArrival` asks its own
    /// `exceptionTo`, and a latch check its own default cycles); for a multicycle path no gated
    /// clock check (`PathEndGatedClock` has its own accounting).
    fn exception_modelled(&self, pd: &crate::sdc::PathDelay) -> Result<(), String> {
        let cmd = if pd.false_path {
            "set_false_path"
        } else if pd.group.is_some() {
            "group_path"
        } else {
            "set_multicycle_path"
        };
        if (pd.from_clock || pd.to_clock) && (pd.false_path || self.sdc.clocks.len() > 1) {
            return Err(format!("{cmd} -from / -to a clock: not modelled{}", if pd.false_path { "" } else { " with several clocks" }));
        }
        // A group path is neither false nor a path delay, so `latchOutArrival`'s `exceptionTo` never
        // disables D -> Q for it, and a transparent latch's Q takes its states from the D pin and the
        // enable pin and clock (`exceptionFromStates`) as `latch_out_arrival` does: a group `-from`
        // a latch enable starts there.
        // A false path at a latch's D disables D->Q (`latch_out_arrival`); a multicycle path there
        // would set the latch check's cycle, which `latch_required` does not take.
        if pd.multicycle.is_some() && self.latch_data.iter().any(|&l| l) {
            return Err(format!("{cmd} on a design with latches: not modelled"));
        }
        if pd.multicycle.is_some() && !self.gated.is_empty() {
            return Err("set_multicycle_path on a design with gated clock checks: not modelled".into());
        }
        let find = |pin: &str| self.vertex_named(pin);
        for pin in &pd.from_pins {
            let Some(v) = find(pin) else { return Err(format!("{cmd} -from {pin}: no such pin")) };
            let top_input = self.graph.is_port(v) && self.graph.vertices[v].is_driver;
            if !(top_input || self.is_reg_clk[v]) {
                return Err(format!("{cmd} -from the internal pin {pin}: not modelled"));
            }
            if self.sdc.clocks.iter().any(|c| c.source == *pin) {
                return Err(format!("{cmd} -from the clock source {pin}: not modelled"));
            }
        }
        for pin in &pd.to_pins {
            let Some(v) = find(pin) else { return Err(format!("{cmd} -to {pin}: no such pin")) };
            // A group path's `-to` is read only where an end is visited (`groupPathsTo`), never by
            // the search: on an internal pin it names no end, and is no different.
            if pd.group.is_some() {
                continue;
            }
            if !(self.graph.is_port(v) || self.graph.in_edges[v].iter().any(|&e| self.graph.is_timed_check(e))) {
                return Err(format!("{cmd} -to the internal pin {pin}: not modelled"));
            }
        }
        Ok(())
    }

    /// `Search::findAllArrivals(thru_latches)`: a pass over the vertices in level order, then the
    /// latch outputs it postponed, again while any was postponed.
    ///
    /// 🔑 Levelization leaves out latch D->Q ([`Graph::levelize_thru`]), so a latch output is not
    /// timed in the pass (`ArrivalVisitor::visit` postpones it); after the pass each postponed
    /// output is visited with its D->Q fanin, in vertex id order (`VertexSet`). A later pass
    /// visits only what a change reached: the fanout of a vertex whose arrivals changed
    /// (`arrivalsChanged`), and a latch data pin that changed postpones its latch outputs again
    /// (`postponeLatchDataOutputs`). Passes stop when nothing is postponed.
    pub fn find_arrivals(&mut self) -> Result<(), String> {
        let _time = crate::par::StageTimer::start("find_arrivals", self.graph.thread_count);
        let queued = vec![true; self.graph.vertices.len()];
        self.find_arrivals_from(queued)
    }

    /// `Search::findClkArrivals` (`ensureClkArrivals`): the arrivals of the clock network alone.
    /// Reference rule (OpenSTA `Search::findClkArrivals`): `arrival_visitor_->init(false, true,
    /// eval_pred_)` — clocks only — then `enqueueClkRoots` (the vertices of every clock's leaf
    /// pins, `findClkVertexPins`) and the level-order search to the max level; in
    /// `ArrivalVisitor::visit` a changed vertex queues its fanout, except that with `clks_only_` a
    /// REGISTER CLOCK pin's fanout is marked invalid instead (not searched). So nothing past a
    /// register is timed, and a vertex no clock reaches keeps no path. The visit itself (fanin
    /// paths, seeds) is the full search's.
    pub fn find_clk_arrivals(&mut self) -> Result<(), String> {
        let _time = crate::par::StageTimer::start("find_clk_arrivals", self.graph.thread_count);
        let queued = self.clock_leaf.clone();
        self.clks_only = true;
        let r = self.find_arrivals_from(queued);
        self.clks_only = false;
        r
    }

    /// The level-order arrival search from the vertices `queued` holds (`findArrivals2`).
    fn find_arrivals_from(&mut self, mut queued: Vec<bool>) -> Result<(), String> {
        let order = self.graph.topo_order()?;
        let threads = self.graph.thread_count;
        let waves = (threads > 1).then(|| self.arrival_waves(&order));
        let mut pending: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
        loop {
            match &waves {
                None => self.arrival_pass(&order, &mut queued, &mut pending),
                Some(waves) => self.arrival_pass_parallel(waves, threads, &mut queued, &mut pending),
            }
            if pending.is_empty() {
                return Ok(());
            }
            let mut postponed: Vec<usize> = std::mem::take(&mut pending).into_iter().collect();
            postponed.sort_by_key(|&v| self.vertex_id[v]);
            for v in postponed {
                let new = self.arrival_paths(v);
                self.arrival_pass_store(v, new, &mut queued, &mut pending);
            }
        }
    }

    /// One pass in level order (`BfsIterator::visit`): each queued vertex visited, a latch output
    /// postponed.
    fn arrival_pass(&mut self, order: &[usize], queued: &mut [bool], pending: &mut std::collections::BTreeSet<usize>) {
        for &v in order {
            if !std::mem::take(&mut queued[v]) {
                continue;
            }
            if self.is_latch_output(v) {
                pending.insert(v);
                continue;
            }
            let new = self.arrival_paths(v);
            self.arrival_pass_store(v, new, queued, pending);
        }
    }

    /// [`Search::arrival_pass`] on `threads` threads (`BfsIterator::visitParallel`): per wave, the
    /// queued vertices' paths computed on the threads, then stored in order ([`crate::par`]).
    fn arrival_pass_parallel(&mut self, waves: &[Vec<usize>], threads: usize, queued: &mut [bool], pending: &mut std::collections::BTreeSet<usize>) {
        let mut todo = Vec::new();
        for wave in waves {
            todo.clear();
            for &v in wave {
                if !std::mem::take(&mut queued[v]) {
                    continue;
                }
                if self.is_latch_output(v) {
                    pending.insert(v);
                    continue;
                }
                todo.push(v);
            }
            let news = {
                let s = &*self;
                crate::par::map(&todo, threads, |v| s.arrival_paths(v))
            };
            for (&v, new) in todo.iter().zip(news) {
                self.arrival_pass_store(v, new, queued, pending);
            }
        }
    }

    /// The hazard waves of an arrival pass: a visit reads its fanin's paths (every in-edge but a
    /// check), takes its own queued bit and writes its own paths, and sets its fanout's queued bits.
    /// Cells: paths `v`, queued `n + v`.
    fn arrival_waves(&self, order: &[usize]) -> Vec<Vec<usize>> {
        use crate::par::Access;
        let n = self.graph.vertices.len();
        crate::par::waves(order, 2 * n, |v, out| {
            for &e in &self.graph.in_edges[v] {
                if !self.is_check(e) {
                    out.push(Access::Read(self.graph.edges[e].from));
                }
            }
            out.push(Access::Write(v));
            out.push(Access::Write(n + v));
            for &e in &self.graph.out_edges[v] {
                if self.arrival_queues(e) {
                    out.push(Access::Set(n + self.graph.edges[e].to));
                }
            }
        })
    }

    /// Whether a changed arrival at an edge's from-vertex queues its to-vertex: not across a
    /// check, a latch D->Q edge or a disabled loop.
    fn arrival_queues(&self, e: usize) -> bool {
        !self.is_check(e) && self.role(e) != Some(Role::LatchDtoQ) && !self.graph.is_disabled_loop(e)
    }

    /// `ArrivalVisitor::visit(vertex, with_latch_edges)` in a pass, given the new paths: stored;
    /// when they changed, the fanout queued for the pass (not across a check or a latch D->Q
    /// edge), and a latch data pin's latch outputs postponed.
    fn arrival_pass_store(&mut self, v: usize, new: Vec<Path>, queued: &mut [bool], pending: &mut std::collections::BTreeSet<usize>) {
        let changed = arrivals_changed(&self.paths[v], &new);
        self.paths[v] = new;
        if !changed {
            return;
        }
        if self.latch_data[v] {
            pending.extend(self.latch_outputs_of(v));
        }
        // `clks_only_ && vertex->isRegClk()`: `arrivalInvalid(fanout)`, not queued
        if self.clks_only && self.is_reg_clk[v] {
            return;
        }
        for &e in &self.graph.out_edges[v] {
            if self.arrival_queues(e) {
                queued[self.graph.edges[e].to] = true;
            }
        }
    }

    /// The paths a visit of `v` builds from its fanin's paths as they stand (`ArrivalVisitor`:
    /// fanin paths, CRPR pruning, seeds), in tag order — not stored.
    pub fn arrival_paths(&self, v: usize) -> Vec<Path> {
        let mut bldr = Bldr::default();
        let mut no_crpr = NoCrprBldr::default();
        let has_fanin_one = self.graph.in_edges[v].len() == 1;
        self.visit_fanin_paths(v, &mut bldr, &mut no_crpr, has_fanin_one);
        // `tag_bldr_->hasPropagatedClk()`.
        if !has_fanin_one && bldr.paths.iter().any(|p| p.tag.clk_edge.is_some_and(|e| self.propagated(e))) {
            self.prune_crpr_arrivals(&mut bldr, &no_crpr);
        }
        // `seedArrivals`: a register clock pin with no clock path (`!hasClkTag()`, read before any
        // seed) — `makeUnclkedPaths(vertex, is_segment_start = true)`: per min/max and transition an
        // unclocked segment start at 0, with the path delays from the pin.
        let has_clk_tag = bldr.paths.iter().any(|p| p.tag.is_clock);
        self.seed_arrivals(v, &mut bldr);
        if self.is_reg_clk[v] && !has_clk_tag {
            for mm in [MIN, MAX] {
                // `fromUnclkedInputTag`: none when `exceptionFromStates` stops the path.
                let Some(states) = self.sdc.from_states(&self.thru_pin(v, false, &self.graph.vname(v)), false, mm) else { continue };
                for rf in [0, 1] {
                    set_arrival(&mut bldr, Tag::new(TagData { rf, mm, clk_edge: None, is_clock: false, crpr: None, states, latency: 0, segment_start: true }), 0.0);
                }
            }
        }
        if self.internal_from[v] {
            // `makeUnclkedPaths(vertex, false, require_exception = true)`: per min/max and
            // transition, an unclocked path at 0 carrying the delays from the pin — none without.
            for mm in [MIN, MAX] {
                let states = self.sdc.exception_from_states(&self.thru_pin(v, false, &self.graph.vname(v)), false, mm);
                if states == States::NONE {
                    continue;
                }
                for rf in [0, 1] {
                    set_arrival(&mut bldr, Tag::new(TagData { rf, mm, clk_edge: None, is_clock: false, crpr: None, states, latency: 0, segment_start: false }), 0.0);
                }
            }
        }
        let vid = &self.vertex_id;
        bldr.paths.sort_by_key(|p| p.tag.key(vid));
        // Stored as is: no spare capacity from the builder's pushes (about 40% of a large design's
        // path store was unused capacity).
        let mut paths = bldr.paths;
        paths.shrink_to_fit();
        paths
    }

    /// In-edges newest first (edges are prepended), each fanin path in tag order, each arc from its
    /// transition.
    fn visit_fanin_paths(&self, v: usize, bldr: &mut Bldr, no_crpr: &mut NoCrprBldr, has_fanin_one: bool) {
        for &e in self.graph.in_edges[v].iter().rev() {
            if self.is_check(e) {
                continue;
            }
            let from_v = self.graph.edges[e].from;
            for from in &self.paths[from_v] {
                for arc in self.arcs_from(e, from.tag.rf) {
                    let Some((to_tag, _delay, to_arrival)) = self.visit_from_path(from_v, from, e, &arc) else { continue };
                    let mm = to_tag.mm;
                    let better = |new: f32, old: f32| if mm == MAX { crate::fuzzy::greater(new, old) } else { crate::fuzzy::less(new, old) };
                    let prev = Some(Prev { vertex: from_v, tag: from.tag, edge: e, arc: arc.index });
                    let m = bldr.find(&to_tag);
                    if m.is_none_or(|i| better(to_arrival, bldr.paths[i].arrival)) {
                        let path = Path { tag: to_tag, arrival: to_arrival, required: required_init(mm), prev };
                        match m {
                            Some(i) => bldr.paths[i] = path,
                            None => bldr.paths.push(path),
                        }
                        if !has_fanin_one && to_tag.crpr.is_some() && !to_tag.is_clock {
                            let n = no_crpr.find(&to_tag);
                            if n.is_none_or(|i| better(to_arrival, no_crpr.paths[i].1)) {
                                match n {
                                    Some(i) => no_crpr.paths[i] = (to_tag, to_arrival),
                                    None => no_crpr.paths.push((to_tag, to_arrival)),
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    /// `|late − early|` arrival of the tag's CRPR clock path
    /// (the other min/max arrival: the first path of the target min/max — min, for a max path — and the
    /// same transition that matches ignoring min/max; none → the path's own arrival).
    fn max_crpr(&self, tag: &Tag) -> f32 {
        let Some(c) = tag.crpr else { return 0.0 };
        let Some(p) = self.crpr_clk_path(&c) else { return 0.0 };
        self.crpr_arrival_diff(c.vertex, p)
    }

    /// Drop a data tag whose arrival is beaten, by more than
    /// the most CRPR could restore, by the no-CRPR winner of the same tag.
    fn prune_crpr_arrivals(&self, bldr: &mut Bldr, no_crpr: &NoCrprBldr) {
        bldr.paths.retain(|p| {
            let tag = p.tag;
            if tag.is_clock || tag.crpr.is_none() {
                return true;
            }
            let Some(i) = no_crpr.find(&tag) else { return true };
            let (win_tag, max_arrival) = no_crpr.paths[i];
            if win_tag.matches(&tag) {
                return true;
            }
            let max_crpr = self.max_crpr(&win_tag);
            let beaten = if tag.mm == MAX { crate::fuzzy::greater(max_arrival - max_crpr, p.arrival) } else { crate::fuzzy::less(max_arrival + max_crpr, p.arrival) };
            !(beaten && win_tag.crpr.map(|c| c.mm) == tag.crpr.map(|c| c.mm))
        });
    }

    /// The clock's source port, input ports with a delay, and — `seedInputArrival` with no
    /// `set_input_delay` and the default arrival clock off (`use_default_arrival_clock_` is false
    /// and nothing sets it) — every other input port, UNCLOCKED at 0.
    fn seed_arrivals(&self, v: usize, bldr: &mut Bldr) {
        let name = &self.graph.vname(v);
        // `isLeafPinClock`: a clock seeds on its source pin wherever it is — a port or an
        // instance pin; the input arrivals below seed on top ports only.
        let sources: Vec<usize> = self.sdc.clocks.iter().enumerate().filter(|(_, c)| !c.source.is_empty() && *name == c.source).map(|(k, _)| k).collect();
        if !sources.is_empty() {
            // `seedClkArrivals`: each clock on the pin; per min/max and transition, the edge of
            // that transition at `insertion + edge time`.
            for &c in &sources {
                for mm in [MIN, MAX] {
                    // `seedClkArrival` → `exceptionFromClkStates`: the path delays from the clock's
                    // pin or from the clock ride on its clock tags too.
                    let states = self.sdc.clock_from_states(&self.thru_pin(v, false, &self.graph.vname(v)), mm);
                    for rf in [0, 1] {
                        let edge = 2 * c + rf;
                        // `seedClkArrival`: a latency on the clock's own pin, else the clock's
                        // (`clockLatency(clk, pin)`, then `clockLatency(clk)`)
                        let clock = &self.sdc.clocks[c];
                        let latency = clock.pin_latency(name, rf, mm).or(clock.latency[rf][mm]).map_or(0, f32::to_bits);
                        let tag = Tag::new(TagData { rf, mm, clk_edge: Some(edge), is_clock: true, crpr: None, states, latency, segment_start: false });
                        // `seedClkArrival`: insertion (early/late the path's min/max) + edge time
                        set_arrival(bldr, tag, clock.insertion_of(rf, mm, mm) + self.edge_time(edge));
                    }
                }
            }
        }
        if !self.graph.is_port(v) {
            return;
        }
        let delays: Vec<usize> = self.input_delay.get(name).map(|l| l.iter().copied().filter(|&d| self.sdc.input_delays[d].clock < self.sdc.clocks.len()).collect()).unwrap_or_default();
        if !delays.is_empty() {
            // `seedInputArrival1`: an arrival per input delay, one per clock — but none for a
            // delay relative to a clock defined on the pin itself (its arrival there is the
            // clock's own). Each at its clock's rise edge + the delay.
            for d in delays {
                let clock = self.sdc.input_delays[d].clock;
                if sources.contains(&clock) {
                    continue;
                }
                let edge = 2 * clock;
                for mm in [MIN, MAX] {
                    // `inputDelayClkArrival`: the edge, + the insertion (none set), + an ideal
                    // clock's own latency (`clockLatency(clk, rf, min_max)`, 0 unset)
                    let ck = &self.sdc.clocks[clock];
                    let latency = if ck.propagated { 0.0 } else { ck.latency[edge % 2][mm].unwrap_or(0.0) };
                    let clk_arrival = (self.edge_time(edge) + ck.insertion_of(edge % 2, mm, mm)) + latency;
                    // `inputDelayTag` → `exceptionFromStates(pin, clk)`: from the port, or its clock
                    // — no tag when a false path from either is complete at the start.
                    let Some(states) = self.sdc.from_states(&self.thru_pin(v, false, &self.graph.vname(v)), true, mm) else { continue };
                    for rf in [0, 1] {
                        let tag = Tag::new(TagData { rf, mm, clk_edge: Some(edge), is_clock: false, crpr: None, states, latency: 0, segment_start: false });
                        set_arrival(bldr, tag, clk_arrival + self.sdc.input_delays[d].delay[rf][mm]);
                    }
                }
            }
        } else if sources.is_empty() && self.graph.vertices[v].is_driver {
            // `seedInputDelayArrival(input_delay = null)` → `inputDelayTag` with no clock edge:
            // the states of the path delays from the port alone.
            for mm in [MIN, MAX] {
                let Some(states) = self.sdc.from_states(&self.thru_pin(v, false, &self.graph.vname(v)), false, mm) else { continue };
                for rf in [0, 1] {
                    let tag = Tag::new(TagData { rf, mm, clk_edge: None, is_clock: false, crpr: None, states, latency: 0, segment_start: false });
                    set_arrival(bldr, tag, 0.0);
                }
            }
        }
    }

    /// Every vertex in reverse level order.
    ///
    /// 🔑 As a WORKLIST, the reference's (`Search::findRequireds`): `seedRequireds` gives every
    /// endpoint the requireds of its own path ends alone (`seedRequired`); then the backward
    /// iterator visits, level by level, only the vertices ENQUEUED — the fanin of a vertex whose
    /// requireds changed (`RequiredCmp::requiredsSave`, `delayEqual`: fuzzily) — each from its
    /// fanout and its path ends (`RequiredVisitor::visit`). A vertex never enqueued keeps the
    /// required a path is made with, [`required_init`] (`Path::required_`, ±INF since OpenSTA
    /// f861c627): an input port with no fanout reports an infinite slack.
    pub fn find_requireds(&mut self) -> Result<(), String> {
        let _time = crate::par::StageTimer::start("find_requireds", self.graph.thread_count);
        let order = self.graph.topo_order()?;
        let mut enqueued = vec![false; self.graph.vertices.len()];
        // `seedRequireds`: every endpoint (`endpoints()`, vertex order) seeded from its own path
        // ends (`seedRequired`). ⚠️ Serial in the reference; here two maps over the threads, then
        // the saves in endpoint order: a seed reads arrivals and the SDC, never a required, and
        // writes only its own endpoint's; the fanin it enqueues is a union — so any split stores
        // the bits the serial loop does. Timed in parts: the endpoint scan, the path-end visits,
        // the saves (the maps unrecorded as maps, so a part is counted once).
        let threads = self.graph.thread_count;
        let t = std::time::Instant::now();
        let all: Vec<usize> = (0..self.graph.vertices.len()).collect();
        let is_end = {
            let s = &*self;
            crate::par::map_inner(&all, threads, |v| s.is_endpoint(v))
        };
        drop(all);
        let ends: Vec<usize> = (0..self.graph.vertices.len()).filter(|&v| is_end[v]).collect();
        crate::par::add_time("seed_scan", t.elapsed().as_secs_f64());
        let t = std::time::Instant::now();
        let seeds = {
            let s = &*self;
            crate::par::map_inner(&ends, threads, |v| {
                let mut req: Vec<f32> = s.paths[v].iter().map(|p| if p.tag.mm == MAX { INF } else { -INF }).collect();
                s.visit_path_ends(v, &mut req);
                req
            })
        };
        crate::par::add_time("seed_ends", t.elapsed().as_secs_f64());
        let t = std::time::Instant::now();
        for (&v, req) in ends.iter().zip(seeds) {
            self.required_save(v, req, &mut enqueued);
        }
        crate::par::add_time("seed_save", t.elapsed().as_secs_f64());
        crate::par::add_time("seed_count", ends.len() as f64);
        let backward: Vec<usize> = order.iter().rev().copied().collect();
        if threads <= 1 {
            for &v in &backward {
                if enqueued[v] {
                    let req = self.required_values_at(v, is_end[v]);
                    self.required_save(v, req, &mut enqueued);
                }
            }
            return Ok(());
        }
        // `visitParallel` on the backward iterator: per wave, the enqueued vertices' requireds
        // computed on the threads, then saved in order ([`crate::par`]).
        let mut todo = Vec::new();
        for wave in self.required_waves(&backward) {
            todo.clear();
            todo.extend(wave.iter().copied().filter(|&v| enqueued[v]));
            let reqs = {
                let s = &*self;
                let is_end = &is_end;
                crate::par::map(&todo, threads, |v| s.required_values_at(v, is_end[v]))
            };
            for (&v, req) in todo.iter().zip(reqs) {
                self.required_save(v, req, &mut enqueued);
            }
        }
        Ok(())
    }

    /// The hazard waves of the required pass (reverse level order): a visit reads its fanout's
    /// requireds (every out-edge but a check or a latch D->Q) and its own enqueued bit, writes its
    /// own requireds and sets its fanin's enqueued bits. Cells: requireds `v`, enqueued `n + v`.
    fn required_waves(&self, backward: &[usize]) -> Vec<Vec<usize>> {
        use crate::par::Access;
        let n = self.graph.vertices.len();
        crate::par::waves(backward, 2 * n, |v, out| {
            for &e in &self.graph.out_edges[v] {
                if !self.is_check(e) && self.role(e) != Some(Role::LatchDtoQ) {
                    out.push(Access::Read(self.graph.edges[e].to));
                }
            }
            out.push(Access::Read(n + v));
            out.push(Access::Write(v));
            for &e in &self.graph.in_edges[v] {
                if self.required_enqueues(e) {
                    out.push(Access::Set(n + self.graph.edges[e].from));
                }
            }
        })
    }

    /// `SearchAdj` backward: every in-edge but a timing check, a latch D->Q, a preset/clear arc
    /// and a disabled bidirect instance path or loop.
    fn required_enqueues(&self, e: usize) -> bool {
        !self.is_check(e) && !matches!(self.role(e), Some(Role::LatchDtoQ) | Some(Role::RegSetClr)) && !self.graph.bidirect_inst_paths.contains(&e) && !self.graph.is_disabled_loop(e)
    }

    /// `RequiredCmp::requiredsSave` and, when a required changed (not fuzzily equal), the fanin
    /// enqueued over `SearchAdj` (`BfsBkwdIterator::enqueueAdjacentVertices`): every in-edge but a
    /// timing check, a latch D->Q, a preset/clear arc and a disabled bidirect instance path.
    ///
    /// A register clock pin's ideal clock path ([`Search::is_ideal_reg_clk_path`]) never counts as
    /// a change: nothing upstream of it reads its required.
    fn required_save(&mut self, v: usize, req: Vec<f32>, enqueued: &mut [bool]) {
        let mut changed = false;
        for (i, r) in req.into_iter().enumerate() {
            let p = &self.paths[v][i];
            if !crate::fuzzy::equal(p.required, r) && !self.is_ideal_reg_clk_path(v, &p.tag) {
                changed = true;
            }
            self.paths[v][i].required = r;
        }
        if changed {
            for &e in &self.graph.in_edges[v] {
                if self.required_enqueues(e) {
                    enqueued[self.graph.edges[e].from] = true;
                }
            }
        }
    }

    /// The requireds a visit of `v` computes for its paths (`RequiredVisitor::visit`: from the
    /// fanout's requireds as they stand, then — at an endpoint only — its path ends) — not stored.
    pub fn required_values(&self, v: usize) -> Vec<f32> {
        self.required_values_at(v, self.is_endpoint(v))
    }

    /// [`Search::required_values`] with `is_endpoint(v)` already known (`end`).
    /// 🔑 `RequiredVisitor::visit` visits path ends only `if (isEndpoint(vertex))`. Under the
    /// constraints modelled a non-endpoint has none to visit (a path delay needs a `-to`, whose
    /// internal pins are endpoints), so the test is a call-sequence match that saves the visit.
    fn required_values_at(&self, v: usize, end: bool) -> Vec<f32> {
        let mut req: Vec<f32> = self.paths[v].iter().map(|p| if p.tag.mm == MAX { INF } else { -INF }).collect();
        self.visit_fanout_paths(v, &mut req);
        if end {
            self.visit_path_ends(v, &mut req);
        }
        req
    }

    /// Whether `v` drives a register's clock-to-output arc (`isRegClk`).
    pub fn is_reg_clk(&self, v: usize) -> bool {
        self.is_reg_clk[v]
    }

    /// `isIdealRegClkPath(vertex, tag)` (OpenSTA fork `9c58ac39`, in the f11b4276 pin): a clock
    /// path with a clock edge at a register clock pin, its clock not propagated. Its required comes
    /// from the clock-to-output arc as before, but is not carried back into the clock network:
    /// `RequiredVisitor::visitFromToPath` skips a fanout path that is one, and
    /// `RequiredCmp::requiredsSave` does not count its change toward enqueuing the fanin. Clock
    /// network pins above the register clock pins keep the initial (infinite) required while the
    /// clock is ideal.
    pub(crate) fn is_ideal_reg_clk_path(&self, v: usize, tag: &Tag) -> bool {
        self.is_reg_clk[v] && tag.is_clock && tag.clk_edge.is_some_and(|e| !self.propagated(e))
    }

    /// `RequiredCmp::requiredSet` with the path's opposite min/max: a MAX path's required is the
    /// fuzzily smaller, a MIN path's the fuzzily greater.
    fn required_set(req: &mut [f32], i: usize, value: f32, mm: usize) {
        let better = if mm == MAX { crate::fuzzy::less(value, req[i]) } else { crate::fuzzy::greater(value, req[i]) };
        if better {
            req[i] = value;
        }
    }

    /// Requireds back from the fanout (max and min paths).
    fn visit_fanout_paths(&self, v: usize, req: &mut [f32]) {
        for &e in self.graph.out_edges[v].iter().rev() {
            if self.is_check(e) || self.role(e) == Some(Role::LatchDtoQ) {
                continue;
            }
            let to_v = self.graph.edges[e].to;
            for (i, from) in self.paths[v].iter().enumerate() {
                for arc in self.arcs_from(e, from.tag.rf) {
                    let Some((to_tag, delay, _)) = self.visit_from_path(v, from, e, &arc) else { continue };
                    // `visitFromToPath`: nothing back from a register clock pin's ideal clock path.
                    if self.is_ideal_reg_clk_path(to_v, &to_tag) {
                        continue;
                    }
                    let to_paths = &self.paths[to_v];
                    let to_required = match to_paths.iter().find(|p| p.tag.matches(&to_tag)) {
                        Some(p) => Some(p.required),
                        // The first same-transition path matching
                        // all but the CRPR pin.
                        None => to_paths.iter().find(|p| p.tag.mm == to_tag.mm && p.tag.rf == to_tag.rf && p.tag.matches_no_crpr(&to_tag)).map(|p| p.required),
                    };
                    if let Some(r) = to_required {
                        Self::required_set(req, i, r - delay, from.tag.mm);
                    }
                }
            }
        }
    }

    /// Whether the vertex's clocked path ends have a target clock: an output delay at the port or a
    /// timing check at the pin (`visitOutputDelayEnd` / `visitCheckEnd`), not a path delay alone.
    pub(crate) fn has_target_clock(&self, v: usize) -> bool {
        let name = &self.graph.vname(v);
        (self.graph.is_port(v) && self.output_delay.get(name).is_some_and(|d| !d.is_empty())) || self.graph.in_edges[v].iter().any(|&e| self.check_edge_enabled(e))
    }

    /// `PathEndCheck::requiredTime` of a max path at check edge `e`, arc `k`, against target clock
    /// path `tgt` at `tgt_v`: the target clock arrival (network latency — none for an ideal
    /// clock's target, `targetClkDelay` — + the setup cycle's target time + uncertainty +
    /// multicycle adjustment) less the check margin, plus the CRPR credit.
    #[allow(clippy::too_many_arguments)]
    fn setup_check_required(&self, path: &Path, pin: &str, src_edge: usize, e: usize, k: usize, tgt_v: usize, tgt: &Path) -> f32 {
        let tgt_edge = tgt.tag.clk_edge.expect("a clock path has an edge");
        let latency = self.tgt_clk_delay(tgt);
        let unc = self.sdc.check_clk_uncertainty(Some(src_edge), tgt_edge, MAX);
        let mcp = self.mcp_adjustment(path, pin, src_edge, tgt_edge, MAX);
        let tgt_clk_arrival = (((0.0 + latency) + self.accting(src_edge, tgt_edge).required[ACCT_SETUP]) + unc) + mcp;
        let margin = self.check_margin(e, k, MAX);
        let crpr = self.check_crpr(path, tgt_v, tgt);
        (tgt_clk_arrival - (margin + self.macro_clk_tree_delay(tgt_v, tgt))) + crpr
    }

    /// `PathEndCheck::requiredTime` of a min path (a hold or removal check): the target clock
    /// arrival under the hold cycle plus the margin, less the CRPR credit.
    #[allow(clippy::too_many_arguments)]
    fn hold_check_required(&self, path: &Path, pin: &str, src_edge: usize, e: usize, k: usize, tgt_v: usize, tgt: &Path) -> f32 {
        let tgt_edge = tgt.tag.clk_edge.expect("a clock path has an edge");
        let latency = self.tgt_clk_delay(tgt);
        let unc = self.sdc.check_clk_uncertainty(Some(src_edge), tgt_edge, MIN);
        let mcp = self.mcp_adjustment(path, pin, src_edge, tgt_edge, MIN);
        let tgt_clk_arrival = (((0.0 + latency) + self.accting(src_edge, tgt_edge).required[ACCT_HOLD]) + unc) + mcp;
        let margin = self.check_margin(e, k, MIN);
        let crpr = self.check_crpr(path, tgt_v, tgt);
        (tgt_clk_arrival + (margin - self.macro_clk_tree_delay(tgt_v, tgt))) + (0.0 - crpr)
    }

    /// The `PathEndCheck` ends of vertex `v`, in the order `VisitPathEnds::visitClkedPathEnds`
    /// visits them: per data path (in `paths[v]` order), per check in-edge (newest first, as the
    /// graph iterates them), per arc to the path's transition, per target clock path of the
    /// opposite min/max and the arc's clock transition. The same ends [`Self::visit_path_ends`]
    /// takes requireds from: not at a port with an output delay, not for an unclocked path, a path
    /// under a false path `-to` the pin, or a clock pair in different clock groups; a path delay
    /// completing at the pin makes a `PathEndPathDelay` instead, and a latch's data pin a
    /// `PathEndLatchCheck` (not listed). The path delay end keeps the check's arc and target clock
    /// path and is listed in its place, with `path_delay` set.
    pub fn check_ends(&self, v: usize) -> Vec<CheckEnd> {
        let mut out = Vec::new();
        let name = &self.graph.vname(v);
        if self.graph.is_port(v) && self.output_delay.get(name).is_some_and(|d| !d.is_empty()) {
            return out;
        }
        for (i, path) in self.paths[v].iter().enumerate() {
            if self.sdc.false_path_to_with(&self.first_to, path.tag.states, name, path.tag.mm) {
                continue;
            }
            let Some(src_edge) = path.tag.clk_edge else { continue };
            let mm = path.tag.mm;
            let path_delay = self.sdc.path_delay_to_with(&self.first_to, path.tag.states, name, true, mm);
            if path_delay.is_none() && mm == MAX && self.latch_data[v] {
                continue;
            }
            for &e in self.graph.in_edges[v].iter().rev() {
                let roles: &[Role] = if mm == MAX { &[Role::Setup, Role::Recovery] } else { &[Role::Hold, Role::Removal] };
                if !self.role(e).is_some_and(|r| roles.contains(&r)) || !self.check_edge_enabled(e) {
                    continue;
                }
                let EdgeKind::Gate { set } = self.graph.edges[e].kind else { continue };
                let tgt_v = self.graph.edges[e].from;
                for (k, arc) in self.graph.arc_set(e, set).arcs.iter().enumerate() {
                    if arc.to_rf != path.tag.rf {
                        continue;
                    }
                    for (j, tgt) in self.paths[tgt_v].iter().enumerate() {
                        if tgt.tag.mm != 1 - mm || tgt.tag.rf != arc.from_rf || !tgt.tag.is_clock {
                            continue;
                        }
                        let tgt_edge = tgt.tag.clk_edge.expect("a clock path has an edge");
                        if !self.sdc.same_clock_group(src_edge / 2, tgt_edge / 2) {
                            continue;
                        }
                        let required = match path_delay {
                            Some(id) => {
                                let unc = self.sdc.check_clk_uncertainty(Some(src_edge), tgt_edge, mm);
                                self.path_delay_required(path, id, self.check_margin(e, k, mm), self.tgt_clk_delay(tgt), unc, self.check_crpr(path, tgt_v, tgt))
                            }
                            None if mm == MAX => self.setup_check_required(path, name, src_edge, e, k, tgt_v, tgt),
                            None => self.hold_check_required(path, name, src_edge, e, k, tgt_v, tgt),
                        };
                        let ignore_clk_latency = path_delay.is_some_and(|id| self.sdc.path_delays[id].ignore_clk_latency && !path.tag.is_clock);
                        out.push(CheckEnd { path: i, edge: e, arc: k, tgt_vertex: tgt_v, tgt_path: j, required, path_delay, ignore_clk_latency });
                    }
                }
            }
        }
        out
    }

    /// The endpoint's path ends: an output delay end if the port has one, else a check end —
    /// setup for a max path, hold for a min path.
    fn visit_path_ends(&self, v: usize, req: &mut [f32]) {
        let name = &self.graph.vname(v);
        let ods: &[usize] = if self.graph.is_port(v) { self.output_delay.get(name).map_or(&[], Vec::as_slice) } else { &[] };
        let checks = self.graph.in_edges[v].iter().any(|&e| self.graph.is_timed_check(e));
        let gated = self.gated.get(&v).copied();
        for (i, path) in self.paths[v].iter().enumerate() {
            // `visitPathEnds1`: a false path `-to` the pin makes no end of the path here at all.
            if self.sdc.false_path_to_with(&self.first_to, path.tag.states, name, path.tag.mm) {
                continue;
            }
            // `visitGatedClkEnd`, besides any other end.
            if let (Some((clk_v, one)), Some(src_edge)) = (gated, path.tag.clk_edge) {
                if !path.tag.is_clock {
                    self.gated_clk_ends(i, path, src_edge, clk_v, one, req);
                }
            }
            // `visitClkedPathEnds`: no output delay and no check — a path delay `-to` the pin
            // (`pathDelayTo`, no target clock), whatever the path's clock.
            if ods.is_empty() && !checks {
                if let Some(id) = self.sdc.path_delay_to_with(&self.first_to, path.tag.states, name, false, path.tag.mm) {
                    Self::required_set(req, i, self.path_delay_required(path, id, 0.0, 0.0, 0.0, 0.0), path.tag.mm);
                }
                continue;
            }
            let Some(src_edge) = path.tag.clk_edge else {
                // An unclocked path at a check (`visitCheckEndUnclked`): a path delay `-to` the
                // pin with the check's arc as margin and no target clock path.
                if ods.is_empty() {
                    self.unclocked_check_ends(v, i, path, req);
                }
                continue;
            };
            if path.tag.mm == MIN {
                self.hold_path_ends(v, ods, i, path, src_edge, req);
                continue;
            }
            if !ods.is_empty() {
                // `visitOutputDelayEnd`: an end per output delay (one per clock). Target clock
                // time (the delay's rise edge) − the delay; none when the delay sets no max
                // value for this transition.
                for &d in ods {
                    if self.sdc.output_delays[d].exists[path.tag.rf][MAX] {
                        let tgt_edge = 2 * self.sdc.output_delays[d].clock;
                        // `visitOutputDelayEnd1`: `sameClockGroup(src, tgt)`
                        if !self.sdc.same_clock_group(src_edge / 2, tgt_edge / 2) {
                            continue;
                        }
                        let tgt_time = self.accting(src_edge, tgt_edge).required[ACCT_SETUP];
                        let unc = self.sdc.check_clk_uncertainty(Some(src_edge), tgt_edge, MAX);
                        let mcp = self.mcp_adjustment(path, name, src_edge, tgt_edge, MAX);
                        let margin = self.sdc.output_delays[d].delay[path.tag.rf][MAX];
                        let latency = self.output_tgt_latency(tgt_edge, MAX);
                        Self::required_set(req, i, (((tgt_time + (0.0 + latency)) + unc) + mcp) - margin, MAX);
                    }
                }
                continue;
            }
            // Setup and recovery checks alike: the reference visits every check arc
            // (`visitCheckEnd`), and recovery takes setup's cycle accounting (`setSetupAccting`).
            // An asynchronous reset's release is checked here, as a data pin is.
            for &e in self.graph.in_edges[v].iter().rev() {
                if !matches!(self.role(e), Some(Role::Setup | Role::Recovery)) || !self.check_edge_enabled(e) {
                    continue;
                }
                let EdgeKind::Gate { set } = self.graph.edges[e].kind else { continue };
                let tgt_v = self.graph.edges[e].from;
                for (k, arc) in self.graph.arc_set(e, set).arcs.iter().enumerate() {
                    if arc.to_rf != path.tag.rf {
                        continue;
                    }
                    for tgt in &self.paths[tgt_v] {
                        // The target clock of a max path under OCV: the MIN clock path.
                        if tgt.tag.mm != MIN || tgt.tag.rf != arc.from_rf || !tgt.tag.is_clock {
                            continue;
                        }
                        // `visitCheckEnd`: a path delay completing here overrides the check —
                        // `PathEndPathDelay` with the check's arc as its margin.
                        let tgt_edge = tgt.tag.clk_edge.expect("a clock path has an edge");
                        // `visitCheckEnd`: `sameClockGroup(src_clk, tgt_clk)` for a check, a
                        // latch check and a path delay alike (the path is clocked here)
                        if !self.sdc.same_clock_group(src_edge / 2, tgt_edge / 2) {
                            continue;
                        }
                        // `PathEndLatchCheck`: at a latch's data pin, the check's target is the
                        // DISABLE path; the required is `latchRequired`'s, the check arc the margin.
                        if self.latch_data[v] && self.sdc.path_delay_to_with(&self.first_to, path.tag.states, name, true, MAX).is_none() {
                            let enable = self.latch_other_path(tgt_v, tgt);
                            let (required, _, _) = self.latch_required(path, tgt_v, enable, Some(tgt), self.check_margin(e, k, MAX));
                            Self::required_set(req, i, required, MAX);
                            continue;
                        }
                        if let Some(id) = self.sdc.path_delay_to_with(&self.first_to, path.tag.states, name, true, MAX) {
                            let latency = self.tgt_clk_delay(tgt);
                            let unc = self.sdc.check_clk_uncertainty(Some(src_edge), tgt_edge, MAX);
                            let required = self.path_delay_required(path, id, self.check_margin(e, k, MAX), latency, unc, self.check_crpr(path, tgt_v, tgt));
                            Self::required_set(req, i, required, MAX);
                            continue;
                        }
                        // The check's required time.
                        Self::required_set(req, i, self.setup_check_required(path, name, src_edge, e, k, tgt_v, tgt), MAX);
                    }
                }
            }
        }
    }

    /// `PathEndOutputDelay::tgtClkDelay` for a path of min/max `mm` captured at `tgt_edge`:
    /// `insertion + latency`, the latency an ideal clock's own (`clockLatency(clk, rf,
    /// tgtClkMinMax)`, the opposite min/max under OCV), 0 unset or propagated.
    fn output_tgt_latency(&self, tgt_edge: usize, mm: usize) -> f32 {
        let ck = &self.sdc.clocks[tgt_edge / 2];
        // the insertion of `tgtClkMinMax`, early/late `tgtClkEarlyLate`: both the opposite
        let insertion = ck.insertion_of(tgt_edge % 2, 1 - mm, 1 - mm);
        if ck.propagated {
            insertion + 0.0
        } else {
            insertion + ck.latency[tgt_edge % 2][1 - mm].unwrap_or(0.0)
        }
    }

    /// `PathEndClkConstrainedMcp::targetClkMcpAdjustment` at a check or output delay end of
    /// min/max `mm` at `pin`: the multicycle path `exceptionTo(any)` finds there (a path delay or
    /// false path has already taken the end), not asked exactly — so a `-setup` one rules a hold
    /// end too — adjusted by [`Sdc::multicycle_adjustment`]; 0 with none.
    fn mcp_adjustment(&self, path: &Path, pin: &str, src_edge: usize, tgt_edge: usize, mm: usize) -> f32 {
        let id = self.sdc.multicycle_to_with(&self.first_to, path.tag.states, pin, true, mm, false);
        self.sdc.multicycle_adjustment(id, path.tag.states, pin, Some(src_edge), tgt_edge, mm)
    }

    /// `Latches::latchEnableOtherPath`: at the enable vertex, of the same min/max, the clock path of
    /// the opposite transition and the opposite clock edge.
    fn latch_other_path(&self, en_v: usize, p: &Path) -> Option<&Path> {
        let edge = p.tag.clk_edge?;
        self.paths[en_v].iter().find(|o| o.tag.is_clock && o.tag.mm == p.tag.mm && o.tag.rf == 1 - p.tag.rf && o.tag.clk_edge == Some(edge ^ 1))
    }

    /// `PathEnd::checkTgtClkDelay` with no insertion set: a propagated clock path's network delay
    /// (its arrival less its edge's time), else (ideal) the path's latency.
    /// For an ideal clock, `insertion + latency`: the insertion of the target clock path's
    /// min/max, early/late the check's `tgtClkEarlyLate` — the opposite of the data path's, which
    /// under OCV is the target path's own.
    fn tgt_clk_delay(&self, p: &Path) -> f32 {
        match p.tag.clk_edge {
            Some(e) if self.propagated(e) => (p.arrival - self.edge_time(e)) - 0.0,
            Some(e) => self.edge_clock(e).insertion_of(e % 2, p.tag.mm, p.tag.mm) + f32::from_bits(p.tag.latency),
            None => 0.0,
        }
    }

    /// `Search::clkPathArrival` for an ideal clock: `(insertion + edge time) + latency`, the
    /// insertion of the path's min/max, early/late the same.
    fn ideal_clk_arrival(&self, tag: &Tag) -> f32 {
        let edge = tag.clk_edge.expect("a clocked path");
        (self.edge_clock(edge).insertion_of(edge % 2, tag.mm, tag.mm) + self.edge_time(edge)) + f32::from_bits(tag.latency)
    }

    /// `Latches::latchRequired` with no exception (no multicycle, no path delay, no borrow limit):
    /// `(required, borrow, adjusted data arrival)`. With the enable and disable clock paths: the
    /// enable's arrival = (the latch-setup cycle's required + the open uncertainty) + its network
    /// delay + the open CRPR; data at or before it needs nothing borrowed; else it borrows, up to the enable's
    /// pulse width less (the latency and CRPR differences + the margin) — the required then the
    /// data's arrival, or the enable plus the borrow limit; the data leaves shifted from the data
    /// clock's cycle to the enable's. With the disable path alone: its clock arrival − the margin.
    fn latch_required(&self, data: &Path, en_v: usize, enable: Option<&Path>, disable: Option<&Path>, margin: f32) -> (f32, f32, f32) {
        let data_arrival = data.arrival;
        match (enable, disable, data.tag.clk_edge) {
            (Some(en), Some(dis), Some(data_edge)) => {
                let en_edge = en.tag.clk_edge.expect("a clock path");
                // `latchBorrowInfo`.
                let nom_pulse_width = crate::sdc::pulse_width(self.edge_clock(en_edge), en_edge % 2);
                let open_crpr = self.check_crpr(data, en_v, en);
                let close_crpr = self.check_crpr(data, en_v, dis);
                let crpr_diff = open_crpr - close_crpr;
                let open_latency = self.tgt_clk_delay(en);
                let latency_diff = open_latency - self.tgt_clk_delay(dis);
                let max_borrow = nom_pulse_width - ((latency_diff + crpr_diff) + margin);
                let acct = self.accting(data_edge, en_edge);
                let tgt_clk_time = acct.required[ACCT_LATCH_SETUP];
                // `latchBorrowInfo`'s `open_uncertainty`: `checkClkUncertainty(data edge, enable
                // edge, enable path, latchSetup)` — a setup role, so the max value negated.
                let open_uncertainty = self.sdc.check_clk_uncertainty(Some(data_edge), en_edge, MAX);
                let enable_arrival = ((0.0 + tgt_clk_time + open_uncertainty + 0.0) + open_latency) + open_crpr;
                if crate::fuzzy::less_equal(data_arrival, enable_arrival) {
                    (enable_arrival, 0.0, data_arrival)
                } else {
                    let mut borrow = data_arrival - enable_arrival;
                    let required = if crate::fuzzy::less_equal(borrow, max_borrow) {
                        data_arrival
                    } else {
                        borrow = max_borrow;
                        enable_arrival + max_borrow
                    };
                    let shift = acct.shift(ACCT_LATCH_SETUP, self.edge_clock(data_edge), self.edge_clock(en_edge));
                    (required, borrow, required + shift)
                }
            }
            (None, Some(dis), ..) => {
                let disable_arrival = match dis.tag.clk_edge {
                    Some(e) if !self.propagated(e) => self.ideal_clk_arrival(&dis.tag),
                    _ => dis.arrival,
                };
                ((0.0 + disable_arrival) - margin, 0.0, data_arrival)
            }
            _ => (0.0, 0.0, data_arrival),
        }
    }

    /// `Latches::latchSetupMargin`: the setup check into the data pin from the enable whose arcs go
    /// to the data's transition from the disable's — its delay at the disable path's min/max.
    fn latch_setup_margin(&self, d_v: usize, data_rf: usize, en_v: usize, disable: Option<&Path>) -> f32 {
        let Some(dis) = disable else { return 0.0 };
        for &e in self.graph.in_edges[d_v].iter().rev() {
            if self.role(e) != Some(Role::Setup) || self.graph.edges[e].from != en_v || self.sim.disabled_cond[e] {
                continue;
            }
            let EdgeKind::Gate { set } = self.graph.edges[e].kind else { continue };
            for (k, arc) in self.graph.arc_set(e, set).arcs.iter().enumerate() {
                if arc.to_rf == data_rf && arc.from_rf == dis.tag.rf {
                    return self.check_margin(e, k, dis.tag.mm);
                }
            }
        }
        0.0
    }

    /// `Latches::latchOutArrival` with the latch enabled: the first enable clock path (of the
    /// target clock min/max — MIN for a max path); a path delay to the D pin stops it; with data
    /// arriving while the latch is transparent (borrow > 0) it leaves at the adjusted arrival + the
    /// D -> Q arc's delay, under the ENABLE's clock edge (its CRPR clock path the enable path when
    /// propagated), its states from the D pin and from the enable's pin or clock — then `thruTag`.
    fn latch_out_arrival(&self, from_v: usize, from: &Path, e: usize, arc: &ArcRef) -> Option<(Tag, f32, f32)> {
        let &(en_v, en_rf) = self.latch_en.get(&e)?;
        let d_pin = &self.graph.vname(from_v);
        let en = self.paths[en_v].iter().find(|p| p.tag.mm == MIN && p.tag.rf == en_rf && p.tag.is_clock)?;
        // `exceptionTo(data_path, en_clk_edge)`: a false path or path delay -to D (or the enable
        // clock) disables D->Q.
        if self.sdc.latch_dq_disabled_to_with(&self.first_to, from.tag.states, d_pin, true, MAX).is_some() {
            return None;
        }
        let disable = self.latch_other_path(en_v, en);
        let margin = self.latch_setup_margin(from_v, from.tag.rf, en_v, disable);
        let (_, borrow, adjusted) = self.latch_required(from, en_v, Some(en), disable, margin);
        if !crate::fuzzy::greater(borrow, 0.0) {
            return None;
        }
        let delay = self.derated_delay(e, arc.index, false, MAX, MAX);
        let en_edge = en.tag.clk_edge.expect("a clock path");
        let crpr = (self.crpr_active() && self.propagated(en_edge)).then_some(CrprPath { vertex: en_v, rf: en.tag.rf, mm: en.tag.mm, clk_edge: en_edge });
        let states = States(self.sdc.exception_from_states(&self.thru_pin(from_v, false, &self.graph.vname(from_v)), false, MAX).0 | self.sdc.exception_from_states(&self.thru_pin(en_v, false, &self.graph.vname(en_v)), true, MAX).0);
        let states = self.mutate_states(states, e, false, MAX)?;
        let tag = Tag::new(TagData { rf: arc.to_rf, mm: MAX, clk_edge: en.tag.clk_edge, is_clock: false, crpr, states, latency: en.tag.latency, segment_start: false });
        Some((tag, delay, adjusted + delay))
    }

    /// `visitCheckEndUnclked`: each enabled check of the path's min/max role, each arc to its
    /// transition — a path delay complete here makes a `PathEndPathDelay` with that arc's margin.
    fn unclocked_check_ends(&self, v: usize, i: usize, path: &Path, req: &mut [f32]) {
        let role = if path.tag.mm == MAX { Role::Setup } else { Role::Hold };
        for &e in self.graph.in_edges[v].iter().rev() {
            if self.role(e) != Some(role) || !self.check_edge_enabled(e) {
                continue;
            }
            let EdgeKind::Gate { set } = self.graph.edges[e].kind else { continue };
            for (k, arc) in self.graph.arc_set(e, set).arcs.iter().enumerate() {
                if arc.to_rf != path.tag.rf {
                    continue;
                }
                if let Some(id) = self.sdc.path_delay_to_with(&self.first_to, path.tag.states, &self.graph.vname(v), false, path.tag.mm) {
                    Self::required_set(req, i, self.path_delay_required(path, id, self.check_margin(e, k, path.tag.mm), 0.0, 0.0, 0.0), path.tag.mm);
                }
            }
        }
    }

    /// `PathEndPathDelay::requiredTime` at a check, `latency` the target clock path's network
    /// delay (`targetClkDelay`), `crpr` the check's credit. Under `-ignore_clock_latency`: the
    /// source clock path's arrival + the delay; else the target clock arrival WITHOUT its edge
    /// time (`targetClkArrivalNoCrpr`: delay + uncertainty) + the check's CRPR (negated for
    /// hold, `checkCrpr`) + the delay − the source offset (−the source edge's time, which the
    /// arrival includes and the delay does not). Then less a max path's margin, plus a min's.
    /// `unc` is the target's `checkClkUncertainty` (0 with no target clock).
    fn path_delay_required(&self, path: &Path, id: usize, margin: f32, latency: f32, unc: f32, crpr: f32) -> f32 {
        let pd = &self.sdc.path_delays[id];
        let with_delay = if pd.ignore_clk_latency {
            self.path_clk_path_arrival(path) + pd.delay
        } else {
            let check_crpr = if path.tag.mm == MAX { crpr } else { 0.0 - crpr };
            let tgt_clk_arrival = (latency + unc) + check_crpr;
            let src_clk_offset = path.tag.clk_edge.map_or(0.0, |e| -self.edge_time(e));
            (tgt_clk_arrival + pd.delay) - src_clk_offset
        };
        if path.tag.mm == MAX {
            with_delay - margin
        } else {
            with_delay + margin
        }
    }

    /// `Search::pathClkPathArrival`: a propagated clock's source clock path arrival — back along
    /// the path to its first clock path, or to the path a clock-to-Q edge left (`clkPathArrival`:
    /// its arrival); else (ideal, or an input's clock) the clock edge's time + the latency.
    fn path_clk_path_arrival(&self, path: &Path) -> f32 {
        if path.tag.clk_edge.is_some_and(|e| self.propagated(e)) {
            let mut p = path;
            loop {
                if p.tag.is_clock {
                    return p.arrival;
                }
                let Some((_, prev)) = self.prev_path(p) else { break };
                if p.prev.is_some_and(|pr| matches!(self.role(pr.edge), Some(Role::RegClkToQ | Role::LatchEnToQ))) {
                    return prev.arrival;
                }
                p = prev;
            }
        }
        // `clk_edge->time() + clk_info->latency()`
        path.tag.clk_edge.map_or(0.0, |e| self.edge_time(e) + f32::from_bits(path.tag.latency))
    }

    /// A min path's ends (`PathEndOutputDelay` / `PathEndCheck` under the hold role): the
    /// output delay's hold end, `target + −min delay`; else each hold check, against the LATE
    /// (max) target clock path (`tgtClkEarlyLate`), `(target + margin) − crpr`. The target time is
    /// the hold cycle accounting's.
    fn hold_path_ends(&self, v: usize, ods: &[usize], i: usize, path: &Path, src_edge: usize, req: &mut [f32]) {
        if !ods.is_empty() {
            for &d in ods {
                if self.sdc.output_delays[d].exists[path.tag.rf][MIN] {
                    let tgt_edge = 2 * self.sdc.output_delays[d].clock;
                    if !self.sdc.same_clock_group(src_edge / 2, tgt_edge / 2) {
                        continue;
                    }
                    let tgt_time = self.accting(src_edge, tgt_edge).required[ACCT_HOLD];
                    let unc = self.sdc.check_clk_uncertainty(Some(src_edge), tgt_edge, MIN);
                    let mcp = self.mcp_adjustment(path, &self.graph.vname(v), src_edge, tgt_edge, MIN);
                    let margin = -self.sdc.output_delays[d].delay[path.tag.rf][MIN];
                    let latency = self.output_tgt_latency(tgt_edge, MIN);
                    Self::required_set(req, i, (((tgt_time + (0.0 + latency)) + unc) + mcp) + margin, MIN);
                }
            }
            return;
        }
        // Hold and removal checks alike (removal takes hold's cycle accounting, `setHoldAccting`).
        for &e in self.graph.in_edges[v].iter().rev() {
            if !matches!(self.role(e), Some(Role::Hold | Role::Removal)) || !self.check_edge_enabled(e) {
                continue;
            }
            let EdgeKind::Gate { set } = self.graph.edges[e].kind else { continue };
            let tgt_v = self.graph.edges[e].from;
            for (k, arc) in self.graph.arc_set(e, set).arcs.iter().enumerate() {
                if arc.to_rf != path.tag.rf {
                    continue;
                }
                for tgt in &self.paths[tgt_v] {
                    if tgt.tag.mm != MAX || tgt.tag.rf != arc.from_rf || !tgt.tag.is_clock {
                        continue;
                    }
                    let tgt_edge = tgt.tag.clk_edge.expect("a clock path has an edge");
                    if !self.sdc.same_clock_group(src_edge / 2, tgt_edge / 2) {
                        continue;
                    }
                    let latency = self.tgt_clk_delay(tgt);
                    // `visitCheckEnd`: a path delay completing here overrides the check.
                    if let Some(id) = self.sdc.path_delay_to_with(&self.first_to, path.tag.states, &self.graph.vname(v), true, MIN) {
                        let unc = self.sdc.check_clk_uncertainty(Some(src_edge), tgt_edge, MIN);
                        let required = self.path_delay_required(path, id, self.check_margin(e, k, MIN), latency, unc, self.check_crpr(path, tgt_v, tgt));
                        Self::required_set(req, i, required, MIN);
                        continue;
                    }
                    Self::required_set(req, i, self.hold_check_required(path, &self.graph.vname(v), src_edge, e, k, tgt_v, tgt), MIN);
                }
            }
        }
    }

    /// The clock path a tag's CRPR clock path names.
    fn crpr_clk_path(&self, c: &CrprPath) -> Option<&Path> {
        self.paths[c.vertex].iter().find(|p| p.tag.is_clock && p.tag.rf == c.rf && p.tag.mm == c.mm && p.tag.clk_edge == Some(c.clk_edge))
    }

    /// The fanin path the arrival came from.
    pub fn prev_path(&self, p: &Path) -> Option<(usize, &Path)> {
        let prev = p.prev?;
        self.paths[prev.vertex].iter().find(|q| q.tag.matches(&prev.tag)).map(|q| (prev.vertex, q))
    }

    /// `|arrival − otherMinMaxArrival|`.
    fn crpr_arrival_diff(&self, v: usize, p: &Path) -> f32 {
        let other = self.paths[v].iter().find(|o| o.tag.mm == 1 - p.tag.mm && o.tag.rf == p.tag.rf && o.tag.matches_crpr(&p.tag)).map_or(p.arrival, |o| o.arrival);
        (p.arrival - other).abs()
    }

    /// The check CRPR for a data path ending at a check against the target clock path
    /// `tgt` (at `tgt_v`): the target clock path backed up to the first pin the data tag's CRPR
    /// clock path also has, whatever the two transitions there (`same_pin`, the default crpr
    /// mode); the credit is the smaller of the two paths' `|max − min|` there. No common pin, or
    /// no CRPR clock path (a path from an input): 0.
    fn check_crpr(&self, path: &Path, tgt_v: usize, tgt: &Path) -> f32 {
        let Some(c) = path.tag.crpr else { return 0.0 };
        let Some(src) = self.crpr_clk_path(&c) else { return 0.0 };
        // `checkCrpr1`: both clock infos propagated, the same clock (`crprPossible`, no generated
        // clocks here), the CRPR clock path of the other min/max.
        let (Some(se), Some(te)) = (src.tag.clk_edge, tgt.tag.clk_edge) else { return 0.0 };
        if src.tag.mm == tgt.tag.mm || !self.propagated(se) || !self.propagated(te) || se / 2 != te / 2 {
            return 0.0;
        }
        // `findCrpr` (OpenSTA 9ef4b4f0: no levels): every pin of the source clock path, then the
        // target clock path backed up to the first pin the source path has.
        let mut src_pins: HashMap<String, (usize, &Path)> = HashMap::new();
        let mut at = Some((c.vertex, src));
        while let Some((v, p)) = at {
            src_pins.insert(self.graph.vname(v), (v, p));
            at = self.prev_path(p);
        }
        let mut at = Some((tgt_v, tgt));
        while let Some((tv, tp)) = at {
            if let Some(&(sv, sp)) = src_pins.get(self.graph.vname(tv).as_str()) {
                // `sta_crpr_mode same_pin` (the default): the transitions need not agree there.
                return self.crpr_arrival_diff(sv, sp).min(self.crpr_arrival_diff(tv, tp));
            }
            at = self.prev_path(tp);
        }
        0.0
    }

    /// `Sta::slack(vertex, rf, min_max)`: over the paths of that min/max (and transition, when
    /// given), the fuzzily least slack in tag order — `Path::slack`: `required − arrival` for a
    /// max path, `arrival − required` for a min path; `INF` with none.
    pub fn slack_of(&self, v: usize, mm: usize, rf: Option<usize>) -> f32 {
        let mut slack = INF;
        for p in self.paths[v].iter().filter(|p| p.tag.mm == mm && rf.is_none_or(|r| p.tag.rf == r)) {
            let s = if mm == MAX { p.required - p.arrival } else { p.arrival - p.required };
            if crate::fuzzy::less(s, slack) {
                slack = s;
            }
        }
        slack
    }

    /// The fuzzily least `required − arrival` over max paths, in tag
    /// order (`INF` with none).
    /// `Search::wnsSlacks`: the slack an endpoint counts toward the worst and the total negative
    /// slack, the max analysis (setup) when `max`, else the min (hold). A vertex with fanout takes its OWN path ends' slacks only — its paths'
    /// required times include the ends downstream (an asynchronous reset's recovery check, and the
    /// clear arc on to the register's output), which are counted where they end; any other vertex
    /// its paths' slacks.
    pub fn wns_slack(&self, v: usize, max: bool) -> f32 {
        let mm = if max { MAX } else { MIN };
        let mut req: Vec<f32> = self.paths[v].iter().map(|p| if p.tag.mm == MAX { INF } else { -INF }).collect();
        if self.has_fanout(v) {
            self.visit_path_ends(v, &mut req);
        } else {
            for (r, p) in req.iter_mut().zip(&self.paths[v]) {
                *r = p.required;
            }
        }
        let mut slack = INF;
        for (p, r) in self.paths[v].iter().zip(req) {
            if p.tag.mm == mm {
                let s = if mm == MAX { r - p.arrival } else { p.arrival - r };
                if crate::fuzzy::less(s, slack) {
                    slack = s;
                }
            }
        }
        slack
    }

    pub fn vertex_slack(&self, v: usize) -> f32 {
        let mut slack = INF;
        for p in &self.paths[v] {
            if p.tag.mm == MAX {
                let s = p.required - p.arrival;
                if crate::fuzzy::less(s, slack) {
                    slack = s;
                }
            }
        }
        slack
    }

    /// The fuzzily least slack over the net's LOAD pins, in the net's pin
    /// order.
    pub fn net_slack(&self, loads: &[usize]) -> f32 {
        let mut slack = INF;
        for &v in loads {
            let s = self.vertex_slack(v);
            if crate::fuzzy::less(s, slack) {
                slack = s;
            }
        }
        slack
    }
}

/// The required a path is made with (`Path::required_`): `delayInitValue` of the path's OPPOSITE
/// min/max — +INF for a max path, −INF for a min path — so a vertex the required search never
/// reaches reports an INFINITE slack. Upstream OpenSTA f861c627 ("required init", #523); before it
/// the init was 0 and an unconnected input port reported a slack of minus its arrival.
pub(crate) fn required_init(mm: usize) -> f32 {
    if mm == MAX { INF } else { -INF }
}

/// A seed sets (or replaces) its tag's arrival.
fn set_arrival(bldr: &mut Bldr, tag: Tag, arrival: f32) {
    let path = Path { tag, arrival, required: required_init(tag.mm), prev: None };
    match bldr.find(&tag) {
        Some(i) => bldr.paths[i] = path,
        None => bldr.paths.push(path),
    }
}

/// Each port's delays, one per clock in the order first made (`Sdc::findInputDelay` keys a delay
/// by pin and clock edge). A later entry for the same port and clock replaces the earlier one in
/// its place, as `setInputDelay` without `-add_delay` overwrites the delay it finds.
fn port_delays(list: &[PortDelay]) -> HashMap<String, Vec<usize>> {
    let mut map: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, d) in list.iter().enumerate() {
        let on = map.entry(d.port.clone()).or_default();
        match on.iter().position(|&k| list[k].clock == d.clock) {
            Some(k) => on[k] = i,
            None => on.push(i),
        }
    }
    map
}

#[cfg(test)]
mod tests {
    /// Upstream rule (`Sim::isDisabledCond` → `arcEdgesMatch`, OpenSTA fdb00f48 / c2f099ca at
    /// cc9027d6): a true `when` set disables the default set only when it has an arc to each output
    /// edge the default set has; asap7's ICG conditional CLK->GCLK set (fall only) leaves the
    /// default rise arc timed.
    #[test]
    fn a_true_cond_set_disables_the_default_only_when_it_covers_its_edges() {
        use super::{arc_edges_match, arc_to_edges};
        assert!(arc_edges_match([true, true], [true, true]));
        assert!(!arc_edges_match([true, true], [false, true]), "the ICG case: fall only");
        assert!(arc_edges_match([false, true], [false, true]));
        assert!(arc_edges_match([false, true], [true, true]), "a superset covers");
        assert!(!arc_edges_match([true, false], [false, true]));
        let set = |rfs: &[usize]| crate::liberty::ArcSet {
            from: "CLK".into(),
            to: "GCLK".into(),
            role: crate::liberty::Role::Combinational,
            timing_type: "combinational".into(),
            cond: None,
            arcs: rfs.iter().map(|&rf| crate::liberty::Arc { from_rf: rf, to_rf: rf, model: crate::liberty::Model::Check(crate::table::Table { axes: vec![], values: vec![0.0] }) }).collect(),
            retain: None,
        };
        assert_eq!(arc_to_edges(&set(&[1])), [false, true]);
        assert_eq!(arc_to_edges(&set(&[0, 1])), [true, true]);
    }

    use super::*;
    use crate::liberty::{Library, FALL, RISE};

    /// Rule (`Resizer::driveResistance(drvr_pin)`, OpenROAD #12109 in the f11b4276 pin): the
    /// largest arc drive over the driver's fanin edges `EvalPred` searches — not
    /// `LibertyPort::driveResistance` over every arc into the port. A register's clear arc
    /// (preset / clear arcs disabled by default) does not count: Q's drive here is CLK -> Q's
    /// (3 ns / 2 pF), not the clear arc's larger 7 ns / 2 pF. With CLK held constant no edge is
    /// searched (`None`: the caller falls back to the port's).
    #[test]
    fn drive_resistance_reads_only_the_searched_fanin_arcs() {
        let text = r#"library (l) { time_unit : "1ns" ; capacitive_load_unit (1, pf) ;
            lu_table_template (t) { variable_1 : input_net_transition ; variable_2 : total_output_net_capacitance ;
              index_1 ("0, 1") ; index_2 ("0, 2") ; }
            cell (dffr) {
              ff (IQ, IQN) { clocked_on : "CLK"; next_state : "D"; clear : "!RN"; }
              pin (CLK) { direction : input ; clock : true ; }
              pin (D) { direction : input ; }
              pin (RN) { direction : input ; }
              pin (Q) { direction : output ; function : "IQ" ;
                timing () { related_pin : "CLK" ; timing_type : rising_edge ;
                  rise_transition (t) { values ("1, 3", "5, 9") ; } fall_transition (t) { values ("1, 3", "5, 9") ; } }
                timing () { related_pin : "RN" ; timing_type : clear ; timing_sense : positive_unate ;
                  fall_transition (t) { values ("1, 7", "5, 9") ; } } } } }"#;
        let libs = vec![Library::read(&crate::liberty_parse::parse(text).unwrap()).unwrap()];
        let i = |k: usize, p: &str| Conn::Inst(k, p.into());
        let net = |n: &str, pins: Vec<Conn>| Net { name: n.into(), pins }.into();
        let netlist = Netlist {
            insts: vec![crate::netlist::inst("f1", "dffr")],
            ports: vec![("clk".into(), PortDir::Input), ("d".into(), PortDir::Input), ("rn".into(), PortDir::Input), ("q".into(), PortDir::Output)],
            nets: vec![net("clk", vec![i(0, "CLK"), Conn::Port(0)]), net("d", vec![i(0, "D"), Conn::Port(1)]), net("rn", vec![i(0, "RN"), Conn::Port(2)]), net("q", vec![i(0, "Q"), Conn::Port(3)])],
        };
        let mut g = Graph::build(&libs, &netlist).unwrap();
        let q = (0..g.vertices.len()).find(|&x| g.vname(x) == "f1/Q").unwrap();
        let (clk_q, clear) = ((3.0 * 1e-9f32) / (2.0 * 1e-12f32), (7.0 * 1e-9f32) / (2.0 * 1e-12f32));
        assert_eq!(libs[0].cells["dffr"].drive_resistance("Q"), clear, "the port's: every arc");
        assert_eq!(eval_drive_resistance(&g, &libs, q), Some(clk_q), "the searched arcs: not the clear arc");
        g.sdc.constants.insert("f1/CLK".into(), false);
        assert_eq!(eval_drive_resistance(&g, &libs, q), None, "CLK constant: nothing searched");
    }

    /// Rule (`Resizer::driveResistance`: `edge->timingArcSet()->arcs()`, the graph's own arcs and
    /// no `sceneArc`): the drive is the LINK library's at every scene. On the fast scene's graph
    /// it is still the slow (linked) library's 3 ns / 2 pF, not the fast one's 1 ns / 2 pF.
    #[test]
    fn drive_resistance_is_the_link_librarys_at_every_scene() {
        let lib = |d: u32| {
            let text = format!(r#"library (l) {{ time_unit : "1ns" ; capacitive_load_unit (1, pf) ;
            lu_table_template (t) {{ variable_1 : input_net_transition ; variable_2 : total_output_net_capacitance ;
              index_1 ("0, 1") ; index_2 ("0, 2") ; }}
            cell (buf) {{
              pin (A) {{ direction : input ; }}
              pin (Y) {{ direction : output ; function : "A" ;
                timing () {{ related_pin : "A" ; timing_sense : positive_unate ;
                  rise_transition (t) {{ values ("0, {d}", "5, 9") ; }} fall_transition (t) {{ values ("0, {d}", "5, 9") ; }} }} }} }} }}"#);
            vec![Library::read(&crate::liberty_parse::parse(&text).unwrap()).unwrap()]
        };
        let (slow, fast) = (lib(3), lib(1));
        let i = |p: &str| Conn::Inst(0, p.into());
        let netlist = Netlist {
            insts: vec![crate::netlist::inst("b1", "buf")],
            ports: vec![("a".into(), PortDir::Input), ("y".into(), PortDir::Output)],
            nets: vec![Net { name: "a".into(), pins: vec![i("A"), Conn::Port(0)] }.into(), Net { name: "y".into(), pins: vec![i("Y"), Conn::Port(1)] }.into()],
        };
        let Ok(gs) = crate::scenes::scene_views(Graph::build(&slow, &netlist).unwrap(), 0, &[&slow, &fast]) else { panic!("the scenes share the graph") };
        let y = (0..gs[0].vertices.len()).find(|&x| gs[0].vname(x) == "b1/Y").unwrap();
        assert_eq!(fast[0].cells["buf"].drive_resistance("Y"), (1.0 * 1e-9f32) / (2.0 * 1e-12f32), "the scenes differ");
        for g in &gs {
            assert_eq!(eval_drive_resistance(g, &slow, y), Some((3.0 * 1e-9f32) / (2.0 * 1e-12f32)));
        }
    }
    use crate::netlist::{Conn, Net, Netlist, PortDir};
    use crate::sdc::{Clock, PortDelay};

    const LIB: &str = r#"library (t) {
      time_unit : "1ns"; capacitive_load_unit (1, pf);
      cell (buf) {
        pin (A) { direction : input; capacitance : 0.001; }
        pin (X) { direction : output; function : "A";
          timing () { related_pin : "A"; timing_sense : positive_unate;
            cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
            cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } } }
      }
      cell (dff) {
        ff (IQ, IQN) { clocked_on : "CLK"; next_state : "D"; }
        pin (CLK) { direction : input; capacitance : 0.001; clock : true; }
        pin (D) { direction : input; capacitance : 0.001;
          timing () { related_pin : "CLK"; timing_type : setup_rising;
            rise_constraint (scalar) { values ("0.05"); } fall_constraint (scalar) { values ("0.06"); } }
          timing () { related_pin : "CLK"; timing_type : hold_rising;
            rise_constraint (scalar) { values ("0.02"); } fall_constraint (scalar) { values ("0.03"); } } }
        pin (Q) { direction : output; function : "IQ";
          timing () { related_pin : "CLK"; timing_type : rising_edge;
            cell_rise (scalar) { values ("0.3"); } rise_transition (scalar) { values ("0.1"); }
            cell_fall (scalar) { values ("0.35"); } fall_transition (scalar) { values ("0.1"); } } }
      }
    }"#;

    /// clk -> b1 -> {f1, f2}/CLK; in -> f1/D; f1/Q -> f2/D; f2/Q -> out. Period 1 ns, io 0.2 ns.
    fn design() -> (Vec<Library>, Netlist, Sdc) {
        let libs = vec![Library::read(&crate::liberty_parse::parse(LIB).unwrap()).unwrap()];
        let i = |k: usize, p: &str| Conn::Inst(k, p.into());
        let net = |n: &str, pins: Vec<Conn>| Net { name: n.into(), pins }.into();
        let netlist = Netlist {
            insts: vec![crate::netlist::inst("b1", "buf"), crate::netlist::inst("f1", "dff"), crate::netlist::inst("f2", "dff")],
            ports: vec![("clk".into(), PortDir::Input), ("in".into(), PortDir::Input), ("out".into(), PortDir::Output)],
            nets: vec![
                net("clk", vec![i(0, "A"), Conn::Port(0)]),
                net("cb", vec![i(0, "X"), i(1, "CLK"), i(2, "CLK")]),
                net("in", vec![i(1, "D"), Conn::Port(1)]),
                net("q1", vec![i(1, "Q"), i(2, "D")]),
                net("out", vec![i(2, "Q"), Conn::Port(2)]),
            ],
        };
        let sdc = Sdc {
            clocks: vec![Clock::new("c", 1e-9, "clk", true)],
            input_delays: vec![PortDelay::uniform("in", 0.2e-9)],
            output_delays: vec![PortDelay::uniform("out", 0.2e-9)],
            path_delays: Vec::new(),
        };
        (libs, netlist, sdc)
    }

    fn timed<R>(f: impl FnOnce(&Search, &dyn Fn(&str) -> usize) -> R) -> R {
        timed_with(|_| {}, f)
    }

    /// [`timed`] with the constraints edited first.
    fn timed_with<R>(edit: impl FnOnce(&mut Sdc), f: impl FnOnce(&Search, &dyn Fn(&str) -> usize) -> R) -> R {
        let (libs, netlist, mut sdc) = design();
        edit(&mut sdc);
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        f(&s, &v)
    }

    /// Rule (`Search::findRequireds`, a worklist: `seedRequireds` then the fanin of each vertex
    /// whose requireds changed): an input port with an input delay and no fanout is never an
    /// endpoint (no fanin) nor anyone's fanin, so it keeps the required its path is made with —
    /// `Path::required_ = delayInitValue(minMax()->opposite())` since OpenSTA f861c627 (#523):
    /// +INF on a max path, −INF on a min path — and both its setup and hold slacks are INFINITE.
    /// Before f861c627 the init was 0 and the slack minus the arrival (rv_plic_lite's unconnected
    /// input bits, `tests/correlation.rs`, moved from −input_delay to INF at the 4155ac31 repin).
    #[test]
    fn an_input_port_with_no_fanout_keeps_the_initial_required() {
        let (libs, mut netlist, mut sdc) = design();
        netlist.ports.push(("spare".into(), PortDir::Input));
        netlist.nets.push(Net { name: "spare".into(), pins: vec![Conn::Port(3)] }.into());
        sdc.input_delays.push(PortDelay::uniform("spare", 0.3e-9));
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let v = (0..g.vertices.len()).position(|x| g.vname(x) == "spare").unwrap();
        assert!(!s.is_endpoint(v));
        for mm in [MAX, MIN] {
            let slack = s.slack_of(v, mm, None);
            assert!(slack >= INF * 0.5, "min/max {mm}: the initial required is ±INF, slack {slack} must be infinite");
        }
        assert_eq!(required_init(MAX), INF);
        assert_eq!(required_init(MIN), -INF);
        // a connected input's required comes from its fanout, as before
        let i = (0..g.vertices.len()).position(|x| g.vname(x) == "in").unwrap();
        let connected = s.slack_of(i, MAX, None);
        assert!(connected > 0.0 && connected < INF * 0.5, "a connected input has a finite slack, got {connected}");
    }

    fn path(s: &Search, v: usize, rf: usize, is_clock: bool) -> Path {
        *s.paths[v].iter().find(|p| p.tag.rf == rf && p.tag.mm == MAX && p.tag.is_clock == is_clock).unwrap()
    }

    /// A clock-gate loop through a latch: f1's Q is the latch's D, the latch (enabled by the clock)
    /// gates the clock through an and2, and the gated clock clocks f1 again; f2 captures the latch
    /// on the clock. In the graph that is a loop, closed only by the latch D->Q edge.
    /// A library with slew x load tables, so every slew and delay depends on its fanin and load.
    const LIB_WIDE: &str = r#"library (w) {
      time_unit : "1ns"; capacitive_load_unit (1, pf);
      lu_table_template (t) { variable_1 : input_net_transition; variable_2 : total_output_net_capacitance; index_1 ("0.01, 0.5"); index_2 ("0.001, 0.1"); }
      cell (buf) {
        pin (A) { direction : input; capacitance : 0.002; }
        pin (X) { direction : output; function : "A";
          timing () { related_pin : "A"; timing_sense : positive_unate;
            cell_rise (t) { values ("0.05, 0.3", "0.08, 0.4"); } rise_transition (t) { values ("0.02, 0.5", "0.06, 0.6"); }
            cell_fall (t) { values ("0.06, 0.32", "0.09, 0.41"); } fall_transition (t) { values ("0.03, 0.45", "0.05, 0.55"); } } }
      }
      cell (and2) {
        pin (A) { direction : input; capacitance : 0.0015; }
        pin (B) { direction : input; capacitance : 0.0017; }
        pin (X) { direction : output; function : "A&B";
          timing () { related_pin : "A"; timing_sense : positive_unate;
            cell_rise (t) { values ("0.07, 0.35", "0.1, 0.45"); } rise_transition (t) { values ("0.03, 0.55", "0.07, 0.65"); }
            cell_fall (t) { values ("0.08, 0.37", "0.11, 0.47"); } fall_transition (t) { values ("0.04, 0.5", "0.06, 0.6"); } }
          timing () { related_pin : "B"; timing_sense : positive_unate;
            cell_rise (t) { values ("0.075, 0.36", "0.105, 0.46"); } rise_transition (t) { values ("0.031, 0.56", "0.071, 0.66"); }
            cell_fall (t) { values ("0.085, 0.38", "0.115, 0.48"); } fall_transition (t) { values ("0.041, 0.51", "0.061, 0.61"); } } }
      }
      cell (dff) {
        ff (IQ, IQN) { clocked_on : "CLK"; next_state : "D"; }
        pin (CLK) { direction : input; capacitance : 0.001; clock : true; }
        pin (D) { direction : input; capacitance : 0.001;
          timing () { related_pin : "CLK"; timing_type : setup_rising;
            rise_constraint (scalar) { values ("0.05"); } fall_constraint (scalar) { values ("0.06"); } }
          timing () { related_pin : "CLK"; timing_type : hold_rising;
            rise_constraint (scalar) { values ("0.02"); } fall_constraint (scalar) { values ("0.03"); } } }
        pin (Q) { direction : output; function : "IQ";
          timing () { related_pin : "CLK"; timing_type : rising_edge;
            cell_rise (t) { values ("0.2, 0.5", "0.25, 0.6"); } rise_transition (t) { values ("0.05, 0.5", "0.08, 0.6"); }
            cell_fall (t) { values ("0.22, 0.52", "0.27, 0.62"); } fall_transition (t) { values ("0.05, 0.45", "0.07, 0.55"); } } }
      }
      cell (lat) {
        latch (IQ, IQN) { enable : "G"; data_in : "D"; }
        pin (G) { direction : input; capacitance : 0.001; clock : true; }
        pin (D) { direction : input; capacitance : 0.001;
          timing () { related_pin : "G"; timing_type : setup_falling;
            rise_constraint (scalar) { values ("0.04"); } fall_constraint (scalar) { values ("0.05"); } }
          timing () { related_pin : "G"; timing_type : hold_falling;
            rise_constraint (scalar) { values ("0.01"); } fall_constraint (scalar) { values ("0.02"); } } }
        pin (Q) { direction : output; function : "IQ";
          timing () { related_pin : "D"; timing_type : combinational; timing_sense : positive_unate;
            cell_rise (t) { values ("0.15, 0.4", "0.2, 0.5"); } rise_transition (t) { values ("0.04, 0.5", "0.07, 0.6"); }
            cell_fall (t) { values ("0.16, 0.41", "0.21, 0.51"); } fall_transition (t) { values ("0.04, 0.45", "0.06, 0.55"); } }
          timing () { related_pin : "G"; timing_type : rising_edge;
            cell_rise (t) { values ("0.2, 0.45", "0.25, 0.55"); } rise_transition (t) { values ("0.05, 0.5", "0.08, 0.6"); }
            cell_fall (t) { values ("0.21, 0.46", "0.26, 0.56"); } fall_transition (t) { values ("0.05, 0.45", "0.07, 0.55"); } } }
      }
    }"#;

    /// A wide, deep design from `seed`: `width` lanes of `depth` stages from `in<j>` to `out<j>`.
    /// A stage is an and2 of its lane and a pseudo-random other lane (so fanouts and loads vary),
    /// a dff every 4th stage, a latch on odd lanes at stage 6. The clock is propagated through a
    /// two-level buffer tree. Each net gets a star RC network (driver to every load), so the
    /// gate delays are DMP.
    pub(crate) fn wide_design(seed: u64, width: usize, depth: usize) -> (Vec<Library>, Netlist, Sdc, HashMap<String, crate::graph::NetParasitics>) {
        let libs = vec![Library::read(&crate::liberty_parse::parse(LIB_WIDE).unwrap()).unwrap()];
        let mut st = seed.wrapping_mul(2862933555777941757).wrapping_add(3037000493);
        let mut rnd = |k: usize| {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (st >> 33) as usize % k
        };
        let mut insts = Vec::new();
        let mut pins: HashMap<String, Vec<Conn>> = HashMap::new();
        let mut order: Vec<String> = Vec::new();
        let mut on = |net: String, c: Conn, pins: &mut HashMap<String, Vec<Conn>>| {
            if !pins.contains_key(&net) {
                order.push(net.clone());
            }
            pins.entry(net).or_default().push(c);
        };
        let mut ports: Vec<(String, PortDir)> = vec![("clk".into(), PortDir::Input)];
        on("clk".into(), Conn::Port(0), &mut pins);
        insts.push(crate::netlist::inst("cb0", "buf"));
        on("clk".into(), Conn::Inst(0, "A".into()), &mut pins);
        on("ck0".into(), Conn::Inst(0, "X".into()), &mut pins);
        let leaves = 4;
        for k in 0..leaves {
            let i = insts.len();
            insts.push(crate::netlist::inst(format!("cb1_{k}"), "buf"));
            on("ck0".into(), Conn::Inst(i, "A".into()), &mut pins);
            on(format!("ck1_{k}"), Conn::Inst(i, "X".into()), &mut pins);
        }
        for j in 0..width {
            let p = ports.len();
            ports.push((format!("in{j}"), PortDir::Input));
            on(format!("n0_{j}"), Conn::Port(p), &mut pins);
        }
        for d in 1..=depth {
            for j in 0..width {
                let i = insts.len();
                let (prev, out) = (format!("n{}_{j}", d - 1), format!("n{d}_{j}"));
                let ck = format!("ck1_{}", rnd(leaves));
                if d % 4 == 0 {
                    insts.push(crate::netlist::inst(format!("f{d}_{j}"), "dff"));
                    on(prev, Conn::Inst(i, "D".into()), &mut pins);
                    on(ck, Conn::Inst(i, "CLK".into()), &mut pins);
                    on(out, Conn::Inst(i, "Q".into()), &mut pins);
                } else if d == 6 && j % 2 == 1 {
                    insts.push(crate::netlist::inst(format!("l{d}_{j}"), "lat"));
                    on(prev, Conn::Inst(i, "D".into()), &mut pins);
                    on(ck, Conn::Inst(i, "G".into()), &mut pins);
                    on(out, Conn::Inst(i, "Q".into()), &mut pins);
                } else {
                    insts.push(crate::netlist::inst(format!("g{d}_{j}"), "and2"));
                    let other = format!("n{}_{}", d - 1, rnd(width));
                    on(prev, Conn::Inst(i, "A".into()), &mut pins);
                    on(other, Conn::Inst(i, "B".into()), &mut pins);
                    on(out, Conn::Inst(i, "X".into()), &mut pins);
                }
            }
        }
        for j in 0..width {
            let p = ports.len();
            ports.push((format!("out{j}"), PortDir::Output));
            on(format!("n{depth}_{j}"), Conn::Port(p), &mut pins);
        }
        let mut par = HashMap::new();
        let pin_name = |c: &Conn| match c {
            Conn::Port(p) => ports[*p].0.clone(),
            Conn::Inst(i, pin) => format!("{}/{pin}", insts[*i].0),
        };
        let is_driver = |c: &Conn| match c {
            Conn::Port(p) => ports[*p].1 == PortDir::Input,
            Conn::Inst(_, pin) => matches!(pin.as_str(), "X" | "Q"),
        };
        for name in &order {
            let conns = &pins[name];
            let Some(dr) = conns.iter().position(is_driver) else { continue };
            let mut names = vec![pin_name(&conns[dr])];
            names.extend(conns.iter().enumerate().filter(|&(k, _)| k != dr).map(|(_, c)| pin_name(c)));
            let n = names.len();
            let node_caps = (0..n).map(|k| 1e-15 * (1 + (k + rnd(5)) % 7) as f32).collect();
            let resistors = (1..n).map(|k| (0, k, 20.0 + 15.0 * rnd(9) as f32)).collect();
            par.insert(name.clone(), crate::graph::NetParasitics { node_names: names, network: crate::parasitics::Network { node_caps, resistors }, ..Default::default() });
        }
        let nets = order.iter().map(|n| Net { name: n.clone(), pins: pins[n].clone() }.into()).collect();
        let netlist = Netlist { insts, ports, nets };
        let ins: Vec<PortDelay> = (0..width).map(|j| PortDelay::uniform(&format!("in{j}"), 0.1e-9 + 0.01e-9 * (j % 5) as f32)).collect();
        let outs: Vec<PortDelay> = (0..width).map(|j| PortDelay::uniform(&format!("out{j}"), 0.2e-9)).collect();
        let sdc = Sdc { clocks: vec![Clock::new("c", 2e-9, "clk", true)], input_delays: ins, output_delays: outs, path_delays: Vec::new() };
        (libs, netlist, sdc, par)
    }

    /// Everything a timing run stores, as bits: slews, delays, `clamped`, the dcalc trace, and per
    /// vertex each path's tag, arrival, required and predecessor.
    pub(crate) fn timing_bits(seed: u64, width: usize, depth: usize, threads: i32) -> Vec<String> {
        let (libs, netlist, sdc, par) = wide_design(seed, width, depth);
        let mut g = Graph::build(&libs, &netlist).unwrap();
        assert_eq!(g.set_thread_count(threads), crate::par::resolve_thread_count(threads));
        let mut trace = Vec::new();
        g.find_delays(&par, Some(&mut trace)).unwrap();
        let mut out = Vec::new();
        for v in 0..g.vertices.len() {
            let b: Vec<u32> = g.slew[v].iter().flatten().map(|x| x.to_bits()).collect();
            out.push(format!("slew {} {b:?}", g.vname(v)));
        }
        for (e, row) in g.delay.iter().enumerate() {
            let b: Vec<u32> = row.iter().flatten().map(|x| x.to_bits()).collect();
            out.push(format!("delay {e} {b:?}"));
        }
        out.push(format!("clamped {:?}", g.clamped));
        out.extend(trace);
        let mut s = Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        for (v, paths) in s.paths.iter().enumerate() {
            for p in paths {
                out.push(format!("path {} {:?} {:08x} {:08x} {:?}", g.vname(v), p.tag, p.arrival.to_bits(), p.required.to_bits(), p.prev));
            }
        }
        out
    }

    /// 🔑 Rule (`BfsIterator::visitParallel`: a level runs on any thread and is a barrier; each
    /// visit reads lower levels and writes its own vertex): delay calculation, arrivals and
    /// requireds on 2, 4 or 16 threads store the same bits as on 1 — every slew, delay, trace line
    /// and `clamped` entry in the serial order, every path's tag, arrival, required and
    /// predecessor. Latches (postponed passes) and DMP gates on RC loads included.
    /// Every stored path list is exactly as long as its paths: no spare capacity (memory, not
    /// values; the reference stores a vertex's paths in an array of exactly its tag group's size).
    #[test]
    fn stored_path_lists_hold_no_spare_capacity() {
        let (libs, netlist, sdc, par) = wide_design(7, 24, 8);
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&par, None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        let stored: usize = s.paths.iter().map(Vec::len).sum();
        assert!(stored > 1000, "a design with paths to check: {stored}");
        for (v, paths) in s.paths.iter().enumerate() {
            assert_eq!(paths.capacity(), paths.len(), "spare capacity at {}", g.vname(v));
        }
    }

    /// Once cached, an edge's arc set is the very set the name lookup finds (the cell by name in
    /// its library, then its set): the cache never answers otherwise than the uncached graph.
    #[test]
    fn cached_arc_sets_are_the_ones_the_name_lookup_finds() {
        let (libs, netlist, _, _) = wide_design(5, 16, 6);
        let mut g = Graph::build(&libs, &netlist).unwrap();
        let gates: Vec<(usize, usize)> = (0..g.edges.len())
            .filter_map(|e| match g.edges[e].kind {
                EdgeKind::Gate { set } => Some((e, set)),
                EdgeKind::Wire | EdgeKind::Free => None,
            })
            .collect();
        let by_name: Vec<*const crate::liberty::ArcSet> = gates.iter().map(|&(e, set)| g.arc_set(e, set) as *const _).collect();
        assert!(gates.len() > 100 && by_name.iter().collect::<std::collections::HashSet<_>>().len() > 1, "several sets");
        g.cache_arc_sets();
        for (&(e, set), &want) in gates.iter().zip(&by_name) {
            assert!(std::ptr::eq(g.arc_set(e, set), want), "edge {e} set {set}");
        }
    }

    /// The order kept for the passes is the order levelization finds, and loop breaking drops it
    /// (what levelization follows may change): the cache never answers otherwise than the graph.
    #[test]
    fn the_kept_topological_order_is_the_computed_one() {
        let (libs, netlist, _, _) = wide_design(5, 16, 6);
        let mut g = Graph::build(&libs, &netlist).unwrap();
        let want = g.topo_order().unwrap();
        g.cache_topo_order();
        assert_eq!(g.topo_order().unwrap(), want);
        g.break_loops();
        assert_eq!(g.topo_order().unwrap(), want, "recomputed after loop breaking");
    }

    #[test]
    fn every_thread_count_times_a_multi_level_design_bit_for_bit() {
        let serial = timing_bits(1, 64, 14, 1);
        assert!(serial.iter().any(|l| l.starts_with("dcalc|gate|")), "the fixture takes the DMP path");
        assert!(serial.len() > 5000, "a multi-level design: {} lines", serial.len());
        for threads in [2, 4, 16] {
            let par = timing_bits(1, 64, 14, threads);
            assert_eq!(par.len(), serial.len(), "threads {threads}");
            for (a, b) in serial.iter().zip(&par) {
                assert_eq!(a, b, "threads {threads}");
            }
        }
    }

    /// The same rule on a small design (6 lanes, 5 stages) at 4 threads: waves wider than the
    /// thread count, small enough for Miri and ThreadSanitizer.
    #[test]
    fn a_small_design_times_alike_on_four_threads() {
        assert_eq!(timing_bits(3, 6, 5, 4), timing_bits(3, 6, 5, 1));
    }

    proptest::proptest! {
        #![proptest_config(proptest::prelude::ProptestConfig { cases: 32, ..Default::default() })]

        /// Differential: random designs (seed, width, depth) timed at 1 and at N threads store the
        /// same bits ([`every_thread_count_times_a_multi_level_design_bit_for_bit`]'s rule).
        #[test]
        fn random_designs_time_alike_on_any_thread_count(seed in proptest::prelude::any::<u64>(), width in 1usize..48, depth in 1usize..12, threads in 2i32..17) {
            proptest::prop_assert_eq!(timing_bits(seed, width, depth, 1), timing_bits(seed, width, depth, threads));
        }
    }

    const LIB_LATCH: &str = include_str!("../tests/data/latch-loop.lib");

    /// in -> f1/D; gclk -> f1/CLK; f1/Q -> l1/D; clk -> l1/G, g1/A, f2/CLK; l1/Q -> g1/B, f2/D;
    /// g1/X = gclk; f2/Q -> out. Period 1 ns, propagated, io 0.2 ns.
    fn latch_loop() -> (Vec<Library>, Netlist, Sdc) {
        let libs = vec![Library::read(&crate::liberty_parse::parse(LIB_LATCH).unwrap()).unwrap()];
        let i = |k: usize, p: &str| Conn::Inst(k, p.into());
        let net = |n: &str, pins: Vec<Conn>| Net { name: n.into(), pins }.into();
        let netlist = Netlist {
            insts: vec![crate::netlist::inst("f1", "dff"), crate::netlist::inst("l1", "lat"), crate::netlist::inst("g1", "and2"), crate::netlist::inst("f2", "dff")],
            ports: vec![("clk".into(), PortDir::Input), ("in".into(), PortDir::Input), ("out".into(), PortDir::Output)],
            nets: vec![
                net("clk", vec![Conn::Port(0), i(1, "G"), i(2, "A"), i(3, "CLK")]),
                net("in", vec![Conn::Port(1), i(0, "D")]),
                net("q1", vec![i(0, "Q"), i(1, "D")]),
                net("lq", vec![i(1, "Q"), i(2, "B"), i(3, "D")]),
                net("gclk", vec![i(2, "X"), i(0, "CLK")]),
                net("out", vec![i(3, "Q"), Conn::Port(2)]),
            ],
        };
        let sdc = Sdc {
            clocks: vec![Clock::new("c", 1e-9, "clk", true)],
            input_delays: vec![PortDelay::uniform("in", 0.2e-9)],
            output_delays: vec![PortDelay::uniform("out", 0.2e-9)],
            path_delays: Vec::new(),
        };
        (libs, netlist, sdc)
    }

    /// Rules (`Levelize::searchThru`; `Search::findAllArrivals`): levelization leaves out latch
    /// D->Q, so a loop closed only by one levelizes; the latch output is postponed out of the pass
    /// and timed after it with its D->Q fanin, and its fanout again in the next pass. Every value
    /// is the reference's on this design (`instruments/sta/latch-loop`, `get_property
    /// arrival_{max,min}_{rise,fall}` and `slack_max`): the gated clock carries the latch's data
    /// path into f1/CLK (0.71 = 0.6 + 0.11), the latch borrows to a zero slack at its D.
    /// ⚠️ Levelization is witnessed (with D->Q levelized this design is refused); postponing the
    /// output out of the FIRST pass is not — timed early from its enable alone it is re-timed once
    /// its D changes, and the arrivals converge to the same values here.
    #[test]
    fn a_loop_through_a_latch_is_timed_by_latch_passes() {
        let (libs, netlist, sdc) = latch_loop();
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.topo_order().expect("a loop closed by a latch D->Q edge levelizes");
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        let ns = |x: f32| (x * 1e9 * 1e4).round() / 1e4;
        for (pin, want) in [
            ("f1/CLK", [0.71, 0.79, 0.10, 0.39]),
            ("f1/Q", [0.40, 0.45, 0.40, 0.45]),
            ("l1/D", [0.40, 0.45, 0.40, 0.45]),
            ("l1/G", [0.00, 0.50, 0.00, 0.50]),
            ("l1/Q", [0.60, 0.66, 0.25, 0.26]),
            ("g1/X", [0.71, 0.79, 0.10, 0.39]),
            ("f2/D", [0.60, 0.66, 0.25, 0.26]),
        ] {
            let got = [s.arrival_rf(v(pin), RISE, MAX), s.arrival_rf(v(pin), FALL, MAX), s.arrival_rf(v(pin), RISE, MIN), s.arrival_rf(v(pin), FALL, MIN)].map(ns);
            assert_eq!(got, want, "{pin}: arrival max rise/fall, min rise/fall");
        }
        assert_eq!(ns(s.slack_of(v("l1/D"), MAX, None)), 0.0, "the latch borrows to zero");
        assert_eq!(ns(s.slack_of(v("f2/D"), MAX, None)), 0.28);
    }

    /// Rules (`Latches::latchOutArrival`, `Sdc::exceptionFromStates`): a group path is neither
    /// false nor a path delay, so it never disables a latch's D -> Q, and a transparent latch's Q
    /// takes its states from the D pin and the enable's pin and clock: a group `-from` the latch
    /// enable (`all_registers -clock_pins` names it, as rsz's reg2reg does) is modelled on a design
    /// with latches and reaches the capture at f2/D; a multicycle path there is still refused
    /// (`latch_required` takes no multicycle).
    /// Witness: repair_timing_path_group2's in2reg and reg2reg counts and its latch D end, equal to
    /// the reference.
    #[test]
    fn a_group_path_is_modelled_on_a_design_with_latches() {
        let (libs, netlist, mut sdc) = latch_loop();
        let pd = |group: Option<&str>, false_path: bool| crate::sdc::PathDelay { from_pins: vec!["l1/G".into()], from_clock: false, to_pins: vec!["f2/D".into()], to_clock: false, min_max: MAX, ignore_clk_latency: false, break_path: false, delay: 0.0, false_path, multicycle: None, thrus: Vec::new(), group: group.map(String::from) };
        sdc.path_delays = vec![pd(Some("r2r"), false)];
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.constraints_modelled().expect("a group path on a latch design is modelled");
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let ends: Vec<String> = s.group_path_ends("r2r", MAX, usize::MAX, -1.0, 1.0).iter().map(|e| g.vname(e.vertex)).collect();
        assert_eq!(ends, ["f2/D"]);
        let mut sdc_mcp = sdc.clone();
        sdc_mcp.path_delays = vec![crate::sdc::PathDelay { multicycle: Some(crate::sdc::Multicycle { multiplier: 2, use_end_clk: true, all: true }), group: None, ..pd(None, false) }];
        let s = Search::in_graph_order(&g, &sdc_mcp);
        assert!(s.constraints_modelled().is_err_and(|e| e.contains("set_multicycle_path on a design with latches")));
    }

    /// Rule (`RequiredVisitor::visit`: path ends visited only `if (isEndpoint(vertex))`): under
    /// every exception modelled — false paths, a path delay to an internal pin (an endpoint by
    /// `recordPathDelayInternalTo`), a group path — a non-endpoint's path ends set no required, so
    /// visiting them at endpoints only changes nothing; and the endpoint's own visit does.
    #[test]
    fn path_ends_set_requireds_at_endpoints_only() {
        let (libs, netlist, sdc) = latch_loop();
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let pd = |from: &str, to: &str, mm: usize, false_path: bool, group: Option<&str>| crate::sdc::PathDelay { from_pins: vec![from.into()], from_clock: false, to_pins: vec![to.into()], to_clock: false, min_max: mm, ignore_clk_latency: true, break_path: false, delay: 1e-9, false_path, multicycle: None, thrus: Vec::new(), group: group.map(String::from) };
        let cases = [vec![], vec![pd("f1/CLK", "f2/D", MAX, true, None), pd("l1/G", "f1/D", MIN, true, None)], vec![pd("f1/CLK", "l1/Q", MIN, false, None)], vec![pd("l1/G", "f2/D", MAX, false, Some("g"))]];
        let mut ends_with_own = 0;
        for (k, pds) in cases.into_iter().enumerate() {
            let mut sdc = sdc.clone();
            sdc.path_delays = pds;
            let mut s = Search::in_graph_order(&g, &sdc);
            s.constraints_modelled().unwrap_or_else(|e| panic!("case {k}: {e}"));
            s.find_arrivals().unwrap();
            s.find_requireds().unwrap();
            for v in 0..g.vertices.len() {
                let init: Vec<f32> = s.paths[v].iter().map(|p| if p.tag.mm == MAX { INF } else { -INF }).collect();
                let mut req = init.clone();
                s.visit_path_ends(v, &mut req);
                if s.is_endpoint(v) {
                    ends_with_own += usize::from(req != init);
                } else {
                    assert_eq!(req, init, "case {k}: {} is no endpoint but its path ends set a required", g.vname(v));
                }
                let full = s.required_values(v);
                let have: Vec<f32> = s.paths[v].iter().map(|p| p.required).collect();
                assert_eq!(full, have, "case {k}: {} requireds are the visit's", g.vname(v));
            }
        }
        assert!(ends_with_own > 0, "the endpoints' own path ends set requireds");
    }

    /// Rules (`Latches::latchOutArrival` → `exceptionTo(any, data path, D, enable clock edge)`;
    /// `exceptionFromStates`; `thruTag`): a false path -to the latch's D disables D->Q, so Q keeps
    /// only its enable clock->Q arrival; Q's states start fresh from the D pin and the enable pin
    /// and clock, so a false path from the launch register to the next one THROUGH the latch does
    /// not survive it, and one -from the enable reaches the next register (both its max and its
    /// min ends). Every value is the reference's (pinned OpenSTA, `instruments/sta/latch-uncertainty`
    /// `false-path.tcl`, cases to_d, through, from_g).
    #[test]
    fn a_false_path_beside_a_latch_is_applied_as_the_reference_applies_it() {
        let (libs, netlist, sdc) = latch_loop();
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        let ns = |x: f32| if x.abs() > 1e20 { f32::INFINITY } else { (x * 1e9 * 1e4).round() / 1e4 };
        // `set_false_path` of neither `-setup` nor `-hold`: one per min/max, as `load` makes it.
        let fp = |from: &[&str], to: &[&str]| -> Vec<crate::sdc::PathDelay> {
            [MIN, MAX].map(|mm| crate::sdc::PathDelay { from_pins: from.iter().map(|p| p.to_string()).collect(), from_clock: false, to_pins: to.iter().map(|p| p.to_string()).collect(), to_clock: false, min_max: mm, ignore_clk_latency: false, break_path: false, delay: 0.0, false_path: true, multicycle: None, thrus: Vec::new(), group: None }).into()
        };
        let inf = f32::INFINITY;
        // (case, l1/Q max rise/fall, f1/CLK max rise/fall, slack max/min at l1/D, f2/D, f1/D)
        type Case = (&'static str, Vec<crate::sdc::PathDelay>, [f32; 2], [f32; 2], [[f32; 2]; 3]);
        let cases: [Case; 4] = [
            ("none", vec![], [0.60, 0.66], [0.71, 0.79], [[0.0, 0.89], [0.28, 0.23], [0.84, 0.07]]),
            ("to_d", fp(&[], &["l1/D"]), [0.25, 0.26], [0.36, 0.62], [[inf, inf], [0.68, 0.23], [0.84, 0.07]]),
            ("through", fp(&["f1/CLK"], &["f2/D"]), [0.60, 0.66], [0.71, 0.79], [[0.0, 0.89], [0.28, 0.23], [0.84, 0.07]]),
            ("from_g", fp(&["l1/G"], &["f2/D"]), [0.60, 0.66], [0.71, 0.79], [[0.0, 0.89], [inf, inf], [0.84, 0.07]]),
        ];
        for (case, pds, l1q, f1clk, slacks) in cases {
            let mut sdc = sdc.clone();
            sdc.path_delays = pds;
            let mut s = Search::in_graph_order(&g, &sdc);
            s.constraints_modelled().unwrap_or_else(|e| panic!("{case}: {e}"));
            s.find_arrivals().unwrap();
            s.find_requireds().unwrap();
            let max_rf = |p: &str| [s.arrival_rf(v(p), RISE, MAX), s.arrival_rf(v(p), FALL, MAX)].map(ns);
            assert_eq!(max_rf("l1/Q"), l1q, "{case}: l1/Q");
            assert_eq!(max_rf("f1/CLK"), f1clk, "{case}: f1/CLK");
            for (pin, want) in ["l1/D", "f2/D", "f1/D"].iter().zip(slacks) {
                let got = [ns(s.slack_of(v(pin), MAX, None)), ns(s.slack_of(v(pin), MIN, None))];
                assert_eq!(got, want, "{case}: {pin} slack max/min");
            }
        }
    }

    /// The name lookup the constraint check makes equals a scan in vertex order for every name,
    /// a bidirect port's included (its two vertices share the name; the scan finds the first).
    #[test]
    fn a_pin_is_found_by_name_as_a_scan_finds_it() {
        let libs = vec![Library::read(&crate::liberty_parse::parse(LIB_LATCH).unwrap()).unwrap()];
        let netlist = Netlist {
            insts: vec![crate::netlist::inst("f1", "dff")],
            ports: vec![("clk".into(), PortDir::Input), ("io".into(), PortDir::Inout)],
            nets: vec![Net { name: "clk".into(), pins: vec![Conn::Port(0), Conn::Inst(0, "CLK".into())] }.into(), Net { name: "io".into(), pins: vec![Conn::Port(1), Conn::Inst(0, "D".into())] }.into(), Net { name: "q".into(), pins: vec![Conn::Inst(0, "Q".into())] }.into()],
        };
        let g = Graph::build(&libs, &netlist).unwrap();
        let sdc = Sdc { clocks: Vec::new(), input_delays: Vec::new(), output_delays: Vec::new(), path_delays: Vec::new() };
        let s = Search::in_graph_order(&g, &sdc);
        assert!((0..g.vertices.len()).any(|v| g.vertices_named(v).count() == 2), "the fixture has a bidirect pin");
        for v in 0..g.vertices.len() {
            let name = g.vname(v);
            assert_eq!(s.vertex_named(&name), (0..g.vertices.len()).position(|x| g.vname(x) == name), "{name}");
        }
        assert_eq!(s.vertex_named("nope"), None);
    }

    /// Rule (`Latches::latchRequired` / `latchBorrowInfo`): a latch's enable arrives at (the
    /// latch-setup cycle's required + `open_uncertainty`) + its network delay + the open CRPR,
    /// `open_uncertainty` being `checkClkUncertainty(data edge, enable edge, enable path,
    /// latchSetup)` — the setup uncertainty, negated. It moves the required time with no borrow (ln
    /// at 0.1), the borrow (ln at 0.3), and — the borrow capped at the pulse width — the adjusted
    /// data arrival, so the latch's Q (l1: 0.66 -> 0.56 -> 0.36). Every value is the reference's
    /// (pinned OpenSTA, `instruments/sta/latch-uncertainty`, `get_property arrival_*` / `slack_*`),
    /// with the latch-loop design plus a negative latch `ln` between two registers.
    #[test]
    fn a_latch_check_takes_the_open_edge_uncertainty() {
        let libs = vec![Library::read(&crate::liberty_parse::parse(include_str!("../tests/data/latch-uncertainty.lib")).unwrap()).unwrap()];
        let i = |k: usize, p: &str| Conn::Inst(k, p.into());
        let net = |n: &str, pins: Vec<Conn>| Net { name: n.into(), pins }.into();
        let netlist = Netlist {
            insts: ["f1 dff", "l1 lat", "g1 and2", "f2 dff", "f3 dff", "ln latn", "f4 dff"].iter().map(|x| { let (a, b) = x.split_once(' ').unwrap(); crate::netlist::inst(a, b) }).collect(),
            ports: vec![("clk".into(), PortDir::Input), ("in".into(), PortDir::Input), ("out".into(), PortDir::Output), ("out2".into(), PortDir::Output)],
            nets: vec![
                net("clk", vec![Conn::Port(0), i(1, "G"), i(2, "A"), i(3, "CLK"), i(4, "CLK"), i(5, "G"), i(6, "CLK")]),
                net("in", vec![Conn::Port(1), i(0, "D"), i(4, "D")]),
                net("q1", vec![i(0, "Q"), i(1, "D")]),
                net("lq", vec![i(1, "Q"), i(2, "B"), i(3, "D")]),
                net("gclk", vec![i(2, "X"), i(0, "CLK")]),
                net("out", vec![i(3, "Q"), Conn::Port(2)]),
                net("q3", vec![i(4, "Q"), i(5, "D")]),
                net("nq", vec![i(5, "Q"), i(6, "D")]),
                net("out2", vec![i(6, "Q"), Conn::Port(3)]),
            ],
        };
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        let ns = |x: f32| (x * 1e9 * 1e4).round() / 1e4;
        // (setup U, hold H): l1/Q, ln/Q max rise/fall; slack max/min at l1/D, f2/D, ln/D, f4/D.
        type Want = ([f32; 2], [f32; 2], [[f32; 2]; 4]);
        let cases: [(f32, f32, Want); 4] = [
            (0.0, 0.02, ([0.60, 0.66], [0.75, 0.76], [[0.0, 0.87], [0.28, 0.21], [0.15, 0.27], [0.18, 0.71]])),
            (0.1, 0.02, ([0.56, 0.56], [0.75, 0.76], [[-0.1, 0.87], [0.28, 0.21], [0.05, 0.27], [0.08, 0.71]])),
            (0.3, 0.02, ([0.36, 0.36], [0.75, 0.76], [[-0.3, 0.87], [0.28, 0.21], [0.0, 0.27], [-0.12, 0.71]])),
            (0.1, 0.1, ([0.56, 0.56], [0.75, 0.76], [[-0.1, 0.79], [0.28, 0.13], [0.05, 0.19], [0.08, 0.63]])),
        ];
        for (u, h, (l1q, lnq, slacks)) in cases {
            let mut clock = Clock::new("c", 1e-9, "clk", true);
            clock.uncertainty = [Some(h * 1e-9), Some(u * 1e-9)];
            let sdc = Sdc {
                clocks: vec![clock],
                input_delays: vec![PortDelay::uniform("in", 0.2e-9)],
                output_delays: vec![PortDelay::uniform("out", 0.2e-9), PortDelay::uniform("out2", 0.2e-9)],
                path_delays: Vec::new(),
            };
            let mut s = Search::in_graph_order(&g, &sdc);
            s.constraints_modelled().expect("clock uncertainty on a latch design is modelled");
            s.find_arrivals().unwrap();
            s.find_requireds().unwrap();
            let max_rf = |p: &str| [s.arrival_rf(v(p), RISE, MAX), s.arrival_rf(v(p), FALL, MAX)].map(ns);
            assert_eq!(max_rf("l1/Q"), l1q, "U={u}: l1/Q (capped borrow)");
            assert_eq!(max_rf("ln/Q"), lnq, "U={u}: ln/Q");
            for (pin, want) in ["l1/D", "f2/D", "ln/D", "f4/D"].iter().zip(slacks) {
                let got = [ns(s.slack_of(v(pin), MAX, None)), ns(s.slack_of(v(pin), MIN, None))];
                assert_eq!(got, want, "U={u} H={h}: {pin} slack max/min");
            }
        }
    }

    /// A register reset asynchronously: `RESET_B` with a rising recovery check and the clear arc on
    /// to Q, reset from an input, Q to an output.
    const LIB_RST: &str = r#"library (r) {
      time_unit : "1ns"; capacitive_load_unit (1, pf);
      cell (buf) {
        pin (A) { direction : input; capacitance : 0.001; }
        pin (X) { direction : output; function : "A";
          timing () { related_pin : "A"; timing_sense : positive_unate;
            cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
            cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } } }
      }
      cell (dffr) {
        ff (IQ, IQN) { clocked_on : "CLK"; next_state : "D"; clear : "!RESET_B"; }
        pin (CLK) { direction : input; capacitance : 0.001; clock : true; }
        pin (D) { direction : input; capacitance : 0.001; }
        pin (RESET_B) { direction : input; capacitance : 0.001;
          timing () { related_pin : "CLK"; timing_type : recovery_rising; rise_constraint (scalar) { values ("0.11"); } } }
        pin (Q) { direction : output; function : "IQ";
          timing () { related_pin : "CLK"; timing_type : rising_edge;
            cell_rise (scalar) { values ("0.3"); } rise_transition (scalar) { values ("0.1"); }
            cell_fall (scalar) { values ("0.35"); } fall_transition (scalar) { values ("0.1"); } }
          timing () { related_pin : "RESET_B"; timing_sense : positive_unate; timing_type : clear;
            cell_fall (scalar) { values ("0.25"); } fall_transition (scalar) { values ("0.1"); } } }
      }
    }"#;

    /// Rules: a recovery check is a path end as a setup check is (`visitCheckEnd`; setup's cycle
    /// accounting, `setSetupAccting`). RESET_B has NO searched fanout — its clear arc to Q is
    /// disabled by default (`SearchPred0::searchThru`, `preset_clr_arcs_enabled` false) — so its
    /// slack is its recovery end's alone. RESET_B: clock 1 ns + 0.1 ns tree − 0.11 recovery − 0.2
    /// input delay.
    #[test]
    fn a_recovery_check_ends_a_path_and_counts_by_its_own_end() {
        let libs = vec![Library::read(&crate::liberty_parse::parse(LIB_RST).unwrap()).unwrap()];
        let i = |k: usize, p: &str| Conn::Inst(k, p.into());
        let net = |n: &str, pins: Vec<Conn>| Net { name: n.into(), pins }.into();
        let netlist = Netlist {
            insts: vec![crate::netlist::inst("b1", "buf"), crate::netlist::inst("f1", "dffr")],
            ports: vec![("clk".into(), PortDir::Input), ("rst".into(), PortDir::Input), ("out".into(), PortDir::Output)],
            nets: vec![
                net("clk", vec![i(0, "A"), Conn::Port(0)]),
                net("cb", vec![i(0, "X"), i(1, "CLK")]),
                net("rst", vec![i(1, "RESET_B"), Conn::Port(1)]),
                net("out", vec![i(1, "Q"), Conn::Port(2)]),
            ],
        };
        let sdc = Sdc {
            clocks: vec![Clock::new("c", 1e-9, "clk", true)],
            input_delays: vec![PortDelay::uniform("rst", 0.2e-9)],
            output_delays: vec![PortDelay::uniform("out", 0.2e-9)],
            path_delays: Vec::new(),
        };
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let rb = (0..g.vertices.len()).position(|x| g.vname(x) == "f1/RESET_B").unwrap();
        assert!(s.is_endpoint(rb) && !s.has_fanout(rb));
        let own = s.wns_slack(rb, true);
        assert!((own - 0.79e-9).abs() < 1e-15, "recovery slack {own}");
        assert_eq!(s.vertex_slack(rb), own, "no clear-arc end downstream");
    }

    /// Rule: a register's preset/clear arc is not searched by default (`SearchPred0::searchThru`:
    /// `role == regSetClr && !presetClrArcsEnabled()`), so a late reset never reaches Q. Q falls
    /// at the clock's 0.1 ns tree + 0.35 clock-to-Q only; through the clear arc it would be the
    /// 0.6 ns input delay + 0.25 = 0.85 ns.
    #[test]
    fn a_clear_arc_is_not_searched_by_default() {
        let libs = vec![Library::read(&crate::liberty_parse::parse(LIB_RST).unwrap()).unwrap()];
        let i = |k: usize, p: &str| Conn::Inst(k, p.into());
        let net = |n: &str, pins: Vec<Conn>| Net { name: n.into(), pins }.into();
        let netlist = Netlist {
            insts: vec![crate::netlist::inst("b1", "buf"), crate::netlist::inst("f1", "dffr")],
            ports: vec![("clk".into(), PortDir::Input), ("rst".into(), PortDir::Input), ("out".into(), PortDir::Output)],
            nets: vec![
                net("clk", vec![i(0, "A"), Conn::Port(0)]),
                net("cb", vec![i(0, "X"), i(1, "CLK")]),
                net("rst", vec![i(1, "RESET_B"), Conn::Port(1)]),
                net("out", vec![i(1, "Q"), Conn::Port(2)]),
            ],
        };
        let sdc = Sdc {
            clocks: vec![Clock::new("c", 1e-9, "clk", true)],
            input_delays: vec![PortDelay::uniform("rst", 0.6e-9)],
            output_delays: vec![PortDelay::uniform("out", 0.2e-9)],
            path_delays: Vec::new(),
        };
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let q = (0..g.vertices.len()).position(|x| g.vname(x) == "f1/Q").unwrap();
        let falls: Vec<f32> = s.paths[q].iter().filter(|p| p.tag.mm == MAX && p.tag.rf == 1).map(|p| p.arrival).collect();
        assert_eq!(falls.len(), 1, "one max fall path at Q, the clock's: {falls:?}");
        assert!((falls[0] - 0.45e-9).abs() < 1e-15, "Q fall {}", falls[0]);
    }

    /// Rule: the delay calculation skips a register's preset/clear arc too (`DcalcPred::searchThru`,
    /// the same `presetClrArcsEnabled` test), so its slew never reaches Q: with the clear arc's
    /// fall transition at 0.4 ns, Q's max fall slew stays clock-to-Q's 0.1 ns.
    #[test]
    fn a_clear_arcs_slew_does_not_reach_its_output() {
        let lib = LIB_RST.replacen(
            r#"cell_fall (scalar) { values ("0.25"); } fall_transition (scalar) { values ("0.1"); }"#,
            r#"cell_fall (scalar) { values ("0.25"); } fall_transition (scalar) { values ("0.4"); }"#,
            1,
        );
        assert_ne!(lib, LIB_RST);
        let libs = vec![Library::read(&crate::liberty_parse::parse(&lib).unwrap()).unwrap()];
        let i = |k: usize, p: &str| Conn::Inst(k, p.into());
        let net = |n: &str, pins: Vec<Conn>| Net { name: n.into(), pins }.into();
        let netlist = Netlist {
            insts: vec![crate::netlist::inst("b1", "buf"), crate::netlist::inst("f1", "dffr")],
            ports: vec![("clk".into(), PortDir::Input), ("rst".into(), PortDir::Input), ("out".into(), PortDir::Output)],
            nets: vec![
                net("clk", vec![i(0, "A"), Conn::Port(0)]),
                net("cb", vec![i(0, "X"), i(1, "CLK")]),
                net("rst", vec![i(1, "RESET_B"), Conn::Port(1)]),
                net("out", vec![i(1, "Q"), Conn::Port(2)]),
            ],
        };
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let q = (0..g.vertices.len()).position(|x| g.vname(x) == "f1/Q").unwrap();
        assert_eq!(g.slew[q][FALL][MAX], 0.1e-9, "Q fall slew is clock-to-Q's");
    }

    /// Rule: a clock tag entering a register clock pin over
    /// an arc with equal min/max delay takes the DRIVING path as its CRPR clock path, and the
    /// launched data tag keeps it — the clock buffer's output, not the flop's clock pin.
    #[test]
    fn launched_data_tags_carry_the_clock_nets_driver_as_crpr_path() {
        timed(|s, v| {
            let ck = path(s, v("f1/CLK"), RISE, true);
            assert_eq!(ck.tag.crpr.map(|c| c.vertex), Some(v("b1/X")));
            let q = path(s, v("f1/Q"), RISE, false);
            assert_eq!(q.tag.crpr.map(|c| c.vertex), Some(v("b1/X")));
            assert_eq!(q.tag.clk_edge, Some(RISE));
        });
    }

    /// Rule (`StaState::crprActive` = on-chip variation AND `crprEnabled`; `clkInfoWithCrprClkPath`
    /// and `thruClkInfo` set a CRPR clock path only while it is active): with CRPR disabled
    /// (`sta::set_crpr_enabled 0`, which `repair_timing -skip_crpr` does for the repair) neither
    /// the clock tag nor the launched data tag carries one, on a propagated clock too.
    #[test]
    fn crpr_disabled_puts_no_crpr_path_on_any_tag() {
        let (libs, netlist, sdc) = design();
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        g.sdc.crpr_disabled = true;
        let mut s = Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        assert!(sdc.clocks[0].propagated, "the fixture's clock is propagated");
        assert_eq!(path(&s, v("f1/CLK"), RISE, true).tag.crpr, None);
        assert_eq!(path(&s, v("f1/Q"), RISE, false).tag.crpr, None);
        assert!(s.paths.iter().flatten().all(|p| p.tag.crpr.is_none()), "no tag anywhere");
    }

    /// Rule: `ClkInfo` keeps a CRPR clock path only for a PROPAGATED clock
    /// (`crpr_clk_path_(is_propagated ? crpr_clk_path : nullptr)`) — under an ideal clock neither
    /// the clock tag nor the launched data tag carries one, so every register's launch shares a
    /// tag (one merged arrival, one fuzzy change test, where per-register tags left ~1 fs drift).
    #[test]
    fn an_ideal_clock_carries_no_crpr_path() {
        timed_with(
            |sdc| sdc.clocks[0].propagated = false,
            |s, v| {
                assert_eq!(path(s, v("f1/CLK"), RISE, true).tag.crpr, None);
                assert_eq!(path(s, v("f1/Q"), RISE, false).tag.crpr, None);
            },
        );
    }

    /// Rule (`Search::thruTag` is the tag data propagation itself takes): through every
    /// combinational or wire arc out of a data path, the tag `thru_tag` gives is the one the arrival
    /// search built, and the path at the far vertex is found by it (`Path::vertexPath`).
    #[test]
    fn thru_tag_is_the_propagated_data_tag() {
        timed(|s, _| {
            let mut checked = 0;
            for v in 0..s.paths.len() {
                for from in s.paths[v].iter().filter(|p| !p.tag.is_clock) {
                    for &e in &s.graph.out_edges[v] {
                        if !matches!(s.role(e), None | Some(Role::Combinational)) {
                            continue;
                        }
                        for (arc, to_rf) in s.edge_arcs_from(e, from.tag.rf) {
                            let Some((tag, _, _)) = s.visit_from_path(v, from, e, &ArcRef { index: arc, to_rf }) else { continue };
                            assert_eq!(s.thru_tag(&from.tag, e, to_rf), Some(tag));
                            assert!(s.vertex_path(s.graph.edges[e].to, &tag).is_some());
                            checked += 1;
                        }
                    }
                }
            }
            assert!(checked > 0);
        });
    }

    /// Rule: a CLOCK tag through `thru_tag` comes out a data tag on the same clock edge — not the
    /// clock path's own tag, so no clock-network path is found by it.
    #[test]
    fn thru_tag_of_a_clock_tag_is_data() {
        timed(|s, v| {
            let ck = path(s, v("b1/A"), RISE, true);
            let e = s.graph.out_edges[v("b1/A")][0];
            let t = s.thru_tag(&ck.tag, e, RISE).unwrap();
            assert!(!t.is_clock && t.clk_edge == ck.tag.clk_edge);
            assert!(s.vertex_path(v("b1/X"), &t).is_none());
        });
    }

    /// Arrivals are float sums along the path: clock edge + buffer + clock-to-Q; an input's is
    /// the rise edge + its delay.
    #[test]
    fn arrivals_are_float_sums() {
        timed(|s, v| {
            let b = 0.1f32 * 1e-9;
            assert_eq!(path(s, v("f1/CLK"), RISE, true).arrival, 0.0 + b);
            assert_eq!(path(s, v("f1/Q"), RISE, false).arrival, (0.0 + b) + 0.3f32 * 1e-9);
            assert_eq!(path(s, v("f1/D"), FALL, false).arrival, 0.0 + 0.2e-9f32);
        });
    }

    /// Rules (clkPathArrival, targetClkDelay): an IDEAL clock launches its registers at the edge
    /// and captures them with no network latency — the clock buffer's 0.1 ns counts for neither.
    #[test]
    fn an_ideal_clock_launches_and_captures_at_its_edge() {
        let (libs, netlist, mut sdc) = design();
        sdc.clocks[0].propagated = false;
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        assert_eq!(path(&s, v("f1/Q"), RISE, false).arrival, 0.0 + 0.3f32 * 1e-9, "launched at the edge");
        let d = path(&s, v("f2/D"), RISE, false);
        assert_eq!(d.required, (0.0 + 1e-9f32) - 0.05e-9, "captured at the edge, less the setup");
    }

    /// Rule (`TimingArc::model`, `LibertyReader::makeRetainTableModels`): the min analysis times an
    /// arc with its `retaining_*` table when the group states one, its slew from `retain_*_slew`,
    /// else the arc's own transition table; the max analysis never does; a transition with no
    /// retaining table keeps its own.
    #[test]
    fn the_min_analysis_takes_an_arcs_retaining_delay() {
        let q0 = LIB.find("pin (Q) {").unwrap();
        let own = r#"cell_rise (scalar) { values ("0.3"); } rise_transition (scalar) { values ("0.1"); } cell_fall (scalar) { values ("0.35"); } fall_transition (scalar) { values ("0.1"); }"#;
        let times = |retain: &str| {
            let lib = format!("{}pin (Q) {{ direction : output; function : \"IQ\"; timing () {{ related_pin : \"CLK\"; timing_type : rising_edge; {own} {retain} }} }} }} }}", &LIB[..q0]);
            let libs = vec![Library::read(&crate::liberty_parse::parse(&lib).unwrap()).unwrap()];
            let (_, netlist, mut sdc) = design();
            sdc.clocks[0].propagated = false;
            let mut g = Graph::build(&libs, &netlist).unwrap();
            g.find_delays(&HashMap::new(), None).unwrap();
            let mut s = Search::in_graph_order(&g, &sdc);
            s.find_arrivals().unwrap();
            let q = (0..g.vertices.len()).position(|x| g.vname(x) == "f1/Q").unwrap();
            let arr = |rf, mm| s.paths[q].iter().find(|p| p.tag.rf == rf && p.tag.mm == mm).unwrap().arrival * 1e9;
            [arr(RISE, MAX), arr(RISE, MIN), arr(FALL, MIN), g.slew[q][RISE][MAX] * 1e9, g.slew[q][RISE][MIN] * 1e9]
        };
        let eq = |got: [f32; 5], want: [f32; 5]| assert!(got.iter().zip(want).all(|(a, b)| (a - b).abs() < 1e-5), "{got:?}, want {want:?}");
        eq(times(""), [0.3, 0.3, 0.35, 0.1, 0.1]);
        eq(times(r#"retaining_rise (scalar) { values ("0.2"); }"#), [0.3, 0.2, 0.35, 0.1, 0.1]);
        eq(times(r#"retaining_rise (scalar) { values ("0.2"); } retain_rise_slew (scalar) { values ("0.04"); } retaining_fall (scalar) { values ("0.25"); }"#), [0.3, 0.2, 0.25, 0.1, 0.04]);
        // a retaining slew alone states no retaining model
        eq(times(r#"retain_rise_slew (scalar) { values ("0.04"); }"#), [0.3, 0.3, 0.35, 0.1, 0.1]);
    }

    /// Rule (`VisitPathEnds::checkEdgeEnabled`, `Sim::isDisabledCond`): with W tied 1 the checks
    /// under `!W` are not made, setup and hold alike, whether read as the requireds or listed as
    /// ends; with W tied 0 or free they are. With every check of the pin off there is no required.
    #[test]
    fn a_check_whose_condition_the_constants_make_false_is_not_made() {
        let group = |kind: &str, when: &str, ns: f32| {
            format!("timing () {{ related_pin : \"CLK\"; timing_type : {kind}; when : \"{when}\"; rise_constraint (scalar) {{ values (\"{ns}\"); }} fall_constraint (scalar) {{ values (\"{ns}\"); }} }}")
        };
        let d0 = LIB.find("pin (D) {").unwrap();
        let q0 = LIB.find("pin (Q) {").unwrap();
        // (setup required, hold required, the ends listed) of f2/D
        let times = |groups: &str, w: Option<bool>| {
            let lib = format!("{}pin (W) {{ direction : input; capacitance : 0.001; }} pin (D) {{ direction : input; capacitance : 0.001; {groups} }} {}", &LIB[..d0], &LIB[q0..]);
            let libs = vec![Library::read(&crate::liberty_parse::parse(&lib).unwrap()).unwrap()];
            let (_, mut netlist, mut sdc) = design();
            sdc.clocks[0].propagated = false;
            netlist.ports.push(("w".into(), PortDir::Input));
            netlist.nets.push(Net { name: "w".into(), pins: vec![Conn::Inst(2, "W".into()), Conn::Port(3)] }.into());
            let mut g = Graph::build(&libs, &netlist).unwrap();
            if let Some(w) = w {
                g.sdc.constants.insert("f2/W".into(), w);
                g.sdc.constants.insert("w".into(), w);
            }
            g.find_delays(&HashMap::new(), None).unwrap();
            let mut s = Search::in_graph_order(&g, &sdc);
            s.find_arrivals().unwrap();
            s.find_requireds().unwrap();
            let d = (0..g.vertices.len()).position(|x| g.vname(x) == "f2/D").unwrap();
            (s.required_rf(d, RISE, MAX) * 1e9, s.required_rf(d, RISE, MIN) * 1e9, s.check_ends(d).len())
        };
        let near = |got: f32, want: f32, what: &str| assert!((got - want).abs() < 1e-4, "{what}: {got}, want {want}");
        let both = group("setup_rising", "W", 0.05) + &group("setup_rising", "!W", 500.0) + &group("hold_rising", "W", 0.02) + &group("hold_rising", "!W", 500.0);
        let tied = times(&both, Some(true));
        near(tied.0, 0.95, "W = 1 setup");
        near(tied.1, 0.02, "W = 1 hold");
        assert_eq!(tied.2, 4, "an end per transition, setup and hold");
        for w in [Some(false), None] {
            let t = times(&both, w);
            near(t.0, -499.0, "setup");
            near(t.1, 500.0, "hold");
            assert_eq!(t.2, if w.is_none() { 8 } else { 4 });
        }
        let off = times(&(group("setup_rising", "!W", 500.0) + &group("hold_rising", "!W", 500.0)), Some(true));
        assert_eq!(off.2, 0);
        assert!(off.0 > 1e20 && off.1 < -1e20, "no check made: {} {}", off.0, off.1);
    }

    /// Rule (`PathVisitor::visitFromPath`, `PathEndCheck::requiredTimeNoCrpr`,
    /// `LibertyPort::clkTreeDelay`): on an ideal clock a macro's own clock-tree delay comes out of
    /// its clock-to-Q (the tree of the path's analysis) and of the required time of its checks (the
    /// tree of the CAPTURE path's analysis: early for setup, late for hold). It is read at the slew
    /// that reaches the clock pin (here the tables are 0.02 or 0.03 ns plus the slew). A propagated
    /// clock, or a cell not marked `is_macro_cell`, keeps the library's times.
    #[test]
    fn an_ideal_clock_takes_a_macros_own_clock_tree_out() {
        let tree = |kind: &str, ns: f32| {
            let t = format!("index_1 (\"0, 1\"); values (\"{ns}, {}\");", ns + 1.0);
            format!("timing () {{ timing_type : {kind}_clock_tree_path; timing_sense : positive_unate; cell_rise (s) {{ {t} }} cell_fall (s) {{ {t} }} }}")
        };
        let i = LIB.find("cell (dff)").unwrap();
        let (head, dff) = LIB.split_at(i);
        let ck = dff.find("pin (CLK) {").unwrap() + "pin (CLK) {".len();
        let lib = |macro_attr: &str| {
            let head = head.replacen("library (t) {", "library (t) { lu_table_template (s) { variable_1 : input_net_transition; index_1 (\"0, 1\"); }", 1);
            let dff = format!("{} {} {} {}", &dff[..ck], tree("min", 0.02), tree("max", 0.03), &dff[ck..]);
            format!("{head}{}", dff.replacen("cell (dff) {", &format!("cell (dff) {{ {macro_attr}"), 1))
        };
        let times = |lib: &str, propagated: bool| {
            let (_, netlist, mut sdc) = design();
            let libs = vec![Library::read(&crate::liberty_parse::parse(lib).unwrap()).unwrap()];
            sdc.clocks[0].propagated = propagated;
            let mut g = Graph::build(&libs, &netlist).unwrap();
            g.find_delays(&HashMap::new(), None).unwrap();
            let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
            let slew = g.slew[v("f1/CLK")][RISE][MAX] * 1e9;
            let slew2 = g.slew[v("f2/CLK")][RISE][MIN] * 1e9;
            let mut s = Search::in_graph_order(&g, &sdc);
            s.find_arrivals().unwrap();
            s.find_requireds().unwrap();
            let ns = |x: f32| x * 1e9;
            let hold = *s.paths[v("f2/D")].iter().find(|p| p.tag.rf == RISE && p.tag.mm == MIN && !p.tag.is_clock).unwrap();
            (ns(path(&s, v("f1/Q"), RISE, false).arrival), ns(path(&s, v("f2/D"), RISE, false).required), ns(hold.required), slew, slew2)
        };
        let near = |got: f32, want: f32, what: &str| assert!((got - want).abs() < 1e-5, "{what}: {got}, want {want}");
        let plain = times(LIB, false);
        let m = times(&lib("is_macro_cell : true;"), false);
        assert!(m.3 > 0.0 && m.4 > 0.0, "the clock buffers give the pin a slew of its own: {} {}", m.3, m.4);
        near(m.0, plain.0 - (0.03 + m.3), "clock-to-Q");
        near(m.1, plain.1 - (0.02 + m.4), "setup required");
        near(m.2, plain.2 - (0.03 + m.4), "hold required");
        let unmarked = times(&lib(""), false);
        assert_eq!((unmarked.0, unmarked.1, unmarked.2), (plain.0, plain.1, plain.2), "not a macro");
        let (p, q) = (times(LIB, true), times(&lib("is_macro_cell : true;"), true));
        assert_eq!((p.0, p.1, p.2), (q.0, q.1, q.2), "a propagated clock");
    }

    /// Rule (`thruClkInfo` → `ClkInfo::latency`; `clkPathArrival`; `checkTgtClkDelay`): an ideal
    /// clock's network latency set on a register's clock pin rides on the clock path from that
    /// pin — the register launches at edge + ITS latency, a check captures at edge + the CAPTURING
    /// register's latency — and data paths that differ only in it still merge (`Tag::matchCmp`).
    #[test]
    fn an_ideal_clock_takes_each_register_pin_latency() {
        let (libs, netlist, mut sdc) = design();
        sdc.clocks[0].propagated = false;
        let lat = |pin: &str, d: f32| crate::sdc::PinLatency { pin: pin.into(), specific: true, delay: [[Some(d); 2]; 2] };
        sdc.clocks[0].pin_latencies = vec![lat("f1/CLK", 0.2e-9), lat("f2/CLK", 0.07e-9)];
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        let q = path(&s, v("f1/Q"), RISE, false);
        assert_eq!(q.arrival, (0.0 + 0.0) + 0.2e-9f32 + 0.3f32 * 1e-9, "launched at the edge + f1's latency");
        assert_eq!(q.tag.latency, 0.2e-9f32.to_bits());
        let d = path(&s, v("f2/D"), RISE, false);
        assert_eq!(d.required, ((0.0 + 0.07e-9f32) + 1e-9) - (0.05e-9 + 0.0), "captured at the edge + f2's latency, less the setup");
        // a pin given no latency for this clock: none
        assert_eq!(sdc.clocks[0].pin_latency("f3/CLK", RISE, MAX), None);
    }

    /// Rule (`ArrivalVisitor::seedArrivals`: `isRegClk() && !hasClkTag()` → `makeUnclkedPaths(…,
    /// is_segment_start = true)`; `visitFromPath`: `clk_edge == nullptr && isSegmentStart()` crosses
    /// clock-to-Q): with no clock, each register clock pin seeds an unclocked segment start at 0
    /// and launches an unclocked path at its clock-to-Q delay — no required, so no slack.
    #[test]
    fn an_unclocked_register_launches_from_a_segment_start() {
        let (libs, netlist, mut sdc) = design();
        sdc.clocks.clear();
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.constraints_modelled().unwrap();
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        let ck: Vec<&Path> = s.paths[v("f1/CLK")].iter().filter(|p| p.tag.segment_start).collect();
        assert_eq!(ck.len(), 4, "a segment start per transition and min/max");
        assert!(ck.iter().all(|p| p.arrival == 0.0 && p.tag.clk_edge.is_none()));
        let q = s.paths[v("f1/Q")].iter().find(|p| p.tag.mm == MAX && p.tag.rf == RISE).expect("launched");
        let prev = q.prev.expect("from the clock pin");
        assert_eq!((prev.vertex, prev.tag.segment_start, q.tag.segment_start, q.tag.clk_edge), (v("f1/CLK"), true, false, None));
        assert_eq!(q.arrival, 0.0 + g.delay[prev.edge][prev.arc][MAX]);
    }

    #[test]
    fn a_comb_logic_cone_stops_at_registers() {
        // `SearchPredCombLogic`: a cell arc is searched through, a register's clock-to-Q is not,
        // and neither is a timing check.
        timed(|s, v| {
            let edge = |a: &str, b: &str| (0..s.graph.edges.len()).find(|&e| s.graph.edges[e].from == v(a) && s.graph.edges[e].to == v(b)).unwrap();
            assert!(s.comb_logic_thru(edge("b1/A", "b1/X")));
            assert!(s.search_thru(edge("f1/CLK", "f1/Q")), "the arrival search goes through it");
            assert!(!s.comb_logic_thru(edge("f1/CLK", "f1/Q")));
            assert!(!s.comb_logic_thru(edge("f1/CLK", "f1/D")));
            assert!(s.is_reg_output(v("f1/Q")) && !s.is_reg_output(v("b1/X")) && !s.is_reg_output(v("out")));
        });
    }

    #[test]
    fn the_worst_slack_path_expands_back_to_the_clock_source() {
        // `vertexWorstSlackPath` + `PathExpanded::size`: f2/D's worst path is f1/Q's launch, which
        // runs back through f1/CLK, b1/X, b1/A to the clock port — six paths.
        timed(|s, v| {
            let p = s.worst_slack_path(v("f2/D"), MAX).expect("constrained");
            let slack = p.required - p.arrival;
            assert!(s.paths[v("f2/D")].iter().filter(|q| q.tag.mm == MAX).all(|q| q.required - q.arrival >= slack));
            assert_eq!(s.expanded_size(p), 6);
            let (pv, _) = s.prev_path(p).unwrap();
            assert_eq!(pv, v("f1/Q"));
        });
        // No required time (no output delay): no worst-slack path, as for an unconstrained end.
        timed_with(|sdc| sdc.output_delays.clear(), |s, v| assert!(s.worst_slack_path(v("out"), MAX).is_none()));
    }

    #[test]
    fn per_transition_arrival_and_required_take_the_worst_of_their_paths() {
        timed(|s, v| {
            let d = v("f2/D");
            for rf in [RISE, FALL] {
                let of = |f: fn(&Path) -> f32| s.paths[d].iter().filter(|p| p.tag.mm == MAX && p.tag.rf == rf).map(f).collect::<Vec<f32>>();
                assert_eq!(s.arrival_rf(d, rf, MAX), of(|p| p.arrival).into_iter().fold(-INF, f32::max));
                assert_eq!(s.required_rf(d, rf, MAX), of(|p| p.required).into_iter().fold(INF, f32::min));
            }
            let a = s.worst_arrival_path(d, MAX).unwrap().arrival;
            assert_eq!(a, s.arrival_rf(d, RISE, MAX).max(s.arrival_rf(d, FALL, MAX)));
            // A vertex no path reaches keeps the initial values.
            let none = (0..s.graph.vertices.len()).find(|&x| s.paths[x].is_empty());
            if let Some(x) = none {
                assert_eq!((s.arrival_rf(x, RISE, MAX), s.required_rf(x, RISE, MAX)), (-INF, INF));
            }
        });
    }

    #[test]
    fn only_a_clock_tag_is_a_clock_arrival() {
        // A register clock pin a clock reaches has a clock arrival; its Q's data tag names the
        // launching clock but is not one; with no clock, the CLK pin's segment start is not one.
        timed(|s, v| assert!(s.has_clock_arrival(v("f1/CLK")) && !s.has_clock_arrival(v("f1/Q"))));
        timed_with(|sdc| sdc.clocks.clear(), |s, v| assert!(!s.has_clock_arrival(v("f1/CLK")) && !s.paths[v("f1/CLK")].is_empty()));
    }

    /// Rule (OpenSTA `Search::findClkArrivals`: clocks only, from the clock leaf pins; a register
    /// clock pin's fanout is not searched): the clock network's arrivals are the full search's —
    /// the register clock pin's every path equal — and nothing past the register (its Q, the data
    /// cone) or off the clock (the data input port) is timed.
    #[test]
    fn clock_arrivals_alone_stop_at_the_register_clock_pins() {
        let (libs, netlist, sdc) = design();
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        let mut full = Search::in_graph_order(&g, &sdc);
        full.find_arrivals().unwrap();
        let mut clk = Search::in_graph_order(&g, &sdc);
        clk.find_clk_arrivals().unwrap();
        let ck = v("f1/CLK");
        assert!(!clk.paths[ck].is_empty() && clk.has_clock_arrival(ck));
        assert_eq!(clk.paths[ck], full.paths[ck], "the register clock pin's paths");
        assert!(clk.paths[v("b1/X")] == full.paths[v("b1/X")], "the clock buffer's");
        assert!(clk.paths[v("f1/Q")].is_empty() && !full.paths[v("f1/Q")].is_empty(), "past the register: not searched");
        assert!(clk.paths[v("f1/D")].is_empty() && clk.paths[v("in")].is_empty(), "the data side: not searched");
        // and the full search afterwards is unchanged by the flag
        clk.find_arrivals().unwrap();
        assert!(clk.paths == full.paths);
    }

    /// A second, virtual clock `v` (rising 0.3 ns into the same 1 ns period).
    fn with_virtual_clock(sdc: &mut Sdc) {
        let mut v = Clock::new("v", 1e-9, "", false);
        v.waveform = [0.3e-9, 0.8e-9];
        sdc.clocks.push(v);
    }

    /// Rule (`seedInputArrival1`): a port with input delays on two clocks gets an arrival per
    /// delay, each tagged with its own clock's edge — not one delay replacing the other.
    #[test]
    fn input_delays_on_two_clocks_seed_an_arrival_each() {
        timed_with(
            |sdc| {
                with_virtual_clock(sdc);
                sdc.input_delays.push(PortDelay { clock: 1, ..PortDelay::uniform("in", 0.1e-9) });
            },
            |s, v| {
                let edges = |rf| s.paths[v("f1/D")].iter().filter(|p| p.tag.mm == MAX && p.tag.rf == rf).map(|p| (p.tag.clk_edge, p.arrival)).collect::<Vec<_>>();
                assert_eq!(edges(RISE), [(Some(0), 0.0 + 0.2e-9f32), (Some(2), 0.3e-9f32 + 0.1e-9)]);
            },
        );
    }

    /// Rule (`visitOutputDelayEnd`): a port with output delays on two clocks ends a path once per
    /// delay; the path's required is the tighter of the two ends.
    #[test]
    fn output_delays_on_two_clocks_end_a_path_each() {
        let req = |delays: &'static [(usize, f32)]| {
            timed_with(
                move |sdc| {
                    with_virtual_clock(sdc);
                    sdc.output_delays = delays.iter().map(|&(clock, d)| PortDelay { clock, ..PortDelay::uniform("out", d) }).collect();
                },
                |s, v| path(s, v("out"), RISE, false).required,
            )
        };
        let (c, vr) = (req(&[(0, 0.2e-9)]), req(&[(1, 0.4e-9)]));
        assert!(vr < c, "the virtual clock's end is the tighter: {vr} vs {c}");
        assert_eq!(req(&[(0, 0.2e-9), (1, 0.4e-9)]), vr);
        assert_eq!(req(&[(1, 0.4e-9), (0, 0.2e-9)]), vr);
        // The hold ends likewise: a min path's required is the larger of the two.
        let hold = |delays: &'static [(usize, f32)]| {
            timed_with(
                move |sdc| {
                    with_virtual_clock(sdc);
                    sdc.output_delays = delays.iter().map(|&(clock, d)| PortDelay { clock, ..PortDelay::uniform("out", d) }).collect();
                },
                |s, v| s.paths[v("out")].iter().find(|p| p.tag.rf == RISE && p.tag.mm == MIN && !p.tag.is_clock).unwrap().required,
            )
        };
        let (hc, hv) = (hold(&[(0, 0.2e-9)]), hold(&[(1, 0.4e-9)]));
        assert_ne!(hc, hv);
        assert_eq!(hold(&[(0, 0.2e-9), (1, 0.4e-9)]), hc.max(hv));
        assert_eq!(hold(&[(1, 0.4e-9), (0, 0.2e-9)]), hc.max(hv));
    }

    /// Rule (`findInputDelay` keys a delay by pin and clock edge; `setInputDelay` without
    /// `-add_delay` overwrites the one it finds): a second entry for the same port and clock
    /// replaces the first in its place.
    #[test]
    fn a_second_delay_on_the_same_clock_replaces_the_first() {
        let list = [PortDelay::uniform("a", 1.0), PortDelay { clock: 1, ..PortDelay::uniform("a", 2.0) }, PortDelay::uniform("a", 3.0)];
        assert_eq!(port_delays(&list)["a"], [2, 1]);
    }

    /// Rules (`ArrivalVisitor::seedArrivals` → `seedClkArrivals` on `isLeafPinClock`, any pin;
    /// `EvalPred::searchTo` stops at a clock's leaf pin): a clock on an instance's output pin
    /// launches there at its edge times, nothing from the pin's fanin arrives over it, and the
    /// registers it drives read that clock.
    #[test]
    fn a_clock_on_an_instance_pin_seeds_there_and_blocks_its_fanin() {
        timed_with(
            |sdc| sdc.clocks[0].source = "b1/X".into(),
            |s, v| {
                let x = v("b1/X");
                assert!(s.paths[x].iter().all(|p| p.tag.is_clock && p.tag.clk_edge.is_some()));
                assert_eq!(path(s, x, RISE, true).arrival, 0.0);
                assert_eq!(path(s, x, FALL, true).arrival, 0.5e-9);
                assert_eq!(s.find_clk(v("f1/CLK")).map(|c| c.name.as_str()), Some("c"));
                // the port `clk`, no longer a clock, arrives unclocked at b1/A and stops there
                assert!(s.paths[v("b1/A")].iter().all(|p| !p.tag.is_clock));
            },
        );
    }

    /// Rule (`seedInputArrival1`): an input delay on a clock's own source port seeds no arrival
    /// for that clock, but one relative to another clock does, beside the clock arrivals.
    #[test]
    fn an_input_delay_on_a_clock_port_seeds_only_other_clocks() {
        let data = |clock: usize| {
            timed_with(
                move |sdc| {
                    with_virtual_clock(sdc);
                    sdc.input_delays.push(PortDelay { clock, ..PortDelay::uniform("clk", 0.1e-9) });
                },
                |s, v| s.paths[v("clk")].iter().filter(|p| !p.tag.is_clock).map(|p| p.tag.clk_edge).collect::<Vec<_>>(),
            )
        };
        assert!(data(0).is_empty());
        assert_eq!(data(1), [Some(2); 4]);
    }

    /// Rule: ((min capture clock arrival − edge time) +
    /// cycle time) − setup; and an output's is the cycle time − its delay.
    #[test]
    fn requireds_at_checks_and_output_delays() {
        timed(|s, v| {
            let b = 0.1f32 * 1e-9;
            let t = 1e-9f32;
            assert_eq!(path(s, v("f2/D"), RISE, false).required, ((0.0 + ((0.0 + b) - 0.0 - 0.0)) + t) - (0.05f32 * 1e-9 + 0.0));
            assert_eq!(path(s, v("f2/D"), FALL, false).required, ((0.0 + ((0.0 + b) - 0.0 - 0.0)) + t) - (0.06f32 * 1e-9 + 0.0));
            assert_eq!(path(s, v("out"), RISE, false).required, (t + 0.0) - 0.2e-9f32);
        });
    }

    /// Rules (PathEndCheck::requiredTimeNoCrpr / checkCrpr under the hold role; RequiredCmp with
    /// the min path's opposite, max): a min path's required at a hold check is (the LATE capture
    /// clock arrival + the hold cycle's target time) + the hold margin − crpr; at an output delay,
    /// the hold target time + −its min delay; back through the fanout, the greatest.
    #[test]
    fn min_paths_take_hold_requireds() {
        timed(|s, v| {
            let b = 0.1f32 * 1e-9;
            let min = |vx: usize, rf: usize| *s.paths[vx].iter().find(|p| p.tag.rf == rf && p.tag.mm == MIN && !p.tag.is_clock).unwrap();
            let d = min(v("f2/D"), RISE);
            assert_eq!(d.required, (((0.0 + ((0.0 + b) - 0.0 - 0.0)) + 0.0) + (0.02f32 * 1e-9 - 0.0)) + (0.0 - 0.0));
            assert_eq!(min(v("f2/D"), FALL).required, (((0.0 + ((0.0 + b) - 0.0 - 0.0)) + 0.0) + (0.03f32 * 1e-9 - 0.0)) + (0.0 - 0.0));
            assert_eq!(min(v("out"), RISE).required, (0.0 + (0.0 + 0.0)) + -0.2e-9f32);
            // f1/Q drives f2/D over a wire with no delay: the same required.
            assert_eq!(min(v("f1/Q"), RISE).required, d.required);
        });
    }

    /// Rule (RiseFallMinMax::value exists): an output delay set for min only makes a hold end
    /// and no setup end — the max required stays unconstrained.
    #[test]
    fn a_min_only_output_delay_constrains_hold_alone() {
        let (libs, netlist, mut sdc) = design();
        sdc.output_delays[0].exists = [[true, false], [true, false]];
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let out = (0..g.vertices.len()).position(|x| g.vname(x) == "out").unwrap();
        assert_eq!(s.slack_of(out, MAX, None), INF);
        let hold = *s.paths[out].iter().find(|p| p.tag.rf == RISE && p.tag.mm == MIN).unwrap();
        assert_eq!(hold.required, (0.0 + (0.0 + 0.0)) + -0.2e-9f32);
    }

    /// Rule (Path::slack, Sta::slack): a min path's slack is arrival − required; the vertex's is
    /// the least over the min paths (per transition when asked).
    #[test]
    fn a_min_slack_is_arrival_less_required() {
        timed(|s, v| {
            let d = v("f2/D");
            let min = |rf: usize| *s.paths[d].iter().find(|p| p.tag.rf == rf && p.tag.mm == MIN && !p.tag.is_clock).unwrap();
            let (r, f) = (min(RISE), min(FALL));
            assert_eq!(s.slack_of(d, MIN, Some(RISE)), r.arrival - r.required);
            assert_eq!(s.slack_of(d, MIN, None), (r.arrival - r.required).min(f.arrival - f.required));
            assert_eq!(s.slack_of(d, MAX, None), s.vertex_slack(d));
        });
    }

    /// Rules (`VisitPathEnds::visitCheckEnd`, `PathEnd::slack`): a register's data pin has one
    /// `PathEndCheck` per clocked data path here — setup for a max path against the MIN capture
    /// clock path, hold for a min path against the MAX one — each with the check's arc to the
    /// path's transition; its required is the one the search merged into the path, and its slack
    /// required − arrival for a max path, arrival − required for a min one. A pin with no check
    /// has no check end.
    #[test]
    fn a_register_data_pin_has_one_check_end_per_clocked_path() {
        timed(|s, v| {
            let d = v("f2/D");
            let ends = s.check_ends(d);
            let data: Vec<usize> = (0..s.paths[d].len()).filter(|&i| !s.paths[d][i].tag.is_clock && s.paths[d][i].tag.clk_edge.is_some()).collect();
            assert_eq!(ends.iter().map(|e| e.path).collect::<Vec<_>>(), data);
            for e in &ends {
                let p = s.paths[d][e.path];
                let tgt = s.paths[e.tgt_vertex][e.tgt_path];
                assert_eq!(e.tgt_vertex, v("f2/CLK"));
                assert!(tgt.tag.is_clock && tgt.tag.mm == 1 - p.tag.mm);
                assert_eq!(s.graph.arc_set(e.edge, match s.graph.edges[e.edge].kind { EdgeKind::Gate { set } => set, _ => unreachable!() }).arcs[e.arc].to_rf, p.tag.rf);
                assert_eq!(e.required, p.required);
                let slack = if p.tag.mm == MAX { p.required - p.arrival } else { p.arrival - p.required };
                assert_eq!(e.slack(&p), slack);
            }
            assert!(ends.iter().any(|e| s.paths[d][e.path].tag.mm == MIN) && ends.iter().any(|e| s.paths[d][e.path].tag.mm == MAX));
            assert!(s.check_ends(v("out")).is_empty());
        });
    }

    /// Rule (OpenSTA fork `9c58ac39`, "stop ideal clock network required propagation at reg clk
    /// pins", in the f11b4276 pin; `RequiredVisitor::visitFromToPath` + `RequiredCmp::requiredsSave`
    /// via `isIdealRegClkPath`): on an IDEAL clock a register clock pin keeps its required from the
    /// clock-to-output arc, but nothing flows back past it, so the clock network above it — the
    /// buffer output and the clock port — keeps the initial required: an INFINITE slack, max and
    /// min. A propagated clock is unaffected. (The correlation goldens' `slack clk_i` line went
    /// away at this pin for this reason.) ⚠️ In a full pass either half alone gives this result
    /// (no change counted ⇒ the clock net is never enqueued; skipped ⇒ it reads nothing); the test
    /// fails only with BOTH removed. The `requiredsSave` half is what keeps incremental updates in
    /// step.
    #[test]
    fn an_ideal_clock_network_takes_no_required_from_its_registers() {
        timed_with(
            |sdc| sdc.clocks[0].propagated = false,
            |s, v| {
                for mm in [MAX, MIN] {
                    assert!(s.slack_of(v("f1/CLK"), mm, None).is_finite(), "a register clock pin keeps its clk->q required");
                    assert_eq!(s.slack_of(v("b1/X"), mm, None), INF, "clock network above the register: no required");
                    assert_eq!(s.slack_of(v("clk"), mm, None), INF, "the clock port: no required");
                }
            },
        );
        timed(|s, v| {
            for mm in [MAX, MIN] {
                assert!(s.slack_of(v("clk"), mm, None).is_finite(), "a propagated clock's port still has a required");
            }
        });
    }

    /// A path's slack is required − arrival; a net's is the least over its LOAD pins.
    #[test]
    fn slacks_read_required_minus_arrival() {
        timed(|s, v| {
            let d = path(s, v("f2/D"), RISE, false);
            let dv = v("f2/D");
            assert!(s.vertex_slack(dv) <= d.required - d.arrival);
            assert_eq!(s.net_slack(&[dv]), s.vertex_slack(dv));
            assert_eq!(s.net_slack(&[]), INF);
        });
    }

    /// `set_max_delay -ignore_clock_latency -from f1/CLK -to f2/D <d>`.
    fn max_delay_f1_f2(d: f32) -> crate::sdc::PathDelay {
        crate::sdc::PathDelay { from_pins: vec!["f1/CLK".into()], from_clock: false, to_pins: vec!["f2/D".into()], to_clock: false, min_max: MAX, ignore_clk_latency: true, break_path: true, delay: d, false_path: false, multicycle: None, thrus: Vec::new(), group: None }
    }

    /// Rules (`fromRegClkTag` → `exceptionFromStates`; `PathEndPathDelay::requiredTime`): a path
    /// delay `-from` a register clock pin puts its state on the MAX paths that pin launches (its
    /// min/max only); at the `-to` pin's setup check the path-delay end overrides the check, with
    /// required = the SOURCE clock path's arrival (propagated, `-ignore_clock_latency`) + the
    /// delay − the setup margin, and no CRPR. The input's path to f1/D carries no state.
    #[test]
    fn a_max_delay_from_a_clock_pin_overrides_the_setup_check() {
        let d = 0.3e-9f32;
        timed_with(
            |sdc| sdc.path_delays.push(max_delay_f1_f2(d)),
            |s, v| {
                assert!(s.constraints_modelled().is_ok());
                for p in &s.paths[v("f1/Q")] {
                    assert_eq!(p.tag.states, if p.tag.mm == MAX { States(1) } else { States::NONE });
                }
                assert!(s.paths[v("f1/D")].iter().all(|p| p.tag.states == States::NONE));
                let (dv, ckv) = (v("f2/D"), v("f2/CLK"));
                let e = *s.graph.in_edges[dv].iter().find(|&&e| s.role(e) == Some(Role::Setup) && s.graph.edges[e].from == ckv).unwrap();
                for rf in [RISE, FALL] {
                    let p = path(s, dv, rf, false);
                    let q = s.prev_path(&p).unwrap().1;
                    let src = s.prev_path(q).unwrap().1;
                    assert!(src.tag.is_clock);
                    let k = s.arcs_from(e, RISE).iter().position(|a| a.to_rf == rf).unwrap();
                    assert_eq!(p.required, (src.arrival + d) - s.graph.delay[e][k][MAX]);
                }
            },
        );
    }

    /// Rules (`seedClkArrival` / `fromRegClkTag` → the `-from` clock's states;
    /// `PathEndPathDelay::requiredTime` without `-ignore_clock_latency`, hold role): `set_min_delay
    /// -from clk -to clk` rides the min clock tags and the min paths the registers launch; at a hold
    /// check it overrides the check with required = (target clock latency − CRPR) + the delay −
    /// (−source edge time) + the hold margin — no target edge time.
    #[test]
    fn a_min_delay_between_clocks_overrides_the_hold_check() {
        let d = 0.8e-9f32;
        let pd = crate::sdc::PathDelay { from_pins: Vec::new(), from_clock: true, to_pins: Vec::new(), to_clock: true, min_max: MIN, ignore_clk_latency: false, break_path: true, delay: d, false_path: false, multicycle: None, thrus: Vec::new(), group: None };
        let (libs, netlist, mut sdc) = design();
        sdc.output_delays.clear();
        sdc.path_delays.push(pd);
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        assert!(s.constraints_modelled().is_ok());
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        for p in s.paths[v("b1/X")].iter().chain(&s.paths[v("f1/Q")]) {
            assert_eq!(p.tag.states, if p.tag.mm == MIN { States(1) } else { States::NONE });
        }
        let (dv, ckv) = (v("f2/D"), v("f2/CLK"));
        let e = *s.graph.in_edges[dv].iter().find(|&&e| s.role(e) == Some(Role::Hold)).unwrap();
        for rf in [RISE, FALL] {
            let p = *s.paths[dv].iter().find(|p| p.tag.rf == rf && p.tag.mm == MIN && p.tag.clk_edge == Some(RISE) && p.tag.states == States(1)).unwrap();
            let k = s.arcs_from(e, RISE).iter().position(|a| a.to_rf == rf).unwrap();
            let tgt = s.paths[ckv].iter().find(|t| t.tag.mm == MAX && t.tag.rf == RISE && t.tag.is_clock).unwrap();
            let latency = (tgt.arrival - s.edge_time(RISE)) - 0.0;
            let crpr = s.check_crpr(&p, ckv, tgt);
            let expect = (((latency + 0.0) + (0.0 - crpr)) + d) - -s.edge_time(RISE) + s.graph.delay[e][k][MIN];
            assert_eq!(p.required, expect);
        }
    }

    /// The modelled forms only: a `-from` that is not a register clock pin, and `set_min_delay`,
    /// are refused rather than timed wrong.
    #[test]
    fn unmodelled_path_delays_are_refused() {
        let modelled = |pd: crate::sdc::PathDelay| {
            let (libs, netlist, mut sdc) = design();
            sdc.path_delays.push(pd);
            let g = Graph::build(&libs, &netlist).unwrap();
            Search::in_graph_order(&g, &sdc).constraints_modelled()
        };
        assert!(modelled(max_delay_f1_f2(1e-9)).is_ok());
        assert!(modelled(crate::sdc::PathDelay { from_pins: vec!["f1/Q".into()], ..max_delay_f1_f2(1e-9) }).is_err());
        assert!(modelled(crate::sdc::PathDelay { to_pins: vec!["out".into()], ..max_delay_f1_f2(1e-9) }).is_err());
        assert!(modelled(crate::sdc::PathDelay { to_pins: Vec::new(), to_clock: true, ..max_delay_f1_f2(1e-9) }).is_err());
        assert!(modelled(crate::sdc::PathDelay { ignore_clk_latency: false, ..max_delay_f1_f2(1e-9) }).is_ok());
    }

    /// Rules (`PathEndPathDelay::requiredTime` without `-ignore_clock_latency`, setup role):
    /// `set_max_delay -from in -to f1/D` on a clocked design overrides f1's setup check with
    /// required = (target clock latency + uncertainty + CRPR) + the delay − (−the source edge's
    /// time: the input delay's clock edge, which the arrival includes) − the setup margin. The
    /// target edge's own time is not in it: the delay is measured from the source edge.
    #[test]
    fn a_max_delay_from_an_input_measures_from_the_source_edge() {
        let d = 0.45e-9f32;
        let pd = crate::sdc::PathDelay { from_pins: vec!["in".into()], from_clock: false, to_pins: vec!["f1/D".into()], to_clock: false, min_max: MAX, ignore_clk_latency: false, break_path: true, delay: d, false_path: false, multicycle: None, thrus: Vec::new(), group: None };
        let (libs, netlist, mut sdc) = design();
        sdc.path_delays.push(pd);
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        assert!(s.constraints_modelled().is_ok());
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        let (dv, ckv) = (v("f1/D"), v("f1/CLK"));
        let e = *s.graph.in_edges[dv].iter().find(|&&e| s.role(e) == Some(Role::Setup)).unwrap();
        for rf in [RISE, FALL] {
            let p = *s.paths[dv].iter().find(|p| p.tag.rf == rf && p.tag.mm == MAX && p.tag.states == States(1)).unwrap();
            let k = s.arcs_from(e, RISE).iter().position(|a| a.to_rf == rf).unwrap();
            let tgt = s.paths[ckv].iter().find(|t| t.tag.mm == MIN && t.tag.rf == RISE && t.tag.is_clock).unwrap();
            let latency = s.tgt_clk_delay(tgt);
            let crpr = s.check_crpr(&p, ckv, tgt);
            let expect = (((latency + 0.0) + crpr) + d) - -s.edge_time(p.tag.clk_edge.unwrap()) - s.graph.delay[e][k][MAX];
            assert_eq!(p.required, expect);
            // not the check's own required
            assert_ne!(p.required, s.setup_check_required(&p, "f1/D", p.tag.clk_edge.unwrap(), e, k, ckv, tgt));
        }
        // `visitCheckEnd`: the path delay end keeps the check arc, listed in the check's place
        let ends = s.check_ends(dv);
        let pd_ends: Vec<_> = ends.iter().filter(|c| s.paths[dv][c.path].tag.states == States(1)).collect();
        assert!(!pd_ends.is_empty());
        for c in pd_ends {
            assert_eq!((c.path_delay, c.ignore_clk_latency, c.required), (Some(0), false, s.paths[dv][c.path].required));
        }
    }

    /// in -> b1 -> b2 -> out, no clock, `set_max_delay -from b1/X -to b2/A <d>`.
    fn internal_pins_timed<R>(f: impl FnOnce(&Search, &dyn Fn(&str) -> usize) -> R) -> R {
        let libs = vec![Library::read(&crate::liberty_parse::parse(LIB).unwrap()).unwrap()];
        let i = |k: usize, p: &str| Conn::Inst(k, p.into());
        let net = |n: &str, pins: Vec<Conn>| Net { name: n.into(), pins }.into();
        let netlist = Netlist {
            insts: vec![crate::netlist::inst("b1", "buf"), crate::netlist::inst("b2", "buf")],
            ports: vec![("in".into(), PortDir::Input), ("out".into(), PortDir::Output)],
            nets: vec![net("in", vec![i(0, "A"), Conn::Port(0)]), net("m", vec![i(0, "X"), i(1, "A")]), net("out", vec![i(1, "X"), Conn::Port(1)])],
        };
        let pd = crate::sdc::PathDelay { from_pins: vec!["b1/X".into()], from_clock: false, to_pins: vec!["b2/A".into()], to_clock: false, min_max: MAX, ignore_clk_latency: false, break_path: true, delay: 2e-9, false_path: false, multicycle: None, thrus: Vec::new(), group: None };
        let sdc = Sdc { clocks: Vec::new(), input_delays: Vec::new(), output_delays: Vec::new(), path_delays: vec![pd] };
        let mut g = Graph::build(&libs, &netlist).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let mut s = Search::in_graph_order(&g, &sdc);
        s.constraints_modelled().unwrap();
        s.find_arrivals().unwrap();
        s.find_requireds().unwrap();
        let v = |n: &str| (0..g.vertices.len()).position(|x| g.vname(x) == n).unwrap();
        f(&s, &v)
    }

    /// Rules (`seedInputArrival` with no input delay; `isPathDelayInternalFrom` → `makeUnclkedPaths`
    /// with `require_exception`; `…FromBreak` / `…ToBreak`; `isEndpoint`; `pathDelayTo` →
    /// `PathEndPathDelay` with no clock): the input is unclocked at 0; the internal `-from` pin
    /// drops its fanin and starts MAX paths only (the delay's min/max), carrying the delay; the
    /// pin before it has no fanout left and is an end; the internal `-to` pin is an end whose
    /// required is the delay itself, and nothing passes it.
    #[test]
    fn internal_path_delay_pins_start_break_and_end_the_search() {
        internal_pins_timed(|s, v| {
            assert!(s.paths[v("in")].iter().all(|p| p.tag.clk_edge.is_none() && p.arrival == 0.0 && p.tag.states == States::NONE));
            assert!(s.paths[v("b1/X")].iter().all(|p| p.tag.mm == MAX && p.tag.states == States(1) && p.arrival == 0.0 && p.prev.is_none()));
            assert_eq!(s.paths[v("b1/X")].len(), 2);
            assert!(s.paths[v("b2/X")].is_empty() && s.paths[v("out")].is_empty());
            // in vertex id order — the order `Search::endpoints()` (a `VertexSet`) holds them, the
            // output port FIRST since OpenSTA b395bb0 (the top instance's pins take the lowest ids)
            let ends: Vec<usize> = (0..s.graph.vertices.len()).filter(|&x| s.is_endpoint(x)).collect();
            assert_eq!(ends, vec![v("out"), v("b1/A"), v("b2/A")]);
            for p in &s.paths[v("b2/A")] {
                assert_eq!(p.required, 2e-9);
            }
            assert!(s.slack_of(v("b1/A"), MAX, None) >= INF);
        });
    }
}

#[cfg(test)]
mod tag_tests {
    use super::*;

    const DATA: TagData = TagData { rf: 0, mm: MAX, clk_edge: Some(1), is_clock: false, crpr: Some(CrprPath { vertex: 7, rf: 0, mm: MAX, clk_edge: 1 }), states: States::NONE, latency: 0, segment_start: false };

    // Rule (`Search::findTag`): one tag per distinct value, whoever asks; equal only to itself.
    #[test]
    fn a_tag_is_held_once() {
        let t = Tag::new(DATA);
        assert_eq!(t, Tag::new(DATA));
        assert_eq!(*t, DATA);
        assert_eq!(std::thread::spawn(|| Tag::new(DATA)).join().unwrap(), t, "another thread's is the same entry");
        // every field is part of what a tag is
        let others = [
            TagData { rf: 1, ..DATA },
            TagData { mm: MIN, ..DATA },
            TagData { clk_edge: None, ..DATA },
            TagData { is_clock: true, ..DATA },
            TagData { crpr: None, ..DATA },
            TagData { crpr: DATA.crpr.map(|c| CrprPath { vertex: 8, ..c }), ..DATA },
            TagData { states: States(1), ..DATA },
            TagData { latency: 1, ..DATA },
            TagData { segment_start: true, ..DATA },
        ];
        let mut all: std::collections::HashSet<Tag> = others.iter().map(|d| Tag::new(*d)).collect();
        assert!(all.insert(t) && all.len() == others.len() + 1);
        assert_eq!(format!("{t:?}"), format!("{DATA:?}"));
    }

    // A large design stores tens of millions of these (the reference's is 24 bytes).
    #[test]
    fn a_path_is_small() {
        assert!(std::mem::size_of::<Path>() <= 48, "{}", std::mem::size_of::<Path>());
    }
}
