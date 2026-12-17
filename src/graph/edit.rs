//! Editing a graph in place, from the netlist edits the database's callbacks report, rather than
//! building it again: one function per callback, in the order the callbacks come.
//!
//! Rules:
//! - an instance made: its pin vertices in its master's terminal order (`makePinVertices` over the
//!   instance's pins; the liberty's port order when the terminals are not given), then its own arcs
//!   in the cell's arc-set order — every arc set, the untimed checks included;
//! - a pin connected: a driver gets a wire edge to each load on its net, a load one from each
//!   driver, in the net's pin order; a pin disconnected loses its wire edges, newest first;
//! - an edge is made NEWEST in its from vertex's out list and its to vertex's in list, its delays 0;
//!   a deleted edge's id is the next one made (last freed, first reused) — so a load moved from one
//!   driver to another keeps the id of the edge it lost;
//! - an equivalent-arcs swap keeps every edge (the arc sets correspond index for index); any other
//!   swap deletes the arcs out of the instance's inputs, newest first, and makes the new cell's;
//! - a pin deleted (`deletePinBefore`, an instance's pins last terminal first) frees its vertex id and
//!   the ids of the edges it still has; the next vertex made takes the LAST freed, and both free
//!   lists outlive the batch, as the object tables' do;
//! - a vertex's slews and an edge's delays stay with it: nothing is imported;
//! - an instance or net the database made at a reused id lands mid-order in the netlist: the
//!   instance and net indices the vertices hold move up past it; the vertices themselves do not
//!   (the vertex table appends) — see [`Graph::check_extends`].
//!
//! A deletion is made in place by [`Graph::apply_edits_held`] only: there the netlist keeps the
//! deleted instance's and net's slots, empty, so nothing the vertices index moves.
//!
//! What is not edited in place — a port made or deleted, a loop edge deleted, a netlist whose existing
//! instances or nets moved other than by an insertion — is refused, and the caller builds the graph
//! again.

use std::collections::HashMap;
use std::sync::Arc;

use super::{cell, Edge, EdgeKind, Graph, NetlistRef, Vertex};
use crate::liberty::{Direction, Role};
use crate::netlist::{Conn, Netlist};

/// Why a batch of edits was not applied in place; the graph is then unusable and the caller builds
/// it again.
#[derive(Debug, Clone, PartialEq)]
pub enum NotInPlace {
    /// An edit not made in place.
    Event(String),
    /// The new netlist moved an instance, port or net the graph indexes.
    Netlist(String),
}

impl std::fmt::Display for NotInPlace {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            NotInPlace::Event(e) => write!(f, "edit not made in place: {e}"),
            NotInPlace::Netlist(m) => write!(f, "netlist: {m}"),
        }
    }
}

/// The edit state of one batch: the vertex index by name, the pins whose net may
/// have changed and the nets the edits named, the build's master-pin filter, and whether the swap
/// in progress has equivalent arcs (`swap_master_arcs_equiv_`).
struct Batch<'p> {
    index: HashMap<String, usize>,
    touched: Vec<usize>,
    nets: std::collections::HashSet<String>,
    pins: Option<&'p HashMap<String, Vec<String>>>,
    swap_equiv: bool,
    /// The vertices of the instance being swapped.
    swapped: Vec<usize>,
    /// The bidirect top-level ports: two vertices under one name, which the name index cannot
    /// tell apart, so an edit that names one is not made in place.
    bidirect_ports: std::collections::HashSet<String>,
}

/// [`Graph::check_extends`]'s answer: where the new instances went — `at[j]` is the number of old
/// instances before the `j`-th new one, `made_at` its index — and where the old nets went.
struct Moves {
    at: Vec<usize>,
    made_at: HashMap<String, usize>,
    /// An appended slot left empty: an instance the batch both made and deleted (its vertices are
    /// gone by the batch's end, whichever such slot they name).
    made_and_gone: Option<usize>,
    nets: NetMoves,
}

/// Each old net's slot in the new netlist (`map`, empty when every slot stands; `None`: a net the
/// edits named), whether any moved, the old slots the edits named, and the new slots of the names
/// the edits named.
#[derive(Default)]
struct NetMoves {
    map: Vec<Option<usize>>,
    moved: bool,
    named_old: Vec<usize>,
    named_new: Vec<(String, usize)>,
}

/// What the netlists since a graph's last edit changed, by slot, when no slot moves (the caller
/// holds the order: what an edit makes is appended): the instance and net slots replaced or
/// appended, in any order, repeats allowed. With it a graph keeps a netlist of its own and
/// patches those slots ([`Graph::apply_edits_held`]) — the reference's network is edited, never
/// copied — instead of comparing every instance and net of two generations.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct SlotDelta {
    pub insts: Vec<usize>,
    pub nets: Vec<usize>,
}

impl SlotDelta {
    /// `other`'s slots added to these.
    pub fn extend(&mut self, other: &SlotDelta) {
        self.insts.extend_from_slice(&other.insts);
        self.nets.extend_from_slice(&other.nets);
    }
}

/// The net names the edits named (made, deleted, connected to, disconnected from), in first-named order.
fn named_nets(events: &[String]) -> Vec<&str> {
    let mut named: Vec<&str> = Vec::new();
    for ev in events {
        let f: Vec<&str> = ev.split('|').collect();
        if let ["net_create" | "net_destroy", net, ..] | ["iterm_connect" | "bterm_connect" | "iterm_disconnect" | "bterm_disconnect", _, net, _] = f.as_slice() {
            if !named.contains(net) {
                named.push(net);
            }
        }
    }
    named
}

/// An old instance at `k` moves up by the number of new ones at or before it.
fn shifted(at: &[usize], k: usize) -> usize {
    k + at.partition_point(|&p| p <= k)
}

impl<'a> Graph<'a> {
    /// The netlist edits `events` (the database's callbacks, in order) made on the graph, which then
    /// takes `netlist` — the generation after them. `pins` is the build's master-pin filter.
    pub fn apply_edits(&mut self, events: &[String], netlist: Arc<Netlist>, pins: Option<&HashMap<String, Vec<String>>>) -> Result<(), NotInPlace> {
        self.drop_pass_caches(events);
        let mut shifted = false;
        let done = self.apply_edits_to(events, netlist.clone(), pins, &mut shifted);
        self.unusable_unless(done, || shifted.then_some(NetlistRef::Shared(netlist)))
    }

    /// [`Graph::apply_edits`]'s steps. `shifted`: the instances were moved to `netlist`'s places
    /// (from then on that netlist names the vertices).
    fn apply_edits_to(&mut self, events: &[String], netlist: Arc<Netlist>, pins: Option<&HashMap<String, Vec<String>>>, shifted: &mut bool) -> Result<(), NotInPlace> {
        let moves = self.check_extends(&netlist, events)?;
        let mut b = self.batch(pins)?;
        *shifted = true;
        self.shift_instances(&moves.at);
        self.edit_events(&moves, events, &mut b)?;
        let old_nets = self.netlist.nets.len();
        self.shift_nets(&moves.nets, &mut b);
        self.netlist = NetlistRef::Shared(netlist);
        self.update_vertex_nets(&b, old_nets, true)?;
        let _ = self.index_cache.set(Arc::new(b.index));
        self.loops_kept()
    }

    /// [`Graph::apply_edits`] when no slot of the netlist moved since the graph's last edit and
    /// `slots` lists every one replaced or appended: the graph's own netlist is patched at those
    /// slots to `next` (made its own the first time), with no pass over the netlist. Each batch
    /// costs what it edits; comparing two generations and copying one cost the whole design per
    /// repeater. `VYGES_STA_CHECK_EDIT` also checks the patched netlist equals `next`.
    pub fn apply_edits_held(&mut self, events: &[String], next: &Netlist, slots: &SlotDelta, pins: Option<&HashMap<String, Vec<String>>>) -> Result<(), NotInPlace> {
        self.drop_pass_caches(events);
        let mut began = false;
        let done = self.apply_edits_held_to(events, next, slots, pins, &mut began);
        // once the edits began (no instance moved: checked first) `next` names every vertex, old
        // or made (copied: rare)
        self.unusable_unless(done, || began.then(|| NetlistRef::Shared(Arc::new(next.clone()))))
    }

    /// The topological order describes the graph as a whole pass found it: an edit makes and
    /// frees vertices and edges, so it goes with the first event. The arc-set cache stays: each
    /// edit clears the entries it changes ([`Graph::forget_arc_set`]: an edge made or remade, the
    /// in-edges of a swapped instance), as the reference's edges keep their arc sets across edits.
    fn drop_pass_caches(&mut self, events: &[String]) {
        if !events.is_empty() {
            self.topo_cache = None;
        }
    }

    /// An edit not made in place leaves the graph part-edited: vertices made or moved for the next
    /// netlist while the graph still holds the last one, so its pins no longer name its vertices.
    /// The graph is unusable then (the caller builds again); its vertices and name index are let go
    /// so that recycling it hands the next build allocations only, never a vertex its netlist
    /// cannot name.
    ///
    /// A graph that holds a timer's values ([`Graph::hold_failed`]) keeps its vertices instead,
    /// named by `naming` (the netlist they refer to once the edit began moving them; else its
    /// own), so the values can be read back by name; it is not recycled.
    fn unusable_unless(&mut self, done: Result<(), NotInPlace>, naming: impl FnOnce() -> Option<NetlistRef<'a>>) -> Result<(), NotInPlace> {
        if done.is_err() {
            self.index_cache.take();
            if self.hold_failed {
                if let Some(n) = naming() {
                    self.netlist = n;
                }
            } else {
                self.vertices = Arc::default();
            }
        }
        done
    }

    /// [`Graph::apply_edits_held`]'s steps.
    fn apply_edits_held_to(&mut self, events: &[String], next: &Netlist, slots: &SlotDelta, pins: Option<&HashMap<String, Vec<String>>>, began: &mut bool) -> Result<(), NotInPlace> {
        let moves = self.held_moves(next, events, slots)?;
        let mut b = self.batch(pins)?;
        *began = true;
        self.edit_events(&moves, events, &mut b)?;
        let old_nets = self.netlist.nets.len();
        // the vertices on a replaced net the edits named, read again by name (as `shift_nets`)
        for &k in &moves.nets.named_old {
            for c in &self.netlist.nets[k].pins {
                if let Some(&v) = b.index.get(&self.netlist.pin_name(c)) {
                    b.touched.push(v);
                }
            }
        }
        self.patch_netlist(next, slots);
        // the kept slot map takes the slots replaced (a rename moves a name) and appended; a name
        // it then misses is on no net
        if let Some(map) = super::uniq(&mut self.net_slots).as_mut() {
            for &k in &slots.nets {
                if let Some(n) = self.netlist.nets.get(k) {
                    map.insert(n.name.clone(), k);
                }
            }
        }
        self.update_vertex_nets(&b, old_nets, false)?;
        let _ = self.index_cache.set(Arc::new(b.index));
        if std::env::var_os("VYGES_STA_CHECK_EDIT").is_some() && *self.netlist != *next {
            return Err(NotInPlace::Netlist("the patched netlist differs from the next one".into()));
        }
        self.loops_kept()
    }

    /// An edit that deleted a loop edge is not made in place: the reference then levelizes from
    /// scratch (`deleteEdgeBefore` clears `levelized_`), breaking the loops again over the edited
    /// graph — which a fresh build does.
    fn loops_kept(&self) -> Result<(), NotInPlace> {
        if self.loops.stale {
            return Err(NotInPlace::Netlist("a loop edge was deleted: loops are broken again from scratch".into()));
        }
        Ok(())
    }

    /// [`Graph::apply_edits_held`]'s moves: the instances made are the ones appended; no net moved;
    /// a replaced net whose old name the edits named is read again.
    fn held_moves(&self, next: &Netlist, events: &[String], slots: &SlotDelta) -> Result<Moves, NotInPlace> {
        let old = &*self.netlist;
        if next.ports.len() != old.ports.len() {
            return Err(NotInPlace::Netlist("the ports changed".into()));
        }
        if next.insts.len() < old.insts.len() || next.nets.len() < old.nets.len() {
            return Err(NotInPlace::Netlist("a held netlist shrank".into()));
        }
        let made: std::collections::HashSet<&str> = events.iter().filter_map(|e| e.strip_prefix("inst_create|")).filter_map(|r| r.split('|').next()).collect();
        let mut made_at = HashMap::new();
        let mut made_and_gone = None;
        for (j, i) in next.insts.iter().enumerate().skip(old.insts.len()) {
            if i.0.is_empty() {
                made_and_gone = Some(j);
                continue;
            }
            if !made.contains(i.0.as_str()) {
                return Err(NotInPlace::Netlist("an instance moved".into()));
            }
            made_at.insert(i.0.clone(), j);
        }
        // a listed instance keeps its name in its slot, or was deleted and left it empty
        let gone: std::collections::HashSet<&str> = events.iter().filter_map(|e| e.strip_prefix("inst_destroy|")).collect();
        for &k in slots.insts.iter().filter(|&&k| k < old.insts.len()) {
            let (was, is) = (&old.insts[k].0, &next.insts[k].0);
            if was != is && !(is.is_empty() && gone.contains(was.as_str())) {
                return Err(NotInPlace::Netlist("an instance moved".into()));
            }
        }
        let named = named_nets(events);
        let mut named_old: Vec<usize> = slots.nets.iter().copied().filter(|&k| k < old.nets.len() && named.contains(&old.nets[k].name.as_str())).collect();
        named_old.sort_unstable();
        named_old.dedup();
        Ok(Moves { at: vec![old.insts.len(); made_at.len()], made_at, made_and_gone, nets: NetMoves { named_old, ..NetMoves::default() } })
    }

    /// The graph's netlist made its own (copied once, the first time another holds it) and set to
    /// `next` at the slots listed and the ones appended.
    fn patch_netlist(&mut self, next: &Netlist, slots: &SlotDelta) {
        let unique = matches!(&self.netlist, NetlistRef::Shared(a) if Arc::strong_count(a) == 1 && Arc::weak_count(a) == 0);
        if !unique {
            if std::env::var_os("VYGES_STA_INDEX_TRACE").is_some() {
                eprintln!("VYGINDEX|netlist-copied|{}", self.netlist.nets.len());
            }
            self.netlist = NetlistRef::Shared(Arc::new((*self.netlist).clone()));
        }
        let NetlistRef::Shared(a) = &mut self.netlist else { unreachable!("made shared above") };
        let own = Arc::get_mut(a).expect("held by this graph alone");
        let (ni, nn) = (own.insts.len(), own.nets.len());
        for &k in &slots.insts {
            if k < ni {
                own.insts[k] = next.insts[k].clone();
            }
        }
        own.insts.extend(next.insts[ni..].iter().cloned());
        for &k in &slots.nets {
            if k < nn {
                own.nets[k] = next.nets[k].clone();
            }
        }
        own.nets.extend(next.nets[nn..].iter().cloned());
    }

    /// The batch state: the vertex index taken over from the last build or edit.
    fn batch<'p>(&mut self, pins: Option<&'p HashMap<String, Vec<String>>>) -> Result<Batch<'p>, NotInPlace> {
        let index = match self.index_cache.take() {
            Some(ix) => Arc::try_unwrap(ix).unwrap_or_else(|shared| {
                // ⚠️ O(graph): another holder of the index makes every edit copy it
                if std::env::var_os("VYGES_STA_INDEX_TRACE").is_some() {
                    eprintln!("VYGINDEX|copied|{}", Arc::strong_count(&shared));
                }
                (*shared).clone()
            }),
            None => {
                // ⚠️ O(graph): no index kept from the last build or edit
                if std::env::var_os("VYGES_STA_INDEX_TRACE").is_some() {
                    eprintln!("VYGINDEX|built|{}", self.vertices.len());
                }
                self.name_index()
            }
        };
        // A bidirect top-level port is two vertices under one name (load, then driver); a design's
        // inout pads alone on their nets are never edited, so they do not stop the edit. Any other
        // shared name does.
        let bidirect_ports: std::collections::HashSet<String> = self.netlist.ports.iter().filter(|p| p.1 == crate::netlist::PortDir::Inout).map(|p| p.0.clone()).collect();
        if index.len() + bidirect_ports.len() != self.live_vertices() {
            return Err(NotInPlace::Event("a pin name shared by two vertices".into()));
        }
        Ok(Batch { index, touched: Vec::new(), nets: std::collections::HashSet::new(), pins, swap_equiv: false, swapped: Vec::new(), bidirect_ports })
    }

    /// Each event made on the graph, in order (one function per callback).
    fn edit_events(&mut self, moves: &Moves, events: &[String], b: &mut Batch<'_>) -> Result<(), NotInPlace> {
        for ev in events {
            let f: Vec<&str> = ev.split('|').collect();
            // an edit naming a bidirect port (as the pin, or on the pin's net) is not made in place
            if !b.bidirect_ports.is_empty() {
                if let ["iterm_connect" | "bterm_connect" | "iterm_disconnect" | "bterm_disconnect", pin, _, on_net] = f.as_slice() {
                    if b.bidirect_ports.contains(*pin) || on_net.split(',').any(|p| b.bidirect_ports.contains(p)) {
                        return Err(NotInPlace::Event(format!("{ev}: a bidirect port")));
                    }
                }
            }
            match f.as_slice() {
                ["inst_create", inst, master] => self.make_instance_after(moves, inst, master, b)?,
                ["iterm_connect" | "bterm_connect", pin, net, on_net] => {
                    b.nets.insert(net.to_string());
                    self.connect_pin_after(pin, on_net, b);
                }
                ["iterm_disconnect" | "bterm_disconnect", pin, net, _on_net] => {
                    b.nets.insert(net.to_string());
                    self.disconnect_pin_before(pin, b);
                }
                ["swap_before", inst, from, to, _terms] => self.replace_cell_before(inst, from, to, ev, b)?,
                ["swap_after", inst, _terms] => self.replace_cell_after(inst, b),
                // a net made under one name may hold another by the end (`swapNetNames`): the
                // name it was made with is looked for too
                ["net_create", net, ..] => {
                    b.nets.insert(net.to_string());
                }
                ["iterm_destroy", pin, ..] => self.delete_pin_before(pin, b),
                // its pins are gone already (`deleteInstancePinsBefore`), and the timer's constraints on
                // it are not the graph's
                ["inst_destroy", _inst] => {}
                // `inDbNetPostMerge`: each pin's move was told by its own callbacks
                ["net_merge", _keep, _gone] => {}
                // `deleteNetBefore`: each pin still on the net disconnected
                ["net_destroy", net, pins, ..] => {
                    b.nets.insert(net.to_string());
                    for p in pins.split(',').filter(|p| !p.is_empty()) {
                        self.disconnect_pin_before(p, b);
                    }
                }
                _ => return Err(NotInPlace::Event(ev.clone())),
            }
        }
        Ok(())
    }

    /// Where the database put what the edits made, against the graph's netlist (`dbTable::create`
    /// takes the LAST freed id, `dbBlock` iterates by id: after a deletion — `remove_buffers`, or a
    /// database written after one — a new instance or net lands at its id's rank, in the middle).
    ///
    /// - Instances: the old ones, in order, are the new list less the ones `inst_create` named; any
    ///   other difference is a move.
    /// - Nets: an edit replaces the nets it names in their slots, inserts the ones it makes, and may
    ///   trade two of their names (`swapNetNames`: no callback). So the old nets the edits did not
    ///   name, in order, are the new list less the names the edits named; a net named by no edit
    ///   that is not where that says is a move. An entry shared with the old netlist (the same
    ///   allocation) is the same net.
    ///
    /// The graph's own vertices are not moved: `Graph::makeVertex` takes the next id of the
    /// vertex table (appended, as here), whatever the network's order; only the netlist indices a
    /// vertex holds — its instance, its net's slot — follow the insertion.
    fn check_extends(&self, next: &Netlist, events: &[String]) -> Result<Moves, NotInPlace> {
        let old = &*self.netlist;
        if next.ports != old.ports {
            return Err(NotInPlace::Netlist("the ports changed".into()));
        }
        let made: std::collections::HashSet<&str> = events.iter().filter_map(|e| e.strip_prefix("inst_create|")).filter_map(|r| r.split('|').next()).collect();
        let mut at = Vec::new();
        let mut made_at = HashMap::new();
        let mut i = 0;
        for (j, b) in next.insts.iter().enumerate() {
            if old.insts.get(i).is_some_and(|a| Arc::ptr_eq(a, b) || a.0 == b.0) {
                i += 1;
            } else if made.contains(b.0.as_str()) {
                at.push(i);
                made_at.insert(b.0.clone(), j);
            } else {
                return Err(NotInPlace::Netlist("an instance moved".into()));
            }
        }
        if i != old.insts.len() {
            return Err(NotInPlace::Netlist("an instance moved".into()));
        }
        // The names the edits named, as a short list: most batches name a few nets, and this is
        // asked of every net whose entry the edit did not share.
        let named = named_nets(events);
        let big = (named.len() > 16).then(|| named.iter().copied().collect::<std::collections::HashSet<&str>>());
        let is_named = |n: &str| match &big {
            Some(set) => set.contains(n),
            None => named.iter().any(|x| x.len() == n.len() && *x == n),
        };
        match Self::align_nets(old, next, &at, &is_named) {
            Ok(nets) => Ok(Moves { at, made_at, made_and_gone: None, nets }),
            // a rename no edit named (a name swapped onto an appended net): the slots stand
            Err(_) if at.iter().all(|&p| p >= old.insts.len()) && Self::renamed_to_appended(old, next) => Ok(Moves { at, made_at, made_and_gone: None, nets: NetMoves::default() }),
            Err(why) => Err(why),
        }
    }

    /// The old nets the edits did not name, in order, against the new list less the names the edits
    /// named: each found at the same allocation, or by name with the same pins (its instance
    /// indices moved past the new instances, `at`). An old net the edits named is not placed: its
    /// pins are read again by name.
    fn align_nets(old: &Netlist, next: &Netlist, at: &[usize], is_named: &dyn Fn(&str) -> bool) -> Result<NetMoves, NotInPlace> {
        let same_pins = |a: &crate::netlist::Net, b: &crate::netlist::Net| {
            a.pins.len() == b.pins.len()
                && a.pins.iter().zip(&b.pins).all(|(x, y)| match (x, y) {
                    (Conn::Inst(i, p), Conn::Inst(j, q)) => shifted(at, *i) == *j && p == q,
                    (Conn::Port(i), Conn::Port(j)) => i == j,
                    _ => false,
                })
        };
        let mut m = NetMoves { map: vec![None; old.nets.len()], ..NetMoves::default() };
        let mut j = 0;
        for (k, a) in old.nets.iter().enumerate() {
            while let Some(b) = next.nets.get(j).filter(|b| !Arc::ptr_eq(a, b) && is_named(&b.name)) {
                m.named_new.push((b.name.clone(), j));
                j += 1;
            }
            let b = next.nets.get(j);
            if b.is_some_and(|b| Arc::ptr_eq(a, b)) || (!is_named(&a.name) && b.is_some_and(|b| b.name == a.name && same_pins(a, b))) {
                m.map[k] = Some(j);
                m.moved |= j != k;
                j += 1;
            } else if is_named(&a.name) {
                m.named_old.push(k);
            } else {
                let now = b.map_or("the end", |b| b.name.as_str());
                return Err(NotInPlace::Netlist(format!("a net moved: {} at {k} meets {now} at {j} ({} nets, were {})", a.name, next.nets.len(), old.nets.len())));
            }
        }
        for (j, b) in next.nets.iter().enumerate().skip(j) {
            if !is_named(&b.name) {
                return Err(NotInPlace::Netlist(format!("a net no edit named: {}", b.name)));
            }
            m.named_new.push((b.name.clone(), j));
        }
        Ok(m)
    }

    /// The rule before reused ids: every old net keeps its slot, nets are appended, and a slot whose
    /// name differs was renamed to one of the appended nets' names (`swapNetNames` raises no
    /// callback).
    fn renamed_to_appended(old: &Netlist, next: &Netlist) -> bool {
        let Some(appended) = next.nets.get(old.nets.len()..) else { return false };
        old.nets.iter().zip(&next.nets).all(|(a, b)| Arc::ptr_eq(a, b) || a.name == b.name || appended.iter().any(|n| n.name == a.name))
    }

    /// The instance indices the vertices hold, moved up past the instances made before them
    /// ([`Moves::at`]).
    fn shift_instances(&mut self, at: &[usize]) {
        let Some(&first) = at.first().filter(|&&p| p < self.netlist.insts.len()) else { return };
        for v in super::uniq(&mut self.vertices).iter_mut() {
            if let Conn::Inst(i, _) = &mut v.conn {
                if *i >= first {
                    *i = shifted(at, *i);
                }
            }
        }
    }

    /// Each vertex's net slot, moved to where its net went ([`NetMoves`]); a vertex on a net the
    /// edits named is read again by name ([`Graph::update_vertex_nets`]) — found from the old
    /// net's own pins, before the netlist moves on. The kept slot map follows.
    fn shift_nets(&mut self, moves: &NetMoves, b: &mut Batch<'_>) {
        for &k in &moves.named_old {
            for c in &self.netlist.nets[k].pins {
                if let Some(&v) = b.index.get(&self.netlist.pin_name(c)) {
                    b.touched.push(v);
                }
            }
        }
        if moves.moved {
            for n in super::uniq(&mut self.vertex_net).iter_mut() {
                if let Some(k) = *n {
                    // a net the edits named: its vertices were just listed to be read again
                    *n = moves.map[k];
                }
            }
        }
        if let Some(slots) = super::uniq(&mut self.net_slots).as_mut() {
            if moves.moved {
                slots.retain(|_, k| match moves.map.get(*k).copied().flatten() {
                    Some(j) => {
                        *k = j;
                        true
                    }
                    None => false,
                });
            }
            for (name, j) in &moves.named_new {
                slots.insert(name.clone(), *j);
            }
        }
    }

    /// `Sta::makeInstanceAfter`: `makePinVertices` (the liberty cell's ports, as the master has
    /// them), then `makeInstanceEdges`.
    /// The vertices take the vertex table's next ids; each holds the instance's index in
    /// the new netlist, which after a deletion is mid-order ([`Graph::check_extends`]).
    fn make_instance_after(&mut self, moves: &Moves, inst: &str, master: &str, b: &mut Batch<'_>) -> Result<(), NotInPlace> {
        let Some(lib) = self.libs.iter().position(|l| l.cells.contains_key(master)) else {
            // a physical-only cell: nothing to time
            return Ok(());
        };
        let i = moves.made_at.get(inst).copied().or(moves.made_and_gone).ok_or_else(|| NotInPlace::Netlist(format!("instance {inst} not in the netlist")))?;
        let has = b.pins.and_then(|m| m.get(master));
        let c = cell(self.libs, lib, master);
        let cell_name: Arc<str> = Arc::from(master);
        for p in super::instance_ports(c, has) {
            let is_driver = match p.direction {
                Direction::Input => false,
                Direction::Output | Direction::Tristate => true,
                Direction::Bidirect => return Err(NotInPlace::Event(format!("inst_create|{inst}: a bidirect pin"))),
                _ => continue,
            };
            let name = format!("{inst}/{}", p.name);
            if b.index.contains_key(&name) {
                return Err(NotInPlace::Event(format!("inst_create|{inst}: {name} has a vertex")));
            }
            let v = self.make_vertex(Vertex { conn: Conn::Inst(i, p.name.clone()), is_driver, lib: Some(lib), cell: Some(cell_name.clone()) });
            b.index.insert(name, v);
            b.touched.push(v);
        }
        self.make_instance_edges(inst, lib, master, b);
        Ok(())
    }

    /// `Graph::makeVertex`: a free id if there is one (the last freed), else the next; its slews 0,
    /// on no net.
    fn make_vertex(&mut self, x: Vertex) -> usize {
        let v = match super::uniq(&mut self.free_vertices).pop() {
            Some(v) => {
                super::uniq(&mut self.vertices)[v] = x;
                self.slew[v] = [[0.0; 2]; 2];
                v
            }
            None => {
                super::uniq(&mut self.vertices).push(x);
                super::uniq(&mut self.in_edges).push(Vec::new());
                super::uniq(&mut self.out_edges).push(Vec::new());
                super::uniq(&mut self.vertex_net).push(None);
                self.slew.push([[0.0; 2]; 2]);
                self.vertices.len() - 1
            }
        };
        // a reused id's tabled constness was the freed pin's
        self.forget_constant(v);
        if let Some(ops) = &mut self.array_ops {
            ops.push(crate::scenes::ArrayOp::Vertex(v));
        }
        if let Some(ed) = &mut self.edited {
            ed.vertices.insert(v);
            ed.remade.insert(v);
        }
        v
    }

    /// `Sta::deletePinBefore` -> `Graph::deleteVertex`: the edges still into the pin, then the ones out
    /// of it, each newest first, then the vertex; every id goes on its free list. (An instance's
    /// pins come last terminal first, so its input's vertex is the next one made.) A pin the graph
    /// has no vertex for (a supply) is nothing to it.
    fn delete_pin_before(&mut self, pin: &str, b: &mut Batch<'_>) {
        let Some(v) = b.index.remove(pin) else { return };
        let edges: Vec<usize> = self.in_edges[v].iter().rev().chain(self.out_edges[v].iter().rev()).copied().collect();
        for e in edges {
            // a pin's arc to itself (a width check) is in both lists
            if !self.is_free_edge(e) {
                self.delete_edge(e);
            }
        }
        let x = &mut super::uniq(&mut self.vertices)[v];
        // what a free id reads as: an input pin on no net, of no cell
        (x.is_driver, x.lib, x.cell) = (false, Some(0), None);
        super::uniq(&mut self.vertex_net)[v] = None;
        super::uniq(&mut self.free_vertices).push(v);
        self.forget_vertex(v);
        if let Some(ops) = &mut self.array_ops {
            ops.push(crate::scenes::ArrayOp::DeleteVertex(v));
        }
        if let Some(ed) = &mut self.edited {
            ed.vertices.insert(v);
            ed.remade.insert(v);
        }
    }

    /// `Graph::makeInstanceEdges`: an edge per arc set of the cell between two of the instance's
    /// vertices, in the cell's arc-set order (the build's rule: every set with arcs, a tristate one,
    /// and the untimed checks, `Other`).
    fn make_instance_edges(&mut self, inst: &str, lib: usize, master: &str, b: &mut Batch<'_>) {
        let c = cell(self.libs, lib, master);
        for (k, set) in c.arc_sets.iter().enumerate() {
            let tristate = matches!(set.role, Role::TristateEnable | Role::TristateDisable);
            if set.role != Role::Other && set.arcs.is_empty() && !tristate {
                continue;
            }
            let (Some(&f), Some(&t)) = (b.index.get(&format!("{inst}/{}", set.from)), b.index.get(&format!("{inst}/{}", set.to))) else { continue };
            self.make_edge(f, t, EdgeKind::Gate { set: k }, set.arcs.len());
        }
    }

    /// `Graph::makeEdge`: a free id if there is one (the last freed), else the next; newest in both
    /// lists; delays 0 (`initArcDelays`).
    fn make_edge(&mut self, from: usize, to: usize, kind: EdgeKind, rows: usize) -> usize {
        let edge = Edge { from, to, kind };
        let e = match super::uniq(&mut self.free_edges).pop() {
            Some(e) => {
                super::uniq(&mut self.edges)[e] = edge;
                self.delay[e] = vec![[0.0; 2]; rows];
                e
            }
            None => {
                super::uniq(&mut self.edges).push(edge);
                self.delay.push(vec![[0.0; 2]; rows]);
                self.edges.len() - 1
            }
        };
        super::uniq(&mut self.out_edges)[from].push(e);
        super::uniq(&mut self.in_edges)[to].push(e);
        // a reused id's cached arcs were the deleted edge's
        self.forget_arc_set(e);
        if let Some(ops) = &mut self.array_ops {
            ops.push(crate::scenes::ArrayOp::Edge(e, rows));
        }
        if let Some(ed) = &mut self.edited {
            ed.vertices.extend([from, to]);
        }
        e
    }

    /// `Graph::deleteEdge`: out of both lists (the rest keep their order), its id free.
    fn delete_edge(&mut self, e: usize) {
        let Edge { from, to, .. } = self.edges[e];
        super::uniq(&mut self.out_edges)[from].retain(|&x| x != e);
        super::uniq(&mut self.in_edges)[to].retain(|&x| x != e);
        self.delay[e].clear();
        if let Some(ops) = &mut self.array_ops {
            ops.push(crate::scenes::ArrayOp::DeleteEdge(e));
        }
        if let Some(ed) = &mut self.edited {
            ed.vertices.extend([from, to]);
        }
        super::uniq(&mut self.edges)[e].kind = EdgeKind::Free;
        super::uniq(&mut self.free_edges).push(e);
        // `Levelize::deleteEdgeBefore`: a loop edge deleted makes the next levelization start
        // from scratch, loops broken again over the edited graph.
        super::uniq(&mut self.disabled_loops).remove(&e);
        if self.loops.loop_edges.contains(&e) {
            super::uniq(&mut self.loops).stale = true;
        }
    }

    /// `Sta::connectPinAfter`: `makeWireEdgesFromPin` for a driver (to each load on the net),
    /// `makeWireEdgesToPin` for a load (from each driver), in the net's pin order.
    fn connect_pin_after(&mut self, pin: &str, on_net: &str, b: &mut Batch<'_>) {
        let Some(&v) = b.index.get(pin) else { return };
        b.touched.push(v);
        let others: Vec<usize> = on_net.split(',').filter(|p| !p.is_empty() && *p != pin).filter_map(|p| b.index.get(p).copied()).collect();
        if self.vertices[v].is_driver {
            let loads: Vec<usize> = others.iter().copied().filter(|&l| !self.vertices[l].is_driver).collect();
            for l in loads {
                self.make_edge(v, l, EdgeKind::Wire, 2);
            }
        } else {
            let drivers: Vec<usize> = others.iter().copied().filter(|&d| self.vertices[d].is_driver).collect();
            for d in drivers {
                self.make_edge(d, v, EdgeKind::Wire, 2);
            }
        }
    }

    /// `Sta::disconnectPinBefore`: a driver's wire edges out, a load's wire edges in, deleted newest
    /// first (the edge iterator's order).
    fn disconnect_pin_before(&mut self, pin: &str, b: &mut Batch<'_>) {
        let Some(&v) = b.index.get(pin) else { return };
        b.touched.push(v);
        let list = if self.vertices[v].is_driver { &self.out_edges[v] } else { &self.in_edges[v] };
        let wires: Vec<usize> = list.iter().rev().copied().filter(|&e| matches!(self.edges[e].kind, EdgeKind::Wire)).collect();
        for e in wires {
            self.delete_edge(e);
        }
    }

    /// The vertices an instance of `master` has, as the build makes them: the cell's ports the
    /// master has, by name — `(port, driver)` in port order.
    fn cell_vertices(&self, lib: usize, master: &str, b: &Batch<'_>) -> Vec<(String, bool)> {
        let has = b.pins.and_then(|m| m.get(master));
        super::instance_ports(cell(self.libs, lib, master), has)
            .into_iter()
            .filter_map(|p| match p.direction {
                Direction::Input => Some((p.name.clone(), false)),
                Direction::Output | Direction::Tristate => Some((p.name.clone(), true)),
                _ => None,
            })
            .collect()
    }

    /// `dbStaCbk::inDbInstSwapMasterBefore`: equivalent arcs → `replaceEquivCellBefore` (the arc
    /// sets correspond index for index, so every edge stands), else `replaceCellBefore` (the gate
    /// edges out of each of the instance's pins deleted, newest first: an input's load vertex and,
    /// since OpenSTA `77cc7e1`, an output's driver vertex — an arc between two outputs goes too, so
    /// `replaceCellAfter` makes it once, from the new cell). Either way the instance's vertices take
    /// the new cell and keep their ids: `dbInst::swapMaster` matches the two masters' terminals by
    /// NAME (both sorted by name) and remaps each pin onto the new master's terminal, so the pins,
    /// and the vertices the graph made for them, stand; the terminals' order in either master is
    /// not compared. A swap that changes the instance's set of (pin, side) is not made here.
    fn replace_cell_before(&mut self, inst: &str, from: &str, to: &str, ev: &str, b: &mut Batch<'_>) -> Result<(), NotInPlace> {
        let refuse = || NotInPlace::Event(ev.to_string());
        let (Some(fl), Some(tl)) = (self.libs.iter().position(|l| l.cells.contains_key(from)), self.libs.iter().position(|l| l.cells.contains_key(to))) else {
            return Err(refuse());
        };
        let had = self.cell_vertices(fl, from, b);
        if !same_pins(&had, self.cell_vertices(tl, to, b)) {
            return Err(refuse());
        }
        let mut vs = Vec::with_capacity(had.len());
        for (port, driver) in &had {
            match b.index.get(&format!("{inst}/{port}")) {
                Some(&v) if self.vertices[v].is_driver == *driver => vs.push(v),
                _ => return Err(refuse()),
            }
        }
        let (fc, tc) = (cell(self.libs, fl, from), cell(self.libs, tl, to));
        b.swap_equiv = crate::incr::equiv_cells_arcs(fc, tc);
        if let Some(ed) = &mut self.edited {
            ed.swapped.extend(vs.iter().copied());
            ed.vertices.extend(vs.iter().copied());
        }
        if !b.swap_equiv {
            // every pin of the instance, in its order: an input's load vertex, an output's driver
            for &v in &vs {
                let gates: Vec<usize> = self.out_edges[v].iter().rev().copied().filter(|&e| matches!(self.edges[e].kind, EdgeKind::Gate { .. })).collect();
                for e in gates {
                    self.delete_edge(e);
                }
            }
        }
        let to_name: Arc<str> = Arc::from(to);
        for &v in &vs {
            // an edge's arcs are its `to` vertex's cell's: the kept edges into the instance change
            let into: Vec<usize> = self.in_edges[v].clone();
            for e in into {
                self.forget_arc_set(e);
            }
            let vx = &mut super::uniq(&mut self.vertices)[v];
            vx.lib = Some(tl);
            vx.cell = Some(to_name.clone());
        }
        b.swapped = vs;
        Ok(())
    }

    /// `Sta::replaceCellAfter`: `makeInstanceEdges` from the new cell; after an equivalent swap
    /// (`replaceEquivCellAfter`) nothing more for the graph.
    fn replace_cell_after(&mut self, inst: &str, b: &mut Batch<'_>) {
        let swapped = std::mem::take(&mut b.swapped);
        if b.swap_equiv {
            return;
        }
        let Some(&v) = swapped.first() else { return };
        let (Some(lib), Some(master)) = (self.vertices[v].lib, self.vertices[v].cell.clone()) else { return };
        self.make_instance_edges(inst, lib, &master, b);
    }

    /// The net of each pin the batch connected, disconnected or made, from the netlist it moved
    /// to: the nets its edits named, and the ones the netlist added; a pin on none of them is on no
    /// net.
    fn update_vertex_nets(&mut self, b: &Batch<'_>, old_nets: usize, look_for_misses: bool) -> Result<(), NotInPlace> {
        if b.touched.is_empty() {
            return Ok(());
        }
        let slots = self.named_net_slots(&b.nets, old_nets, look_for_misses);
        let mut want: HashMap<String, usize> = b.touched.iter().filter(|&&v| !self.is_free_vertex(v)).map(|&v| (self.vname(v), v)).collect();
        let mut found: Vec<(usize, Option<usize>)> = Vec::with_capacity(want.len());
        let mut buf = String::new();
        for n in slots {
            let net = &self.netlist.nets[n];
            for c in &net.pins {
                if want.is_empty() {
                    break;
                }
                if let Some(v) = want.remove(self.netlist.pin_name_into(c, &mut buf)) {
                    found.push((v, Some(n)));
                }
            }
        }
        found.extend(want.into_values().map(|v| (v, None)));
        for (v, n) in found {
            super::uniq(&mut self.vertex_net)[v] = n;
        }
        Ok(())
    }

    /// The slots of the nets named `names` in the netlist, ascending — the nets a pass over every
    /// net would meet. The kept map takes the nets appended after `old_nets`; a name it holds at a
    /// slot where the netlist has another name (a rename moves a name, not a slot), or a name it
    /// does not hold, is looked for by a pass over the netlist and entered — the names missed, not
    /// the map again (on picorv32 a miss came every twentieth edit, each a whole-map rebuild).
    fn named_net_slots(&mut self, names: &std::collections::HashSet<String>, old_nets: usize, look_for_misses: bool) -> Vec<usize> {
        let nets = &self.netlist.nets;
        let map = match super::uniq(&mut self.net_slots).as_mut() {
            Some(map) => {
                for (k, n) in nets.iter().enumerate().skip(old_nets) {
                    map.insert(n.name.clone(), k);
                }
                map
            }
            None => super::uniq(&mut self.net_slots).insert(nets.iter().enumerate().map(|(k, n)| (n.name.clone(), k)).collect()),
        };
        let held = |map: &HashMap<String, usize>, name: &String| map.get(name).copied().filter(|&k| nets.get(k).is_some_and(|n| &n.name == name));
        let mut missed: Vec<&String> = if look_for_misses { names.iter().filter(|name| held(map, name).is_none()).collect() } else { Vec::new() };
        if !missed.is_empty() {
            if std::env::var_os("VYGES_STA_NET_SLOTS_TRACE").is_some() {
                eprintln!("VYGSLOTS|missed|{missed:?}");
            }
            for (k, n) in nets.iter().enumerate() {
                if let Some(i) = missed.iter().position(|m| **m == n.name) {
                    map.insert(n.name.clone(), k);
                    missed.swap_remove(i);
                    if missed.is_empty() {
                        break;
                    }
                }
            }
        }
        // A name on no net in the netlist has no slot.
        let mut out: Vec<usize> = names.iter().filter_map(|name| held(map, name)).collect();
        out.sort_unstable();
        out
    }

    /// The graph against a fresh build over the same netlist, modulo vertex and edge ids and the
    /// order of each vertex's edge lists: the same vertices by name (pin, instance and port, driver,
    /// cell, net), each with the same edges in and out (from, to, kind, delay rows). `None`: equal.
    pub fn differs_from_build(&self, fresh: &Graph<'_>) -> Option<String> {
        if self.live_vertices() != fresh.live_vertices() {
            return Some(format!("{} vertices, a fresh build {}", self.live_vertices(), fresh.live_vertices()));
        }
        // by name and side: a bidirect pin is two vertices of one name, its driver and its load
        let fix: HashMap<(String, bool), usize> = fresh.vertices.iter().enumerate().map(|(i, v)| ((fresh.vname(i), v.is_driver), i)).collect();
        let pin = |g: &Graph<'_>, v: usize| -> (String, Option<String>, bool, Option<String>, Option<String>) {
            let x = &g.vertices[v];
            (g.netlist.pin_name(&x.conn), x.port().map(str::to_string), x.is_driver, x.cell.as_deref().map(str::to_string), g.vertex_net[v].map(|n| g.netlist.nets[n].name.clone()))
        };
        let edges = |g: &Graph<'_>, list: &[usize]| -> Vec<(String, String, String, usize)> {
            let mut l: Vec<(String, String, String, usize)> = list
                .iter()
                .map(|&e| {
                    let ed = &g.edges[e];
                    (g.vname(ed.from), g.vname(ed.to), format!("{:?}", ed.kind), g.delay[e].len())
                })
                .collect();
            l.sort();
            l
        };
        for (v, x) in self.vertices.iter().enumerate().filter(|&(v, _)| !self.is_free_vertex(v)) {
            let name = self.vname(v);
            let Some(&w) = fix.get(&(name.clone(), x.is_driver)) else { return Some(format!("{name}: no vertex in a fresh build")) };
            if pin(self, v) != pin(fresh, w) {
                return Some(format!("{}: {:?}, a fresh build {:?}", name, pin(self, v), pin(fresh, w)));
            }
            if edges(self, &self.in_edges[v]) != edges(fresh, &fresh.in_edges[w]) {
                return Some(format!("{}: in edges {:?}, a fresh build {:?}", name, edges(self, &self.in_edges[v]), edges(fresh, &fresh.in_edges[w])));
            }
            if edges(self, &self.out_edges[v]) != edges(fresh, &fresh.out_edges[w]) {
                return Some(format!("{}: out edges {:?}, a fresh build {:?}", name, edges(self, &self.out_edges[v]), edges(fresh, &fresh.out_edges[w])));
            }
        }
        if self.live_edges() != fresh.live_edges() {
            return Some(format!("{} edges, a fresh build {}", self.live_edges(), fresh.live_edges()));
        }
        if let Some(v) = self.stale_constant_table() {
            return Some(format!("{}: its tabled constness is not its name's", self.vname(v)));
        }
        if let Some(e) = self.stale_arc_cache() {
            return Some(format!("edge {} -> {}: its cached arc set is not its cell's", self.vname(self.edges[e].from), self.vname(self.edges[e].to)));
        }
        None
    }
}

/// Two masters' signal pins `(name, driver)` are the same set: `dbInst::swapMaster` sorts both
/// masters' terminals by name and pairs them by name (`sortMTerm`, `idx_map`), so the order each
/// master lists them in is not part of the comparison.
fn same_pins(had: &[(String, bool)], mut now: Vec<(String, bool)>) -> bool {
    let mut had = had.to_vec();
    had.sort_unstable();
    now.sort_unstable();
    had == now
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::liberty::Library;
    use crate::netlist::{Net, PortDir};

    const LIB: &str = r#"library (t) {
      time_unit : "1ns"; capacitive_load_unit (1, pf);
      cell (and2) {
        pin (A) { direction : input; capacitance : 0.001; }
        pin (B) { direction : input; capacitance : 0.001; }
        pin (Y) { direction : output; function : "A&B";
          timing () { related_pin : "A"; timing_sense : positive_unate;
            cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("1.0"); }
            cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("1.0"); } }
          timing () { related_pin : "B"; timing_sense : positive_unate;
            cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("1.0"); }
            cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("1.0"); } }
        }
      }
      cell (buf) {
        pin (A) { direction : input; capacitance : 0.001; }
        pin (Y) { direction : output; function : "A";
          timing () { related_pin : "A"; timing_sense : positive_unate;
            cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("1.0"); }
            cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("1.0"); } }
        }
      }
    }"#;

    fn libs() -> [Library; 1] {
        [Library::read(&crate::liberty_parse::parse(LIB).unwrap()).unwrap()]
    }

    /// Two `and2` in a chain: ports a, b into u1; u1/Y (net n1) and port c into u2; u2/Y out to y.
    /// `buffered`: a `buf1` appended, n1 now u1/Y → buf1/A and a new net n2 buf1/Y → u2/A.
    fn chain(buffered: bool) -> Netlist {
        let pin = |i: usize, p: &str| Conn::Inst(i, p.into());
        let mut nl = Netlist {
            insts: vec![crate::netlist::inst("u1", "and2"), crate::netlist::inst("u2", "and2")],
            ports: vec![("a".into(), PortDir::Input), ("b".into(), PortDir::Input), ("c".into(), PortDir::Input), ("y".into(), PortDir::Output)],
            nets: vec![
                Net { name: "a".into(), pins: vec![pin(0, "A"), Conn::Port(0)] }.into(),
                Net { name: "b".into(), pins: vec![pin(0, "B"), Conn::Port(1)] }.into(),
                Net { name: "n1".into(), pins: vec![pin(0, "Y"), pin(1, "A")] }.into(),
                Net { name: "c".into(), pins: vec![pin(1, "B"), Conn::Port(2)] }.into(),
                Net { name: "y".into(), pins: vec![pin(1, "Y"), Conn::Port(3)] }.into(),
            ],
        };
        if buffered {
            nl.insts.push(crate::netlist::inst("buf1", "buf"));
            Arc::make_mut(&mut nl.nets[2]).pins = vec![pin(0, "Y"), pin(2, "A")];
            nl.nets.push(Net { name: "n2".into(), pins: vec![pin(2, "Y"), pin(1, "A")] }.into());
        }
        nl
    }

    /// The database's callbacks for a buffer inserted before u2/A, as the repair makes them.
    fn insertion() -> Vec<String> {
        [
            "inst_create|buf1|buf",
            "net_create|n2",
            "iterm_connect|buf1/A|n1|u1/Y,u2/A,buf1/A",
            "iterm_connect|buf1/Y|n2|buf1/Y",
            "iterm_disconnect|u2/A|n1|u1/Y,u2/A,buf1/A",
            "iterm_connect|u2/A|n2|buf1/Y,u2/A",
        ]
        .map(String::from)
        .to_vec()
    }

    fn edge(g: &Graph<'_>, from: &str, to: &str) -> Option<usize> {
        (0..g.edges.len()).find(|&e| g.vname(g.edges[e].from) == from && g.vname(g.edges[e].to) == to && g.out_edges[g.edges[e].from].contains(&e))
    }

    /// Rule (`deleteEdge` frees its id to the object table, `makeEdge` takes the last freed first):
    /// a load moved from one driver to another keeps the id of the wire edge it lost, so a complete
    /// insertion leaves no id free; the reused edge's delays are 0 (`initArcDelays`), and the graph
    /// equals a fresh build of the buffered netlist modulo ids and list order.
    #[test]
    fn an_inserted_buffer_reuses_the_edge_its_load_lost() {
        let libs = libs();
        let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), None).unwrap();
        let lost = edge(&g, "u1/Y", "u2/A").unwrap();
        let (nv, ne) = (g.vertices.len(), g.edges.len());
        g.delay[lost] = vec![[7.0; 2]; g.delay[lost].len()];
        g.apply_edits(&insertion(), Arc::new(chain(true)), None).unwrap();
        assert_eq!(edge(&g, "buf1/Y", "u2/A"), Some(lost), "the reconnected load takes the freed id");
        assert!(g.delay[lost].iter().all(|d| *d == [0.0; 2]), "a reused id's delays are 0");
        assert_eq!((g.vertices.len(), g.edges.len()), (nv + 2, ne + 2), "two vertices, the buffer's arc and one new wire edge");
        let fresh_nl = chain(true);
        let fresh = Graph::build(&libs, &fresh_nl).unwrap();
        assert_eq!(g.differs_from_build(&fresh), None);
    }

    /// Rule (OpenSTA: one graph, timed whole by `findDelays()`, then edited by the network
    /// callbacks and timed again incrementally; each `Edge` holds its `TimingArcSet`, set by
    /// `makeEdge`): a graph timed whole and edited in place reads each edge's arcs as a fresh build
    /// of the edited netlist does — the topological order goes with the edit, the arc-set cache
    /// stays with the edges the edit made cleared — in both edit paths.
    #[test]
    fn an_edit_after_a_whole_pass_keeps_the_arc_cache_and_drops_the_order() {
        let libs = libs();
        let next = Arc::new(chain(true));
        let fresh = Graph::build(&libs, &next).unwrap();
        for held in [false, true] {
            let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), None).unwrap();
            g.find_delays(&HashMap::new(), None).unwrap();
            assert!(g.arc_cache.is_some() && g.topo_cache.is_some(), "a whole pass made its caches");
            if held {
                let slots = SlotDelta { insts: vec![2], nets: vec![2, 5] };
                g.apply_edits_held(&insertion(), &next, &slots, None).unwrap();
            } else {
                g.apply_edits(&insertion(), next.clone(), None).unwrap();
            }
            assert!(g.arc_cache.is_some() && g.topo_cache.is_none(), "the edit keeps the arcs, lets the order go");
            assert_eq!(g.stale_arc_cache(), None, "no cached set is another than its cell's");
            for e in 0..g.edges.len() {
                if let EdgeKind::Gate { set } = g.edges[e].kind {
                    let _ = g.arc_set(e, set);
                }
            }
            assert_eq!(g.differs_from_build(&fresh), None);
        }
    }

    /// Rule (an edit not made in place is undone by building again, as the reference never edits
    /// its graph half way): a refused event after an instance was made leaves the graph holding
    /// vertices its netlist cannot name. Such a graph keeps no vertex, so recycling it cannot hand
    /// the next build a vertex named from the wrong netlist, and that build equals a fresh one.
    #[test]
    fn a_refused_edit_recycles_no_vertex_its_netlist_cannot_name() {
        let libs = libs();
        let next = Arc::new(chain(true));
        let fresh = Graph::build(&libs, &next).unwrap();
        let mut events = insertion();
        events.push("swap_before|u1|and2|no_such_cell|A=a=;B=b=;Y=n1=u1/Y".to_string());
        let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), None).unwrap();
        assert!(g.apply_edits(&events, next.clone(), None).is_err(), "the swap to an unknown cell is refused");
        assert!(g.vertices.is_empty(), "a part-edited graph keeps no vertex");
        g.recycle();
        assert_eq!(Graph::build_shared(&libs, next.clone(), None).unwrap().differs_from_build(&fresh), None);
        let mut h = Graph::build_shared(&libs, Arc::new(chain(false)), None).unwrap();
        let slots = SlotDelta { insts: vec![2], nets: vec![2, 5] };
        assert!(h.apply_edits_held(&events, &next, &slots, None).is_err(), "the same events held");
        assert!(h.vertices.is_empty());
        h.recycle();
        assert_eq!(Graph::build_shared(&libs, next.clone(), None).unwrap().differs_from_build(&fresh), None);
    }

    /// Rule (`Graph::makePinVertices` on `inDbInstCreate` iterates the new instance's pins — the
    /// master's terminals): an instance made in place lays its vertices out as a fresh build given
    /// the same terminals does (here Y before A, against the liberty's A before Y), so the template
    /// build can take the edited graph's block as it is.
    #[test]
    fn an_instance_made_in_place_takes_the_terminal_order() {
        let libs = libs();
        let pins: HashMap<String, Vec<String>> = [("buf".to_string(), vec!["Y".to_string(), "A".to_string()]), ("and2".to_string(), vec!["Y".to_string(), "A".to_string(), "B".to_string()])].into();
        let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), Some(&pins)).unwrap();
        g.apply_edits(&insertion(), Arc::new(chain(true)), Some(&pins)).unwrap();
        let fresh_nl = chain(true);
        let fresh = Graph::build_with_pins(&libs, &fresh_nl, Some(&pins)).unwrap();
        let of_buf = |g: &Graph<'_>| (0..g.vertices.len()).map(|v| g.vname(v)).filter(|n| n.starts_with("buf1/")).collect::<Vec<_>>();
        assert_eq!(of_buf(&g), ["buf1/Y", "buf1/A"]);
        assert_eq!(of_buf(&g), of_buf(&fresh));
        assert_eq!(g.differs_from_build(&fresh), None);
    }

    /// Rule (`dbInst::swapMaster` pairs the two masters' terminals by name, both sorted by name, and
    /// remaps each pin onto its new terminal; `Sta::replaceCellBefore`/`After` keep the pins'
    /// vertices): a swap between masters that list the same pins in another order (asap7's
    /// NAND3x1 `A B C Y` and NAND3x2 `B C Y A`) is made in place, the instance's vertices keep their
    /// ids, and the graph equals a fresh build modulo ids. A pin the new master lacks is refused.
    #[test]
    fn a_swap_to_a_master_listing_its_pins_in_another_order_is_made_in_place() {
        let src = format!("{}{}}}", LIB.trim_end().strip_suffix('}').unwrap(), r#"
      cell (and2x2) {
        pin (A) { direction : input; capacitance : 0.002; }
        pin (B) { direction : input; capacitance : 0.002; }
        pin (Y) { direction : output; function : "A&B";
          timing () { related_pin : "A"; timing_sense : positive_unate;
            cell_rise (scalar) { values ("0.05"); } rise_transition (scalar) { values ("0.5"); }
            cell_fall (scalar) { values ("0.05"); } fall_transition (scalar) { values ("0.5"); } }
          timing () { related_pin : "B"; timing_sense : positive_unate;
            cell_rise (scalar) { values ("0.05"); } rise_transition (scalar) { values ("0.5"); }
            cell_fall (scalar) { values ("0.05"); } fall_transition (scalar) { values ("0.5"); } }
        }
      }
    "#);
        let libs = [Library::read(&crate::liberty_parse::parse(&src).unwrap()).unwrap()];
        let terms = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let pins: HashMap<String, Vec<String>> = [("and2".to_string(), terms(&["A", "B", "Y"])), ("and2x2".to_string(), terms(&["B", "Y", "A"])), ("buf".to_string(), terms(&["A", "Y"]))].into();
        let mut swapped = chain(false);
        swapped.insts[0] = crate::netlist::inst("u1", "and2x2");
        let ev = ["swap_before|u1|and2|and2x2|A=a=;B=b=;Y=n1=u1/Y", "swap_after|u1|A=a=;B=b=;Y=n1=u1/Y"].map(String::from);
        let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), Some(&pins)).unwrap();
        // the arcs cached first: the swap must clear the entries of the edges it keeps
        g.cache_arc_sets();
        let of_u1 = |g: &Graph<'_>| (0..g.vertices.len()).filter_map(|v| g.vname(v).strip_prefix("u1/").map(|p| (p.to_string(), v))).collect::<Vec<_>>();
        let before = of_u1(&g);
        g.apply_edits(&ev, Arc::new(swapped.clone()), Some(&pins)).expect("the swap is made in place");
        assert_eq!(of_u1(&g), before, "the instance keeps its vertices and their ids");
        assert!((0..g.vertices.len()).filter(|&v| g.vname(v).starts_with("u1/")).all(|v| g.vertices[v].cell.as_deref() == Some("and2x2")));
        let fresh = Graph::build_with_pins(&libs, &swapped, Some(&pins)).unwrap();
        assert_eq!(g.differs_from_build(&fresh), None);
        // a pin the new master lacks is still refused
        let narrow: HashMap<String, Vec<String>> = [("and2".to_string(), terms(&["A", "B", "Y"])), ("and2x2".to_string(), terms(&["A", "Y"])), ("buf".to_string(), terms(&["A", "Y"]))].into();
        let mut h = Graph::build_shared(&libs, Arc::new(chain(false)), Some(&narrow)).unwrap();
        assert!(matches!(h.apply_edits(&ev, Arc::new(swapped), Some(&narrow)), Err(NotInPlace::Event(_))));
    }

    /// Rule (`Sta::replaceCellBefore` at the b6cfa691 pin, OpenSTA `77cc7e1`): a swap to a cell
    /// whose arcs do not correspond deletes the gate edges out of the instance's OUTPUT pins as well
    /// as its inputs, so an arc from one output to another (Q -> QN) is deleted with the rest and
    /// made once from the new cell. Before it the output's edges were kept and made again: the swap
    /// was refused here. Now it is made in place, the graph equals a fresh build, one Q -> QN edge.
    #[test]
    fn a_swap_deletes_and_remakes_an_arc_between_two_outputs() {
        let arc = |from: &str, d: &str| format!(r#"timing () {{ related_pin : "{from}"; timing_sense : positive_unate;
            cell_rise (scalar) {{ values ("{d}"); }} rise_transition (scalar) {{ values ("0.1"); }}
            cell_fall (scalar) {{ values ("{d}"); }} fall_transition (scalar) {{ values ("0.1"); }} }}"#);
        let src = format!(
            r#"library (t) {{ time_unit : "1ns"; capacitive_load_unit (1, pf);
              cell (dq) {{ pin (A) {{ direction : input; capacitance : 0.001; }}
                pin (Q) {{ direction : output; function : "A"; {} }}
                pin (QN) {{ direction : output; function : "!Q"; {} }} }}
              cell (dq2) {{ pin (A) {{ direction : input; capacitance : 0.001; }}
                pin (Q) {{ direction : output; function : "A"; {} }}
                pin (QN) {{ direction : output; function : "!Q"; {} {} }} }} }}"#,
            arc("A", "0.1"), arc("Q", "0.1"), arc("A", "0.2"), arc("Q", "0.2"), arc("A", "0.3"));
        let libs = [Library::read(&crate::liberty_parse::parse(&src).unwrap()).unwrap()];
        let design = |cell: &str| {
            let pin = |p: &str| Conn::Inst(0, p.into());
            Netlist {
                insts: vec![crate::netlist::inst("u1", cell)],
                ports: vec![("a".into(), PortDir::Input), ("q".into(), PortDir::Output), ("qn".into(), PortDir::Output)],
                nets: vec![
                    Net { name: "a".into(), pins: vec![pin("A"), Conn::Port(0)] }.into(),
                    Net { name: "q".into(), pins: vec![pin("Q"), Conn::Port(1)] }.into(),
                    Net { name: "qn".into(), pins: vec![pin("QN"), Conn::Port(2)] }.into(),
                ],
            }
        };
        let ev = ["swap_before|u1|dq|dq2|A=a=;Q=q=u1/Q;QN=qn=u1/QN", "swap_after|u1|A=a=;Q=q=u1/Q;QN=qn=u1/QN"].map(String::from);
        let mut g = Graph::build_shared(&libs, Arc::new(design("dq")), None).unwrap();
        g.apply_edits(&ev, Arc::new(design("dq2")), None).expect("the swap is made in place");
        let swapped = design("dq2");
        let fresh = Graph::build(&libs, &swapped).unwrap();
        assert_eq!(g.differs_from_build(&fresh), None);
        let (q, qn) = (g.index()["u1/Q"], g.index()["u1/QN"]);
        let q_to_qn = g.out_edges[q].iter().filter(|&&e| g.edges[e].to == qn).count();
        assert_eq!(q_to_qn, 1, "the output-to-output arc made once");
    }

    /// Rule (`Graph::makePinVertices`: a bidirect top-level port is two vertices, load then
    /// driver, under one name): a design's inout pad alone on its net does not stop an edit
    /// elsewhere being made in place — the graph still equals a fresh build — while an edit that
    /// names the port is not made in place (the name index holds one of its two vertices).
    #[test]
    fn a_bidirect_port_does_not_stop_an_edit_elsewhere() {
        let libs = libs();
        let with_pad = |buffered: bool| {
            let mut nl = chain(buffered);
            nl.ports.push(("io".into(), PortDir::Inout));
            nl.nets.push(Net { name: "io".into(), pins: vec![Conn::Port(4)] }.into());
            nl
        };
        let mut g = Graph::build_shared(&libs, Arc::new(with_pad(false)), None).unwrap();
        // the pad's net sits after n1 in the buffered netlist only if appended last: keep it last
        let mut next = with_pad(false);
        next.insts.push(crate::netlist::inst("buf1", "buf"));
        Arc::make_mut(&mut next.nets[2]).pins = vec![Conn::Inst(0, "Y".into()), Conn::Inst(2, "A".into())];
        next.nets.push(Net { name: "n2".into(), pins: vec![Conn::Inst(2, "Y".into()), Conn::Inst(1, "A".into())] }.into());
        g.apply_edits(&insertion(), Arc::new(next.clone()), None).unwrap();
        let fresh = Graph::build(&libs, &next).unwrap();
        assert_eq!(g.differs_from_build(&fresh), None);
        let mut h = Graph::build_shared(&libs, Arc::new(with_pad(false)), None).unwrap();
        let named = ["bterm_connect|io|n1|u1/Y,u2/A,io".to_string()];
        assert!(matches!(h.apply_edits(&named, Arc::new(with_pad(false)), None), Err(NotInPlace::Event(_))));
    }

    /// Rule (the reference's network is edited, never copied): with the order held, the slots an
    /// edit replaced or appended patch the graph's own netlist; the result is the next netlist,
    /// the graph equals a fresh build of it, and the caller's netlist is left as it was.
    #[test]
    fn a_held_edit_patches_its_slots_and_matches_a_fresh_build() {
        let libs = libs();
        let first = Arc::new(chain(false));
        let mut g = Graph::build_shared(&libs, first.clone(), None).unwrap();
        let next = chain(true);
        let slots = SlotDelta { insts: vec![2], nets: vec![2, 5] };
        g.apply_edits_held(&insertion(), &next, &slots, None).unwrap();
        assert_eq!(*g.netlist, next, "the patched slots give the next netlist");
        assert_eq!(*first, chain(false), "the netlist the graph was built from is not written");
        let fresh = Graph::build(&libs, &next).unwrap();
        assert_eq!(g.differs_from_build(&fresh), None);
        assert!(edge(&g, "buf1/Y", "u2/A").is_some());
    }

    /// Rule (an edit replaces nets in their slots or appends them; a rename moves a NAME, not a
    /// slot): the slot map kept across edits answers as a pass over every net — after an append,
    /// and after two slots trade names (both stale in the map: found by the pass).
    #[test]
    fn the_kept_net_slots_answer_as_a_pass_over_every_net() {
        let libs = libs();
        let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), None).unwrap();
        let names = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<std::collections::HashSet<String>>();
        assert_eq!(g.named_net_slots(&names(&["n1", "y"]), 5, true), vec![2, 4]);
        g.netlist = NetlistRef::Shared(Arc::new(chain(true)));
        assert_eq!(g.named_net_slots(&names(&["n2", "n1"]), 5, true), vec![2, 5], "an appended net enters the map");
        let mut traded = chain(true);
        Arc::make_mut(&mut traded.nets[2]).name = "n2".into();
        Arc::make_mut(&mut traded.nets[5]).name = "n1".into();
        g.netlist = NetlistRef::Shared(Arc::new(traded));
        assert_eq!(g.named_net_slots(&names(&["n1"]), 6, true), vec![5]);
        assert_eq!(g.named_net_slots(&names(&["n2"]), 6, true), vec![2]);
        // a name the map never held, at a slot below the old count; a name on no net has no slot
        let mut moved = chain(true);
        Arc::make_mut(&mut moved.nets[3]).name = "fresh".into();
        g.netlist = NetlistRef::Shared(Arc::new(moved));
        assert_eq!(g.named_net_slots(&names(&["fresh", "nowhere", "n1"]), 6, true), vec![2, 3], "n1 back at 2: its kept slot 5 is stale");
    }

    /// Rule: an entry the next netlist shares with the graph's (the same allocation) is the same
    /// entry; one it replaced is compared by name, so a replaced instance of another name is still
    /// a move.
    #[test]
    fn a_replaced_instance_of_another_name_is_a_move() {
        let libs = libs();
        let old = Arc::new(chain(false));
        let g = Graph::build_shared(&libs, old.clone(), None).unwrap();
        let mut next = (*old).clone();
        assert!(g.check_extends(&next, &[]).is_ok(), "every entry shared");
        next.insts[1] = crate::netlist::inst("u9", "and2");
        assert!(matches!(g.check_extends(&next, &[]), Err(NotInPlace::Netlist(_))));
    }

    /// Rule (odb `dbTable::create` takes the LAST freed id and `dbBlock` iterates by id, so after a
    /// deletion a new instance and its net land mid-order; OpenSTA `Graph::makeVertex` takes the
    /// vertex table's next id, and its `VertexIterator` walks the network, not the table): the
    /// buffer's vertices are appended, the instance and net indices the old vertices hold move up
    /// past the insertion, and the graph equals a fresh build of the new netlist modulo ids.
    #[test]
    fn a_buffer_at_a_reused_id_lands_mid_order_and_the_indices_move_up() {
        let libs = libs();
        let pin = |i: usize, p: &str| Conn::Inst(i, p.into());
        let old = chain(false);
        let mut g = Graph::build_shared(&libs, Arc::new(old.clone()), None).unwrap();
        let nv = g.vertices.len();
        let mut nl = old;
        nl.insts.insert(1, crate::netlist::inst("buf1", "buf"));
        Arc::make_mut(&mut nl.nets[2]).pins = vec![pin(0, "Y"), pin(1, "A")];
        nl.nets.insert(3, Net { name: "n2".into(), pins: vec![pin(1, "Y"), pin(2, "A")] }.into());
        for net in &mut nl.nets[4..6] {
            for c in &mut Arc::make_mut(net).pins {
                if let Conn::Inst(i, _) = c {
                    *i += 1;
                }
            }
        }
        let nl = Arc::new(nl);
        g.apply_edits(&insertion(), nl.clone(), None).unwrap();
        assert_eq!(g.vname(nv), "buf1/A", "the buffer's vertices are appended");
        assert!(matches!(g.vertices[nv].conn, Conn::Inst(1, _)), "and hold its mid-order index");
        let u2y = (0..g.vertices.len()).position(|v| g.vname(v) == "u2/Y").unwrap();
        assert!(matches!(g.vertices[u2y].conn, Conn::Inst(2, _)), "u2 moved up one");
        assert_eq!(g.vertex_net[u2y], Some(5), "y moved up one");
        let fresh = Graph::build_shared(&libs, nl, None).unwrap();
        assert_eq!(g.differs_from_build(&fresh), None);
    }

    /// Rule (as above, with `swapNetNames`, which raises no callback): a buffer at an output port,
    /// its instance first in the order and its net inserted BEFORE the port's net, the two names
    /// traded — the port's old slot now carries the new name. Every pin of a net the edits named
    /// is read again by name; the rest move up by slot; a fresh build agrees.
    #[test]
    fn a_port_buffer_mid_order_with_traded_names_matches_a_fresh_build() {
        let libs = libs();
        let pin = |i: usize, p: &str| Conn::Inst(i, p.into());
        let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), None).unwrap();
        let nl = Netlist {
            insts: vec![crate::netlist::inst("obuf", "buf"), crate::netlist::inst("u1", "and2"), crate::netlist::inst("u2", "and2")],
            ports: chain(false).ports,
            nets: vec![
                Net { name: "a".into(), pins: vec![pin(1, "A"), Conn::Port(0)] }.into(),
                Net { name: "b".into(), pins: vec![pin(1, "B"), Conn::Port(1)] }.into(),
                Net { name: "y".into(), pins: vec![pin(2, "Y"), pin(0, "A")] }.into(),
                Net { name: "n1".into(), pins: vec![pin(1, "Y"), pin(2, "A")] }.into(),
                Net { name: "c".into(), pins: vec![pin(2, "B"), Conn::Port(2)] }.into(),
                Net { name: "net9".into(), pins: vec![pin(0, "Y"), Conn::Port(3)] }.into(),
            ],
        };
        let ev = [
            "inst_create|obuf|buf",
            "net_create|net9",
            "iterm_disconnect|u2/Y|y|u2/Y,y",
            "iterm_connect|u2/Y|net9|u2/Y",
            "iterm_connect|obuf/A|net9|u2/Y,obuf/A",
            "iterm_connect|obuf/Y|y|y,obuf/Y",
        ]
        .map(String::from);
        let nl = Arc::new(nl);
        g.apply_edits(&ev, nl.clone(), None).unwrap();
        let fresh = Graph::build_shared(&libs, nl, None).unwrap();
        assert_eq!(g.differs_from_build(&fresh), None);
    }

    /// Rule (`swapNetNames` raises no callback): a name traded from a net no edit named onto a
    /// new one is not the old net — a net found by name is taken only with the same pins; else the
    /// edit is refused (or, kept in place, equals a fresh build).
    #[test]
    fn a_name_traded_from_a_net_no_edit_named_is_not_taken_by_name() {
        let libs = libs();
        let pin = |i: usize, p: &str| Conn::Inst(i, p.into());
        let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), None).unwrap();
        let nl = Netlist {
            insts: vec![crate::netlist::inst("ibuf", "buf"), crate::netlist::inst("u1", "and2"), crate::netlist::inst("u2", "and2")],
            ports: chain(false).ports,
            nets: vec![
                Net { name: "a".into(), pins: vec![pin(1, "A"), Conn::Port(0)] }.into(),
                Net { name: "b".into(), pins: vec![pin(1, "B"), Conn::Port(1)] }.into(),
                Net { name: "n1".into(), pins: vec![pin(1, "Y"), pin(2, "A")] }.into(),
                Net { name: "c".into(), pins: vec![pin(0, "Y")] }.into(),
                Net { name: "net8".into(), pins: vec![pin(2, "B"), Conn::Port(2)] }.into(),
                Net { name: "y".into(), pins: vec![pin(2, "Y"), Conn::Port(3)] }.into(),
            ],
        };
        let ev = ["inst_create|ibuf|buf", "net_create|net8", "iterm_connect|ibuf/Y|net8|ibuf/Y"].map(String::from);
        let nl = Arc::new(nl);
        if g.apply_edits(&ev, nl.clone(), None).is_ok() {
            let fresh = Graph::build_shared(&libs, nl, None).unwrap();
            assert_eq!(g.differs_from_build(&fresh), None);
        }
    }

    /// Rule: a net no edit named that is not where the insertion puts it is a move, not an
    /// insertion — refused, so the caller builds again.
    #[test]
    fn an_unnamed_net_out_of_place_is_refused() {
        let libs = libs();
        let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), None).unwrap();
        let mut nl = chain(false);
        nl.nets.insert(1, Net { name: "stray".into(), pins: vec![] }.into());
        assert!(matches!(g.apply_edits(&[], Arc::new(nl), None), Err(NotInPlace::Netlist(_))));
    }

    /// A chain of four buffers, in1 → b1 → b2 → b3 → b4 → out1, and the events of one removed, in the
    /// order the traced reference reports them.
    fn buffers() -> Netlist {
        let pin = |i: usize, p: &str| Conn::Inst(i, p.into());
        Netlist {
            insts: (1..=4).map(|i| crate::netlist::inst(format!("b{i}"), "buf")).collect(),
            ports: vec![("in1".into(), PortDir::Input), ("out1".into(), PortDir::Output)],
            nets: vec![
                Net { name: "in1".into(), pins: vec![pin(0, "A"), Conn::Port(0)] }.into(),
                Net { name: "n1".into(), pins: vec![pin(0, "Y"), pin(1, "A")] }.into(),
                Net { name: "n2".into(), pins: vec![pin(1, "Y"), pin(2, "A")] }.into(),
                Net { name: "n3".into(), pins: vec![pin(2, "Y"), pin(3, "A")] }.into(),
                Net { name: "out1".into(), pins: vec![pin(3, "Y"), Conn::Port(1)] }.into(),
            ],
        }
    }

    fn removal(b: &str, from: &str, net: &str, load: &str) -> Vec<String> {
        vec![
            format!("iterm_disconnect|{b}/A|in1|{from},{b}/A"),
            format!("iterm_disconnect|{b}/Y|{net}|{b}/Y,{load}"),
            format!("iterm_disconnect|{load}|{net}|{load}"),
            format!("iterm_connect|{load}|in1|{from},{load}"),
            format!("net_destroy|{net}|"),
            format!("iterm_destroy|{b}/VSS|"),
            format!("iterm_destroy|{b}/VDD|"),
            format!("iterm_destroy|{b}/Y|"),
            format!("iterm_destroy|{b}/A|"),
            format!("inst_destroy|{b}"),
        ]
    }

    /// `b1` and `b2` removed (two batches, as two commands), the netlist keeping their slots empty.
    fn two_removed<'l>(libs: &'l [Library]) -> (Graph<'l>, Netlist) {
        let mut g = Graph::build_shared(libs, Arc::new(buffers()), None).unwrap();
        let mut nl = buffers();
        for (k, (b, net, load)) in [("b1", "n1", "b2/A"), ("b2", "n2", "b3/A")].into_iter().enumerate() {
            nl.insts[k] = crate::netlist::inst("", "");
            nl.nets[k + 1] = Net::default().into();
            Arc::make_mut(&mut nl.nets[0]).pins = vec![Conn::Inst(k + 1, "A".into()), Conn::Port(0)];
            g.apply_edits_held(&removal(b, "in1", net, load), &nl, &SlotDelta { insts: vec![k], nets: vec![0, k + 1] }, None).unwrap();
        }
        (g, nl)
    }

    /// Rule (the reference's object tables: `destroy` puts an id at the head of the free list, `make`
    /// takes the head, and the list lives as long as the graph): a removed buffer's output vertex is
    /// freed before its input's, its arc with the output's; a buffer made by a LATER command takes
    /// the last freed ids. Ids as a traced reference run printed them for this design and these
    /// commands (less one: its ids start at 1).
    #[test]
    fn a_buffer_made_after_removals_takes_the_last_freed_ids() {
        let libs = libs();
        let (mut g, mut nl) = two_removed(&libs);
        assert_eq!((g.free_vertices.as_slice(), g.free_edges.as_slice()), (&[3, 2, 5, 4][..], &[4, 0, 5, 1][..]));
        assert_eq!((g.live_vertices(), g.live_edges()), (6, 5));
        nl.insts.push(crate::netlist::inst("nb1", "buf"));
        Arc::make_mut(&mut nl.nets[3]).pins = vec![Conn::Inst(2, "Y".into()), Conn::Inst(4, "A".into())];
        nl.nets.push(Net { name: "nn".into(), pins: vec![Conn::Inst(4, "Y".into()), Conn::Inst(3, "A".into())] }.into());
        let ev = ["inst_create|nb1|buf", "net_create|nn", "iterm_connect|nb1/A|n3|b3/Y,b4/A,nb1/A", "iterm_disconnect|b4/A|n3|b3/Y,b4/A,nb1/A", "iterm_connect|b4/A|nn|b4/A", "iterm_connect|nb1/Y|nn|b4/A,nb1/Y"].map(String::from);
        g.apply_edits_held(&ev, &nl, &SlotDelta { insts: vec![4], nets: vec![3, 5] }, None).unwrap();
        let at = |n: &str| g.index()[n];
        assert_eq!((at("nb1/A"), at("nb1/Y")), (4, 5), "the last freed vertex id goes to the input, the one before to the output");
        assert_eq!((edge(&g, "nb1/A", "nb1/Y"), edge(&g, "b3/Y", "nb1/A"), edge(&g, "nb1/Y", "b4/A")), (Some(1), Some(5), Some(7)));
        assert_eq!((g.free_vertices.as_slice(), g.free_edges.as_slice()), (&[3, 2][..], &[4, 0][..]), "b1's are still free");
    }

    /// Rule (`Sim::logicValue` is looked up by pin, so what is constant is the map's answer for
    /// the pin as it is now): the per-vertex table answers only while the constants are the map it
    /// was made from — an insert, a removal or a new map is answered by name.
    #[test]
    fn the_constant_table_follows_the_constants() {
        let libs = libs();
        let nl = chain(false);
        let mut g = Graph::build(&libs, &nl).unwrap();
        g.sdc.constants.insert("u1/A".into(), false);
        g.cache_constants();
        let at = |g: &Graph<'_>, n: &str| g.is_constant(g.index()[n]);
        assert!(at(&g, "u1/A") && !at(&g, "u2/A"));
        g.sdc.constants.insert("u2/A".into(), true);
        assert!(at(&g, "u2/A"), "an insert after the table");
        g.sdc.constants.remove("u1/A");
        assert!(!at(&g, "u1/A"), "a removal after the table");
        g.cache_constants();
        assert_eq!(g.stale_constant_table(), None);
        g.sdc.constants = HashMap::from([("u1/B".to_string(), true)]).into();
        assert!(at(&g, "u1/B") && !at(&g, "u2/A"), "a new map");
        let kept = g.sdc.constants.clone();
        g.cache_constants();
        g.sdc.constants = kept;
        assert!(at(&g, "u1/B") && !at(&g, "u2/A"), "an equal map put back: by name, still right");
    }

    /// Rule (`deleteVertex`, then `makeVertex` takes the freed id): a pin made on a freed id is
    /// constant by its own name, not by the freed pin's.
    #[test]
    fn a_reused_vertex_id_is_not_constant_by_the_freed_pin() {
        let libs = libs();
        let mut g = Graph::build_shared(&libs, Arc::new(buffers()), None).unwrap();
        g.sdc.constants = ["b1/A", "b1/Y", "b2/A", "b2/Y"].into_iter().map(|p| (p.to_string(), false)).collect();
        g.cache_constants();
        let mut nl = buffers();
        for (k, (b, net, load)) in [("b1", "n1", "b2/A"), ("b2", "n2", "b3/A")].into_iter().enumerate() {
            nl.insts[k] = crate::netlist::inst("", "");
            nl.nets[k + 1] = Net::default().into();
            Arc::make_mut(&mut nl.nets[0]).pins = vec![Conn::Inst(k + 1, "A".into()), Conn::Port(0)];
            g.apply_edits_held(&removal(b, "in1", net, load), &nl, &SlotDelta { insts: vec![k], nets: vec![0, k + 1] }, None).unwrap();
        }
        nl.insts.push(crate::netlist::inst("nb1", "buf"));
        Arc::make_mut(&mut nl.nets[3]).pins = vec![Conn::Inst(2, "Y".into()), Conn::Inst(4, "A".into())];
        nl.nets.push(Net { name: "nn".into(), pins: vec![Conn::Inst(4, "Y".into()), Conn::Inst(3, "A".into())] }.into());
        let ev = ["inst_create|nb1|buf", "net_create|nn", "iterm_connect|nb1/A|n3|b3/Y,b4/A,nb1/A", "iterm_disconnect|b4/A|n3|b3/Y,b4/A,nb1/A", "iterm_connect|b4/A|nn|b4/A", "iterm_connect|nb1/Y|nn|b4/A,nb1/Y"].map(String::from);
        g.apply_edits_held(&ev, &nl, &SlotDelta { insts: vec![4], nets: vec![3, 5] }, None).unwrap();
        let (a, y) = (g.index()["nb1/A"], g.index()["nb1/Y"]);
        assert!(!g.is_constant(a) && !g.is_constant(y), "nb1 on b2's freed ids is not constant");
        assert_eq!(g.stale_constant_table(), None);
    }

    /// Rule (`deleteVertex` clears the vertex): an id's next pin starts with nothing of the last one's —
    /// what the graph keeps by vertex id goes with the pin.
    #[test]
    fn a_freed_vertex_id_keeps_nothing_of_its_pin() {
        let libs = libs();
        let mut g = Graph::build_shared(&libs, Arc::new(buffers()), None).unwrap();
        let v = g.index()["b1/A"];
        g.slew[v] = [[3.0; 2]; 2];
        g.slew_limit.insert(v, 1.0);
        g.slew_annotated.insert(v, crate::graph::slew_annotation(&[0, 1], &[0, 1], 1.0));
        g.pin_cap_cell.insert(v, (0, "buf".into()));
        g.ideal_clock.insert(v);
        g.ideal_clock_slew.insert(v, [[1.0; 2]; 2]);
        g.clamped.push(v);
        let mut nl = buffers();
        nl.insts[0] = crate::netlist::inst("", "");
        nl.nets[1] = Net::default().into();
        Arc::make_mut(&mut nl.nets[0]).pins = vec![Conn::Inst(1, "A".into()), Conn::Port(0)];
        g.apply_edits_held(&removal("b1", "in1", "n1", "b2/A"), &nl, &SlotDelta { insts: vec![0], nets: vec![0, 1] }, None).unwrap();
        assert!(g.is_free_vertex(v) && !g.index().contains_key("b1/A"));
        assert_eq!(g.slew[v], [[0.0; 2]; 2]);
        assert!(g.slew_limit.is_empty() && g.slew_annotated.is_empty() && g.pin_cap_cell.is_empty() && g.ideal_clock.is_empty() && g.ideal_clock_slew.is_empty() && g.clamped.is_empty());
    }

    /// Rule: a graph with free ids times as a fresh build of the design does — whole passes visit the
    /// free ids (an input on no net, an edge in no list) and find nothing there.
    #[test]
    fn a_graph_with_free_ids_times_as_a_fresh_build() {
        let libs = libs();
        let (mut g, nl) = two_removed(&libs);
        let mut closed = nl.clone();
        closed.insts.drain(..2);
        closed.nets.retain(|n| !n.name.is_empty());
        for n in &mut closed.nets {
            for c in &mut Arc::make_mut(n).pins {
                if let Conn::Inst(i, _) = c {
                    *i -= 2;
                }
            }
        }
        let mut fresh = Graph::build(&libs, &closed).unwrap();
        assert_eq!(g.differs_from_build(&fresh), None);
        let none = HashMap::new();
        g.find_delays(&none, None).unwrap();
        fresh.find_delays(&none, None).unwrap();
        let of = |g: &Graph<'_>| {
            let l = g.levels().unwrap();
            let mut s: Vec<String> = g.index().iter().map(|(n, &v)| format!("{n} {:?} {}", g.slew[v], l[v])).collect();
            s.sort();
            s
        };
        assert_eq!(of(&g), of(&fresh));
        assert_eq!(of(&g).len(), 6);
        // a timer's values by name, whole, out of one and into the other, both ways
        let delays = |g: &Graph<'_>| {
            let mut d: Vec<String> = (0..g.edges.len()).filter(|&e| !g.is_free_edge(e)).map(|e| format!("{:?} {:?}", crate::incr::IncTimer::edge_key(g, e), g.delay[e])).collect();
            d.sort();
            d
        };
        let (timed, timed_delays) = (of(&fresh), delays(&fresh));
        assert!(timed_delays.len() == 5 && timed_delays.iter().any(|d| !d.contains("[[0.0, 0.0], [0.0, 0.0]]")), "{timed_delays:?}");
        for from_free in [true, false] {
            let (src, dst) = if from_free { (&g, &mut fresh) } else { (&fresh, &mut g) };
            let mut t = crate::incr::IncTimer::default();
            t.export(src);
            assert_eq!(t.slews_len(), 6, "a value per pin, none for a free id");
            dst.slew.iter_mut().for_each(|s| *s = [[9.0; 2]; 2]);
            dst.delay.iter_mut().flatten().for_each(|d| *d = [9.0; 2]);
            t.import(dst);
            assert_eq!((of(dst), delays(dst)), (timed.clone(), timed_delays.clone()), "from the one with free ids: {from_free}");
        }
    }

    /// Rule (`Sta::deleteNetBefore`: each pin still on the net is disconnected): a net deleted with
    /// its pins on it takes their wire edges along.
    #[test]
    fn a_net_deleted_with_pins_on_it_disconnects_them() {
        let libs = libs();
        let mut g = Graph::build_shared(&libs, Arc::new(buffers()), None).unwrap();
        let mut nl = buffers();
        nl.nets[2] = Net::default().into();
        g.apply_edits_held(&["net_destroy|n2|b2/Y,b3/A".to_string()], &nl, &SlotDelta { insts: vec![], nets: vec![2] }, None).unwrap();
        assert_eq!((edge(&g, "b2/Y", "b3/A"), g.live_edges()), (None, 8));
        let (y, a) = (g.index()["b2/Y"], g.index()["b3/A"]);
        assert_eq!((g.vertex_net[y], g.vertex_net[a]), (None, None));
    }

    /// A held netlist's slot may be emptied only by a deletion the batch reports: one emptied without
    /// it, or holding another instance, is refused — the vertices name their instance by slot.
    #[test]
    fn a_slot_changed_without_a_deletion_is_refused() {
        let libs = libs();
        for name in ["", "other"] {
            let mut g = Graph::build_shared(&libs, Arc::new(buffers()), None).unwrap();
            let mut nl = buffers();
            nl.insts[0] = crate::netlist::inst(name, "buf");
            let r = g.apply_edits_held(&[], &nl, &SlotDelta { insts: vec![0], nets: vec![] }, None);
            assert_eq!(r, Err(NotInPlace::Netlist("an instance moved".into())), "{name:?}");
        }
    }

    /// Rule (`Sta::disconnectPinBefore`: the edge's id goes on the free list and the graph stands): a
    /// load disconnected and never reconnected leaves its id free for the next edge made.
    #[test]
    fn an_edge_id_left_free_by_one_batch_is_taken_by_the_next() {
        let libs = libs();
        let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), None).unwrap();
        let lost = edge(&g, "u1/Y", "u2/A").unwrap();
        let mut nl = chain(false);
        Arc::make_mut(&mut nl.nets[2]).pins.pop();
        g.apply_edits(&["iterm_disconnect|u2/A|n1|u1/Y,u2/A".to_string()], Arc::new(nl), None).unwrap();
        assert!(g.is_free_edge(lost) && g.free_edges.as_slice() == [lost]);
        g.apply_edits(&["iterm_connect|u2/A|n1|u1/Y,u2/A".to_string()], Arc::new(chain(false)), None).unwrap();
        assert_eq!(edge(&g, "u1/Y", "u2/A"), Some(lost));
        assert!(g.free_edges.is_empty());
    }

    /// Rule (a bidirect pin is two vertices of one name, its driver and its load): the comparison
    /// with a fresh build matches a vertex by name AND side — two builds of a pad compare equal.
    #[test]
    fn a_bidirect_pin_compares_by_name_and_side() {
        const PAD: &str = r#"library (p) {
          time_unit : "1ns"; capacitive_load_unit (1, pf);
          cell (pad) {
            pin (A) { direction : input; capacitance : 0.001; }
            pin (PAD) { direction : inout; capacitance : 0.001; function : "A";
              timing () { related_pin : "A"; timing_sense : positive_unate;
                cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("1.0"); }
                cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("1.0"); } }
            }
          }
        }"#;
        let libs = [Library::read(&crate::liberty_parse::parse(PAD).unwrap()).unwrap()];
        let nl = Netlist {
            insts: vec![crate::netlist::inst("p1", "pad")],
            // the build times a bidirect pin on no net only (the pads repair_design passes over)
            ports: vec![("a".into(), PortDir::Input)],
            nets: vec![Net { name: "a".into(), pins: vec![Conn::Inst(0, "A".into()), Conn::Port(0)] }.into()],
        };
        let (g, f) = (Graph::build(&libs, &nl).unwrap(), Graph::build(&libs, &nl).unwrap());
        assert_eq!((0..g.vertices.len()).filter(|&v| g.vname(v) == "p1/PAD").count(), 2, "the pad pin is two vertices");
        assert_eq!(g.differs_from_build(&f), None);
    }

    /// Rule: the database appends what it makes; a netlist whose existing nets moved is refused.
    #[test]
    fn a_moved_net_is_refused() {
        let libs = libs();
        let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), None).unwrap();
        let mut nl = chain(false);
        nl.nets.swap(0, 1);
        assert!(matches!(g.apply_edits(&[], Arc::new(nl), None), Err(NotInPlace::Netlist(_))));
    }

    /// Rule (`swapNetNames` after `createNet`, no callback for either name): a net whose name went
    /// to a net appended since keeps its slot and its vertices — the graph stands, as built.
    #[test]
    fn a_net_renamed_to_an_appended_one_keeps_its_slot() {
        let libs = libs();
        let mut g = Graph::build_shared(&libs, Arc::new(chain(false)), None).unwrap();
        let mut nl = chain(false);
        Arc::make_mut(&mut nl.nets[4]).name = "n2".into();
        nl.nets.push(Net { name: "y".into(), pins: vec![] }.into());
        let nl = Arc::new(nl);
        g.apply_edits(&[], nl.clone(), None).unwrap();
        let fresh = Graph::build_shared(&libs, nl, None).unwrap();
        assert_eq!(g.differs_from_build(&fresh), None);
    }
}

#[cfg(test)]
#[path = "edit_contract.rs"]
mod edit_contract;
