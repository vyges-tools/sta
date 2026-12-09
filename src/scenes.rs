//! The scenes of one design over ONE graph structure, as the reference times them.
//!
//! 🔑 The reference has one `Graph` for every scene: its vertices, edges, edge lists, levels, loop
//! breaking and name lookups exist once, and only the slews (`ap_index * 2 + rf` per vertex) and
//! the arc delays (`arc * ap_count + ap` per edge) are kept per analysis point. Its edges are the
//! LINK cell's arc sets (`makeInstanceEdges` on the network's cell); a scene times an edge through
//! `TimingArc::sceneArc`, the set of the same key in the scene's cell (`makeSceneMap`:
//! `findTimingArcSet`, arcs paired in order when `TimingArc::equiv`).
//!
//! Here a scene is a [`Graph`] VIEW: the structure is `Arc`-shared between the views (no copy),
//! each view has its scene's libraries, an arc-set map ([`SceneSets`]) where its cells list their
//! sets in another order than the link cells, and its own per-scene arrays. A view equals a fresh
//! build of its scene wherever the two libraries list every cell's sets in the same order; where
//! they do not, the view's edges follow the LINK order, as the reference's do (the ASAP7 FF
//! corner lists the XOR/XNOR/half-adder sets in another order than the SS link corner).
//!
//! Edits are made ONCE ([`apply_edits`]), through the link view; the other views replay the
//! edit's per-scene array writes ([`ArrayOp`]).
use std::collections::HashMap;
use std::sync::Arc;

use crate::graph::{Graph, NotInPlace, SlewAnnotation};
use crate::liberty::{ArcSet, Cell, Library, MAX};

/// One per-scene array write of an edit, in the order the edit made it: what each view other
/// than the editing one replays on its own slews and delays.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArrayOp {
    /// `makeVertex`: vertex `.0` made (at a freed id or appended), its slews 0.
    Vertex(usize),
    /// `deleteVertex`: vertex `.0`'s id free; nothing kept by it stands.
    DeleteVertex(usize),
    /// `makeEdge`: edge `.0` made (at a freed id or appended) with `.1` delay rows, all 0.
    Edge(usize, usize),
    /// `deleteEdge`: edge `.0`'s delays gone, its id free.
    DeleteEdge(usize),
}

/// `LibertyCell::findTimingArcSet(key)`: the scene cell's set with the link set's key — from,
/// to, role and `when` — whose arcs pair with the key's in order (`TimingArc::equiv`: the same
/// transitions; the sdf conditions are not read, `when` compares as text). The first such set.
pub fn find_timing_arc_set(key: &ArcSet, cell: &Cell) -> Option<usize> {
    cell.arc_sets.iter().position(|s| {
        s.from == key.from && s.to == key.to && s.role == key.role && s.cond == key.cond && s.arcs.len() == key.arcs.len() && s.arcs.iter().zip(&key.arcs).all(|(a, b)| a.from_rf == b.from_rf && a.to_rf == b.to_rf)
    })
}

/// A scene's arc-set map (`LibertyLibrary::makeSceneMap`), kept only for the cells whose sets the
/// scene lists in another order than the link: per cell name, per library index, the scene's set
/// index for each link set index.
#[derive(Debug, Default)]
pub struct SceneSets {
    map: HashMap<String, Vec<(usize, Vec<usize>)>>,
}

impl SceneSets {
    /// The scene's set for the link set `set` of cell `name` in library `lib`.
    pub(crate) fn get(&self, lib: usize, name: &str, set: usize) -> usize {
        match self.map.get(name).and_then(|l| l.iter().find(|(x, _)| *x == lib)) {
            Some((_, sets)) => sets[set],
            None => set,
        }
    }

    /// The map from `link` libraries to `scene` libraries, or why the scene cannot time through the
    /// link structure: a cell in no library of the scene, or in another library position (the
    /// graph's vertices name a cell by its position), or a link set the scene cell has none of by
    /// key (the reference then times the link arc itself, Warning 1111 — not seen on any of our
    /// kits: refused until a case shows it).
    pub fn new(link: &[Library], scene: &[Library]) -> Result<SceneSets, String> {
        let mut map: HashMap<String, Vec<(usize, Vec<usize>)>> = HashMap::new();
        for (l, lib) in link.iter().enumerate() {
            for (name, c) in &lib.cells {
                // a cell's link library is the first holding it
                if link.iter().position(|x| x.cells.contains_key(name)) != Some(l) {
                    continue;
                }
                let Some(s) = scene.iter().position(|x| x.cells.contains_key(name)) else { return Err(format!("{name}: in no library of the scene")) };
                if s != l {
                    return Err(format!("{name}: in library {s} of the scene, {l} of the link"));
                }
                let sc = &scene[s].cells[name];
                let mut sets = Vec::with_capacity(c.arc_sets.len());
                for (k, key) in c.arc_sets.iter().enumerate() {
                    match find_timing_arc_set(key, sc) {
                        Some(i) => sets.push(i),
                        None => return Err(format!("{name}: the scene has no arc set {} -> {} ({k}) by key", key.from, key.to)),
                    }
                }
                if sets.iter().enumerate().any(|(k, &i)| k != i) {
                    map.entry(name.clone()).or_default().push((l, sets));
                }
            }
        }
        Ok(SceneSets { map })
    }

    /// No cell lists its sets in another order.
    pub fn is_identity(&self) -> bool {
        self.map.is_empty()
    }
}

/// One graph per scene, every one a view of `link`'s structure (`link` is scene `link_scene`'s
/// graph, built over the link libraries): `scenes[k]` is scene `k`'s libraries. `Err` hands
/// `link` back with the reason the scenes cannot share it ([`SceneSets::new`]); the caller builds
/// each scene on its own then.
#[allow(clippy::result_large_err)]
pub fn scene_views<'a>(link: Graph<'a>, link_scene: usize, scenes: &[&'a [Library]]) -> Result<Vec<Graph<'a>>, (Graph<'a>, String)> {
    if scenes.len() <= 1 {
        return Ok(vec![link]);
    }
    let mut maps = Vec::with_capacity(scenes.len());
    for (k, libs) in scenes.iter().enumerate() {
        if k == link_scene {
            maps.push(None);
            continue;
        }
        match SceneSets::new(link.libs, libs) {
            Ok(m) => maps.push((!m.is_identity()).then(|| Arc::new(m))),
            Err(why) => return Err((link, format!("scene {k}: {why}"))),
        }
    }
    // the name index made once, shared by every view
    link.index();
    let mut views: Vec<Option<Graph<'a>>> = scenes.iter().zip(maps).enumerate().map(|(k, (libs, m))| (k != link_scene).then(|| link.scene_view(libs, m))).collect();
    views[link_scene] = Some(link);
    Ok(views.into_iter().map(|v| v.expect("every scene has a view")).collect())
}

/// The netlist edits made ONCE on scene views `gs` (from [`scene_views`]): the other views let go
/// of the shared structure, `edit` makes the edits through the link view `gs[link_scene]` (which
/// then holds it alone, so nothing is copied), and each other view takes the edited structure
/// back and replays the edit's per-scene array writes. On `Err` the views are unusable (the
/// caller builds again), as one graph is after a failed edit.
///
/// Graphs that do not share the link view's structure (each scene built on its own, when
/// [`scene_views`] refused) are each edited by `edit`: their vertices name their own libraries'
/// positions, so the link's structure is not theirs to take.
pub fn apply_edits<'a>(gs: &mut [Graph<'a>], link_scene: usize, mut edit: impl FnMut(&mut Graph<'a>) -> Result<(), NotInPlace>) -> Result<(), NotInPlace> {
    if gs.len() <= 1 {
        return edit(&mut gs[0]);
    }
    if gs.iter().any(|g| !Arc::ptr_eq(&g.vertices, &gs[link_scene].vertices)) {
        return gs.iter_mut().try_for_each(edit);
    }
    for (k, g) in gs.iter_mut().enumerate() {
        if k != link_scene {
            g.detach();
        }
    }
    let (before, rest) = gs.split_at_mut(link_scene);
    let (link, after) = rest.split_first_mut().expect("the link scene is one of the views");
    link.array_ops = Some(Vec::new());
    let done = edit(link);
    let ops = link.array_ops.take().unwrap_or_default();
    // a failed edit: the views stay let go, unless the link kept its (part-edited) structure for
    // the values the views hold to be read back by name (`Graph::hold_failed`)
    if done.is_err() && !(link.hold_failed && !link.vertices.is_empty()) {
        return done;
    }
    for g in before.iter_mut().chain(after.iter_mut()) {
        g.reattach(link);
        replay(g, &ops);
    }
    done
}

/// `ops` made on a view's own slews and delays.
fn replay(g: &mut Graph<'_>, ops: &[ArrayOp]) {
    for op in ops {
        match *op {
            ArrayOp::Vertex(v) if v < g.slew.len() => g.slew[v] = [[0.0; 2]; 2],
            ArrayOp::Vertex(_) => g.slew.push([[0.0; 2]; 2]),
            ArrayOp::DeleteVertex(v) => g.forget_vertex(v),
            ArrayOp::Edge(e, rows) if e < g.delay.len() => g.delay[e] = vec![[0.0; 2]; rows],
            ArrayOp::Edge(_, rows) => g.delay.push(vec![[0.0; 2]; rows]),
            ArrayOp::DeleteEdge(e) => g.delay[e].clear(),
        }
    }
}

/// `Sta::setAnnotatedSlew(pin, mode, min_max, rf, slew)`: the pin annotated in its mode, `at`
/// naming the pin's vertex in EVERY scene of the mode (`(scene, vertex)`) — the annotation is the
/// mode's, so it holds in each of them and in no scene of another mode. Each scene's slews of
/// `rfs` × `mms` are written to the value at once, as the reference writes them into the graph;
/// the caller makes the vertex itself invalid (`delaysInvalidFrom(vertex)`: its fanout is re-timed
/// from it, not from its driver — OpenSTA `7eb891d`).
pub fn set_annotated_slew(gs: &mut [Graph<'_>], at: &[(usize, usize)], rfs: &[usize], mms: &[usize], value: f32) {
    for &(k, v) in at {
        let g = &mut gs[k];
        let a = g.slew_annotated.entry(v).or_insert([[None; 2]; 2]);
        for &rf in rfs {
            for &mm in mms {
                a[rf][mm] = Some(value);
                g.slew[v][rf][mm] = value;
            }
        }
    }
}

/// `Sta::unsetAnnotatedSlew(pin, mode, min_max, rf)`: the annotation of `rfs` × `mms` removed in
/// every scene of the mode (`at`, as [`set_annotated_slew`]). The slews stay as they are until the
/// caller re-times the vertex from its fanin (`delaysInvalidFromFanin`; a driver or root itself).
pub fn unset_annotated_slew(gs: &mut [Graph<'_>], at: &[(usize, usize)], rfs: &[usize], mms: &[usize]) {
    for &(k, v) in at {
        let g = &mut gs[k];
        if let Some(a) = g.slew_annotated.get_mut(&v) {
            for &rf in rfs {
                for &mm in mms {
                    a[rf][mm] = None;
                }
            }
            if a.iter().flatten().all(Option::is_none) {
                g.slew_annotated.remove(&v);
            }
        }
    }
}

/// A mode's annotations by pin name (`Sdc::annotated_slews_`) as graph `g`'s, by vertex — for a
/// graph made anew to carry them ([`Graph::slew_annotated`]); give it to every scene of the mode.
/// A name shared by two vertices (a bidirect pin's driver and load) annotates both, as the
/// reference applies a pin's annotation to each of its vertices.
pub fn mode_slew_annotations(g: &Graph<'_>, by_pin: &HashMap<String, SlewAnnotation>) -> HashMap<usize, SlewAnnotation> {
    if by_pin.is_empty() {
        return HashMap::new();
    }
    let index = g.index();
    if index.len() == g.vertices.len() {
        by_pin.iter().filter_map(|(name, &a)| index.get(name).map(|&v| (v, a))).collect()
    } else {
        (0..g.vertices.len()).filter_map(|v| by_pin.get(&g.vname(v)).map(|&a| (v, a))).collect()
    }
}

/// One mode's constraints over a scene set: ONE `Sdc` (the mode's, as the reference keeps it per
/// mode) and one SDC environment per scene (its libraries' drives, loads and units).
#[derive(Debug, Clone, PartialEq)]
pub struct SceneConstraints {
    pub sdc: crate::sdc::Sdc,
    pub envs: Vec<crate::graph::SdcEnv>,
    /// What the reading noted (each note once, in the order first seen).
    pub notes: Vec<String>,
}

/// The design a scene set's constraints are read against: a netlist, or a design with its
/// constant nets (`load::design`).
#[cfg(feature = "loom")]
#[derive(Debug, Clone, Copy)]
pub enum DesignRef<'d> {
    Netlist(&'d crate::netlist::Netlist),
    Design(&'d crate::load::Design),
}

/// A loom-parsed SDC read for every scene (`scenes[k]`: scene k's libraries) with
/// [`crate::load::constraints`] / [`crate::load::design_constraints`] as they stand: the one `Sdc`
/// and each scene's environment, or the first refusal. Refused when two scenes read the SDC into
/// different `Sdc` (one mode is one `Sdc`).
#[cfg(feature = "loom")]
pub fn scene_constraints(s: &vyges_loom::sdc::Sdc, d: DesignRef<'_>, scenes: &[&[Library]]) -> Result<SceneConstraints, String> {
    scene_constraints_each(s, d, scenes)
}

/// A repair's search constraints, read as the mode reads them for the timer
/// ([`mode_constraints`]): every clock with its uncertainties (`-setup` and `-hold`, as
/// `ClockUncertainties` holds both whatever the command that searches), clock groups and
/// transitions, the false, multicycle and group paths in the order they were made, and the path
/// delays — so the slack a repair ranks is the slack the timer reports
/// (`Resizer` asks the one `Sta` of the run). `propagated`: the run's command propagated every
/// clock the file does not name in a `set_propagated_clock`. Derates go onto the graph, not here
/// (`timing_derates`). The forms the search does not model refuse here or in
/// `Search::constraints_modelled`, never dropped.
#[cfg(feature = "loom")]
pub fn mode_search_sdc(s: &vyges_loom::sdc::Sdc, nl: &crate::netlist::Netlist, time_scale: f32, propagated: bool) -> Result<crate::sdc::Sdc, String> {
    crate::load::mode_search_sdc(s, nl, time_scale, propagated).map(|(sdc, _)| sdc)
}

/// [`scene_constraints`] as the reference holds a mode: ONE `Sdc` and ONE simulation (`Mode`'s
/// `sdc_` and `sim_`; `Sim` evaluates the link cells, `network_->libertyCell(inst)`), read on the
/// link scene's libraries; each other scene adds only its own environment (its libraries' loads
/// and slews, [`crate::load::ModeRead::scene_env`]). A scene whose time scale differs from the
/// link's is read in full as [`scene_constraints`] reads it, so it is refused the same way when
/// its `Sdc` differs. The result equals [`scene_constraints`]'s wherever the scenes' cells share
/// their functions.
#[cfg(feature = "loom")]
pub fn mode_constraints(s: &vyges_loom::sdc::Sdc, d: DesignRef<'_>, scenes: &[&[Library]], link: usize) -> Result<SceneConstraints, String> {
    let libs = scenes.get(link).ok_or("no scene to read the constraints for")?;
    let (nl, constant_nets) = match d {
        DesignRef::Netlist(nl) => (nl, None),
        DesignRef::Design(x) => (&x.netlist, Some(x.constant_nets.as_slice())),
    };
    let scale = |l: &[Library]| l.first().map(|l| l.time_scale);
    let mode = crate::load::constraints_mode(s, nl, libs, constant_nets).map_err(|e| format!("scene {link}: {e}"))?;
    let mut envs = Vec::with_capacity(scenes.len());
    let mut notes: Vec<String> = Vec::new();
    for note in &mode.notes {
        if !notes.contains(note) {
            notes.push(note.clone());
        }
    }
    for (k, l) in scenes.iter().enumerate() {
        if k == link {
            envs.push(mode.env.clone());
        } else if scale(l) == scale(libs) {
            envs.push(mode.scene_env(nl, l).map_err(|e| format!("scene {k}: {e}"))?);
        } else {
            let (sk, env, n) = match d {
                DesignRef::Netlist(nl) => crate::load::constraints(s, nl, l),
                DesignRef::Design(x) => crate::load::design_constraints(s, x, l),
            }
            .map_err(|e| format!("scene {k}: {e}"))?;
            if sk != mode.sdc {
                return Err(format!("scene {k}: the SDC reads differently than in scene {link} (one mode is one Sdc)"));
            }
            envs.push(env);
            for note in n {
                if !notes.contains(&note) {
                    notes.push(note);
                }
            }
        }
    }
    Ok(SceneConstraints { sdc: mode.sdc, envs, notes })
}

/// [`scene_constraints`]: every scene's constraints read in full on its own libraries.
#[cfg(feature = "loom")]
fn scene_constraints_each(s: &vyges_loom::sdc::Sdc, d: DesignRef<'_>, scenes: &[&[Library]]) -> Result<SceneConstraints, String> {
    let mut sdc: Option<crate::sdc::Sdc> = None;
    let (mut envs, mut notes) = (Vec::with_capacity(scenes.len()), Vec::new());
    for (k, libs) in scenes.iter().enumerate() {
        let (sk, env, n) = match d {
            DesignRef::Netlist(nl) => crate::load::constraints(s, nl, libs),
            DesignRef::Design(x) => crate::load::design_constraints(s, x, libs),
        }
        .map_err(|e| format!("scene {k}: {e}"))?;
        match &sdc {
            None => sdc = Some(sk),
            Some(first) if *first != sk => return Err(format!("scene {k}: the SDC reads differently than in scene 0 (one mode is one Sdc)")),
            Some(_) => {}
        }
        envs.push(env);
        for note in n {
            if !notes.contains(&note) {
                notes.push(note);
            }
        }
    }
    let sdc = sdc.ok_or("no scene to read the constraints for")?;
    Ok(SceneConstraints { sdc, envs, notes })
}

/// One incremental timer over a scene set, held across reads as the reference's one `dbSta` is:
/// the scenes' graphs (views of one structure, [`scene_views`]; scenes that cannot share it are
/// built on their own), their timers (the first leads, the others follow:
/// [`crate::incr::IncTimer::follow`]) and the mode's `Sdc`. The netlist is not edited between reads.
pub struct SceneTimers<'a> {
    pub graphs: Vec<Graph<'a>>,
    pub incs: Vec<crate::incr::IncTimer>,
    pub sdc: crate::sdc::Sdc,
}

impl<'a> SceneTimers<'a> {
    /// The timers over `netlist` for every scene (`scenes[k]`: its libraries; the structure is built
    /// over the link scene's), each graph with its scene's SDC environment. `pins`: the build's
    /// master-pin filter ([`Graph::build_with_pins`]).
    pub fn for_design(scenes: &[&'a [Library]], link_scene: usize, netlist: crate::graph::NetlistRef<'a>, pins: Option<&HashMap<String, Vec<String>>>, c: SceneConstraints) -> Result<SceneTimers<'a>, String> {
        if scenes.is_empty() || scenes.len() != c.envs.len() || link_scene >= scenes.len() {
            return Err(format!("{} scenes, {} SDC environments, link scene {link_scene}", scenes.len(), c.envs.len()));
        }
        let build = |libs: &'a [Library]| match &netlist {
            crate::graph::NetlistRef::Borrowed(nl) => Graph::build_with_pins(libs, nl, pins),
            crate::graph::NetlistRef::Shared(nl) => Graph::build_shared(libs, nl.clone(), pins),
        };
        let link = build(scenes[link_scene])?;
        let mut graphs = match scene_views(link, link_scene, scenes) {
            Ok(views) => views,
            Err((link, _)) => {
                let mut link = Some(link);
                scenes.iter().enumerate().map(|(k, libs)| if k == link_scene { Ok(link.take().expect("the link scene once")) } else { build(libs) }).collect::<Result<Vec<_>, _>>()?
            }
        };
        for (g, env) in graphs.iter_mut().zip(c.envs) {
            g.sdc = env;
        }
        let mut incs: Vec<crate::incr::IncTimer> = Vec::with_capacity(graphs.len());
        for _ in 0..graphs.len() {
            let mut t = crate::incr::IncTimer::default();
            match incs.first() {
                Some(first) => t.follow(first),
                None => t.track_netlist(&graphs[0].netlist),
            }
            incs.push(t);
        }
        Ok(SceneTimers { graphs, incs, sdc: c.sdc })
    }

    /// `Sta::delaysInvalidFrom(pin)` in every scene: a pin whose net was estimated again.
    pub fn delays_invalid_from(&mut self, pin: &str) {
        for inc in &mut self.incs {
            inc.delays_invalid_from(pin);
        }
    }
}

/// `Sta::slack(net, max)` for every net of the timers' netlist (grt's `getNetSlack`): the
/// fuzzily least max slack over the net's LOAD pins in its pin order, a load's being the least
/// over its path array — every scene's paths, scene by scene, each scene's in its tag order (the
/// reference's one tag group per vertex, `Tag::matchCmp`: scene, then rise/fall, then min/max).
/// `par[k]` is scene k's parasitics. The first call times in full; a later one updates from what
/// was invalidated since ([`SceneTimers::delays_invalid_from`]), as the resizer's timer does.
pub fn net_slacks(par: &[&HashMap<String, crate::graph::NetParasitics>], t: &mut SceneTimers<'_>) -> Result<HashMap<String, f32>, String> {
    net_slacks_ordered(par, t, None)
}

/// [`net_slacks`] with each net's load pins folded in the reference's pin order: `Sta::slack(net)`
/// walks `connectedPinIterator`, a `PinSet` ordered by `PinIdLess` — ascending `dbNetwork::id(Pin)`
/// (an instance terminal's database id × 2, a block terminal's × 2 + 1). The ids come from the
/// caller's database: `pin_ids[k][j]` is the key of `nets[k].pins[j]` of the timers' netlist. The
/// fold is fuzzy, so its order decides near-equal ties.
pub fn net_slacks_in_pin_order(par: &[&HashMap<String, crate::graph::NetParasitics>], t: &mut SceneTimers<'_>, pin_ids: &[Vec<u64>]) -> Result<HashMap<String, f32>, String> {
    net_slacks_ordered(par, t, Some(pin_ids))
}

fn net_slacks_ordered(par: &[&HashMap<String, crate::graph::NetParasitics>], t: &mut SceneTimers<'_>, pin_ids: Option<&[Vec<u64>]>) -> Result<HashMap<String, f32>, String> {
    if let Some(ids) = pin_ids {
        let nets = &t.graphs[0].netlist.nets;
        if ids.len() != nets.len() || ids.iter().zip(nets.iter()).any(|(i, n)| i.len() != n.pins.len()) {
            return Err("pin ids: not one per pin of every net of the timers' netlist".into());
        }
    }
    if par.len() != t.graphs.len() {
        return Err(format!("{} scenes, {} parasitic sets", t.graphs.len(), par.len()));
    }
    // `Sta::slack` → `findRequireds` → `findArrivals` → `findDelays`, each from the last read's state
    for (inc, g) in t.incs.iter().zip(t.graphs.iter_mut()) {
        inc.import(g);
    }
    crate::incr::find_delays_scenes(&mut t.incs, &mut t.graphs, par, None)?;
    for (inc, g) in t.incs.iter_mut().zip(t.graphs.iter()) {
        inc.export(g);
    }
    let mut searches: Vec<crate::search::Search<'_, '_>> = t.graphs.iter().map(|g| crate::search::Search::in_graph_order(g, &t.sdc)).collect();
    for (inc, s) in t.incs.iter().zip(searches.iter_mut()) {
        inc.import_paths(s);
    }
    crate::incr::find_arrivals_scenes(&mut t.incs, &mut searches, None)?;
    crate::incr::find_requireds_scenes(&mut t.incs, &mut searches, None)?;
    let g = &t.graphs[0];
    let index = g.pin_index();
    let mut name = String::new();
    Ok(g.netlist
        .nets
        .iter()
        .enumerate()
        .map(|(k, n)| {
            let mut slack = crate::search::INF_SLACK;
            for c in pin_fold_order(n.pins.len(), pin_ids.map(|ids| ids[k].as_slice())).into_iter().map(|j| &n.pins[j]) {
                name.clear();
                let Some(&v) = index.get(g.netlist.pin_name_into(c, &mut name)) else { continue };
                if g.vertices[v].is_driver {
                    continue;
                }
                let s = scene_vertex_slack(&searches, v);
                if crate::fuzzy::less(s, slack) {
                    slack = s;
                }
            }
            (n.name.clone(), slack)
        })
        .collect())
}

/// The order a net's pins are folded in: ascending pin id when the caller gives the ids (the
/// reference's `PinSet` / `PinIdLess`), else the netlist's order.
fn pin_fold_order(pins: usize, ids: Option<&[u64]>) -> Vec<usize> {
    let mut order: Vec<usize> = (0..pins).collect();
    if let Some(ids) = ids {
        order.sort_by_key(|&j| ids[j]);
    }
    order
}

/// `Sta::slack(vertex, max)` over every scene's paths at `v`, scene by scene (the path array's
/// order), fuzzily least: one scene is [`crate::search::Search::vertex_slack`].
fn scene_vertex_slack(searches: &[crate::search::Search<'_, '_>], v: usize) -> f32 {
    let mut slack = crate::search::INF_SLACK;
    for s in searches {
        for p in &s.paths[v] {
            if p.tag.mm == MAX {
                let x = p.required - p.arrival;
                if crate::fuzzy::less(x, slack) {
                    slack = x;
                }
            }
        }
    }
    slack
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::EdgeKind;
    use crate::liberty::{FALL, MIN, RISE};
    use crate::netlist::{Conn, Net, Netlist, PortDir};

    /// `xor2` with its two sets A->Y then B->Y (`ab`), or B->Y then A->Y; the delays tell the
    /// libraries apart (`d`).
    fn lib(name: &str, ab: bool, d: f32) -> Library {
        let timing = |p: &str, x: f32| format!(r#"timing () {{ related_pin : "{p}"; timing_sense : non_unate;
            cell_rise (scalar) {{ values ("{x}"); }} rise_transition (scalar) {{ values ("0.1"); }}
            cell_fall (scalar) {{ values ("{x}"); }} fall_transition (scalar) {{ values ("0.1"); }} }}"#);
        let (first, second) = if ab { (timing("A", d), timing("B", d * 2.0)) } else { (timing("B", d * 2.0), timing("A", d)) };
        let text = format!(
            r#"library ({name}) {{
  time_unit : "1ns"; capacitive_load_unit (1,pf);
  cell (xor2) {{
    pin (A) {{ direction : input; capacitance : 0.001; }}
    pin (B) {{ direction : input; capacitance : 0.001; }}
    pin (Y) {{ direction : output; function : "A^B"; {first} {second} }}
  }}
  cell (buf) {{
    pin (A) {{ direction : input; capacitance : 0.001; }}
    pin (Y) {{ direction : output; function : "A"; {} }}
  }}
}}"#,
            timing("A", d)
        );
        Library::read(&crate::liberty_parse::parse(&text).unwrap()).unwrap()
    }

    /// Ports a, b into x1 (xor2); x1/Y to port y.
    fn netlist() -> Netlist {
        let pin = |p: &str| Conn::Inst(0, p.into());
        Netlist {
            insts: vec![crate::netlist::inst("x1", "xor2")],
            ports: vec![("a".into(), PortDir::Input), ("b".into(), PortDir::Input), ("y".into(), PortDir::Output)],
            nets: vec![
                Net { name: "a".into(), pins: vec![pin("A"), Conn::Port(0)] }.into(),
                Net { name: "b".into(), pins: vec![pin("B"), Conn::Port(1)] }.into(),
                Net { name: "y".into(), pins: vec![pin("Y"), Conn::Port(2)] }.into(),
            ],
        }
    }

    /// Each gate edge in id order: its ends and its first arc's delay as the scene times it.
    fn gate_edges(g: &Graph<'_>) -> Vec<(String, String, f32)> {
        let delay = |a: &crate::liberty::Arc| match &a.model {
            crate::liberty::Model::Gate(m) => m.gate_delay(0.0, 0.0).0,
            _ => f32::NAN,
        };
        g.edges
            .iter()
            .enumerate()
            .filter_map(|(e, ed)| match ed.kind {
                EdgeKind::Gate { set } => Some((g.vname(ed.from), g.vname(ed.to), delay(&g.arc_set(e, set).arcs[0]))),
                EdgeKind::Wire | EdgeKind::Free => None,
            })
            .collect()
    }

    /// A view of a scene whose cells list their sets in the link's order IS a fresh build of that
    /// scene: the same structure and delay rows, the scene's own arcs.
    #[test]
    fn a_view_in_the_link_order_equals_a_fresh_scene_build() {
        let (slow, fast) = ([lib("slow", true, 1.0)], [lib("fast", true, 0.5)]);
        let nl = Arc::new(netlist());
        let link = Graph::build_shared(&slow, nl.clone(), None).unwrap();
        let views = scene_views(link, 0, &[&slow, &fast]).map_err(|(_, w)| w).unwrap();
        let fresh = Graph::build_shared(&fast, nl, None).unwrap();
        assert!(Arc::ptr_eq(&views[0].vertices, &views[1].vertices), "the structure is shared, not copied");
        assert_eq!(views[1].differs_from_build(&fresh), None);
        assert_eq!(gate_edges(&views[1]), gate_edges(&fresh));
    }

    /// Rule (`makeInstanceEdges` on the LINK cell, `TimingArc::sceneArc` by key; witnessed on the
    /// ASAP7 corners, whose FF library lists the XOR/XNOR/half-adder sets in another order than
    /// the SS link): every scene's edges follow the link cell's set order, and a scene times each
    /// through its own cell's set of the same key. A fresh build of the scene orders them its way.
    #[test]
    fn a_scene_listing_its_sets_in_another_order_times_the_link_order_by_key() {
        let (ss, ff) = ([lib("ss", true, 1.0)], [lib("ff", false, 0.5)]);
        let nl = Arc::new(netlist());
        let link = Graph::build_shared(&ss, nl.clone(), None).unwrap();
        let views = scene_views(link, 0, &[&ss, &ff]).map_err(|(_, w)| w).unwrap();
        let order = |g: &Graph<'_>| gate_edges(g).into_iter().map(|(f, _, _)| f).collect::<Vec<_>>();
        assert_eq!(order(&views[1]), order(&views[0]), "the link order in every scene");
        let fresh = Graph::build_shared(&ff, nl, None).unwrap();
        assert_ne!(order(&fresh), order(&views[0]), "a fresh FF build orders them its own way");
        // each edge times through the scene's set of its key: half the link's delay on both
        for ((f, _, d), (_, _, link_d)) in gate_edges(&views[1]).into_iter().zip(gate_edges(&views[0])) {
            assert_eq!(d * 2.0, link_d, "{f}");
        }
    }

    /// A link set the scene cell has none of by key is refused (the link-arc fallback, Warning
    /// 1111, is not transcribed).
    #[test]
    fn a_scene_missing_a_set_by_key_is_refused() {
        let ss = [lib("ss", true, 1.0)];
        let mut other = lib("odd", true, 1.0);
        other.cells.get_mut("xor2").unwrap().arc_sets.pop();
        let other = [other];
        let link = Graph::build_shared(&ss, Arc::new(netlist()), None).unwrap();
        let why = scene_views(link, 0, &[&ss, &other]).map(|_| ()).unwrap_err().1;
        assert!(why.contains("xor2") && why.contains("by key"), "{why}");
    }

    /// An edit made once through the link view reaches every view: each equals a fresh build of
    /// the edited netlist, its new edges' delays 0, the structure still shared.
    #[test]
    fn an_edit_made_once_reaches_every_view() {
        let (slow, fast) = ([lib("slow", true, 1.0)], [lib("fast", true, 0.5)]);
        let link = Graph::build_shared(&slow, Arc::new(netlist()), None).unwrap();
        let mut views = scene_views(link, 1, &[&fast, &slow]).map_err(|(_, w)| w).unwrap();
        for g in views.iter_mut() {
            for row in g.delay.iter_mut() {
                row.iter_mut().for_each(|d| *d = [7.0; 2]);
            }
        }
        // a buffer on y: x1/Y -> b1/A, b1/Y -> port y
        let mut next = netlist();
        next.insts.push(crate::netlist::inst("b1", "buf"));
        Arc::make_mut(&mut next.nets[2]).pins = vec![Conn::Inst(0, "Y".into()), Conn::Inst(1, "A".into())];
        next.nets.push(Net { name: "y2".into(), pins: vec![Conn::Inst(1, "Y".into()), Conn::Port(2)] }.into());
        let events: Vec<String> = ["inst_create|b1|buf", "net_create|y2", "iterm_connect|b1/A|y|x1/Y,y,b1/A", "iterm_connect|b1/Y|y2|b1/Y", "bterm_disconnect|y|y|x1/Y,y,b1/A", "bterm_connect|y|y2|b1/Y,y"].map(String::from).to_vec();
        let next = Arc::new(next);
        apply_edits(&mut views, 1, |g| g.apply_edits(&events, next.clone(), None)).unwrap();
        assert!(Arc::ptr_eq(&views[0].vertices, &views[1].vertices) && Arc::ptr_eq(&views[0].edges, &views[1].edges));
        for (k, libs) in [(0, &fast), (1, &slow)] {
            let fresh = Graph::build_shared(libs, next.clone(), None).unwrap();
            assert_eq!(views[k].differs_from_build(&fresh), None, "scene {k}");
            assert_eq!(views[k].slew.len(), views[k].vertices.len());
            assert_eq!(views[k].delay.iter().map(Vec::len).collect::<Vec<_>>(), views[1].delay.iter().map(Vec::len).collect::<Vec<_>>());
            let made = (0..views[k].edges.len()).filter(|&e| views[k].vname(views[k].edges[e].to).starts_with("b1/") || views[k].vname(views[k].edges[e].from).starts_with("b1/"));
            for e in made {
                assert!(views[k].delay[e].iter().all(|d| *d == [0.0; 2]), "scene {k} edge {e}: made, so 0");
            }
        }
    }

    /// A pin deleted and an id made again reach every view: what each keeps by vertex id goes with
    /// the deleted pin, and the next pin of the id starts with slews of 0 in all of them.
    #[test]
    fn a_deleted_pins_values_leave_every_view() {
        let (slow, fast) = ([lib("slow", true, 1.0)], [lib("fast", true, 0.5)]);
        let mut with_buf = netlist();
        with_buf.insts.push(crate::netlist::inst("b1", "buf"));
        Arc::make_mut(&mut with_buf.nets[2]).pins = vec![Conn::Inst(0, "Y".into()), Conn::Inst(1, "A".into())];
        with_buf.nets.push(Net { name: "y2".into(), pins: vec![Conn::Inst(1, "Y".into()), Conn::Port(2)] }.into());
        let link = Graph::build_shared(&slow, Arc::new(with_buf.clone()), None).unwrap();
        let mut views = scene_views(link, 1, &[&fast, &slow]).map_err(|(_, w)| w).unwrap();
        let v = views[0].index()["b1/A"];
        for g in views.iter_mut() {
            g.slew.iter_mut().for_each(|s| *s = [[7.0; 2]; 2]);
            g.slew_limit.insert(v, 1.0);
        }
        let mut gone = with_buf.clone();
        gone.insts[1] = crate::netlist::inst("", "");
        gone.nets[3] = Net::default().into();
        Arc::make_mut(&mut gone.nets[2]).pins = vec![Conn::Inst(0, "Y".into()), Conn::Port(2)];
        let ev: Vec<String> = ["iterm_disconnect|b1/A|y|x1/Y,b1/A", "iterm_disconnect|b1/Y|y2|b1/Y,y", "bterm_disconnect|y|y2|y", "bterm_connect|y|y|x1/Y,y", "net_destroy|y2|", "iterm_destroy|b1/Y|", "iterm_destroy|b1/A|", "inst_destroy|b1"].map(String::from).to_vec();
        let slots = crate::graph::SlotDelta { insts: vec![1], nets: vec![2, 3] };
        apply_edits(&mut views, 1, |g| g.apply_edits_held(&ev, &gone, &slots, None)).unwrap();
        for (k, g) in views.iter().enumerate() {
            assert!(g.is_free_vertex(v) && g.slew_limit.is_empty() && g.slew[v] == [[0.0; 2]; 2], "scene {k}");
        }
        // a view's value at the free id, then the id made again
        views.iter_mut().for_each(|g| g.slew[v] = [[5.0; 2]; 2]);
        let mut again = gone.clone();
        again.insts.push(crate::netlist::inst("b2", "buf"));
        let slots = crate::graph::SlotDelta { insts: vec![2], nets: vec![] };
        apply_edits(&mut views, 1, |g| g.apply_edits_held(&["inst_create|b2|buf".to_string()], &again, &slots, None)).unwrap();
        for (k, g) in views.iter().enumerate() {
            assert_eq!((g.index()["b2/A"], g.slew[v]), (v, [[0.0; 2]; 2]), "scene {k}");
        }
    }

    /// Scenes built on their own (a library at another position: [`scene_views`] refuses) are
    /// each edited on their own; none takes the link's structure, whose vertices name the link's
    /// library positions. Witnessed on CoralNPU's ASAP7 scene 2 (a cell one library later than
    /// in the link): taking the link structure there read a cell from the wrong library.
    #[test]
    fn scenes_built_on_their_own_are_each_edited_on_their_own() {
        let mut spare = lib("spare", true, 3.0);
        spare.cells.remove("xor2");
        let slow = [lib("slow", true, 1.0)];
        let fast = [spare, lib("fast", true, 0.5)];
        let nl = Arc::new(netlist());
        let link = Graph::build_shared(&slow, nl.clone(), None).unwrap();
        let mut gs = match scene_views(link, 0, &[&slow, &fast]) {
            Ok(_) => panic!("a library at another position is refused"),
            Err((link, _)) => vec![link, Graph::build_shared(&fast, nl, None).unwrap()],
        };
        let mut next = netlist();
        next.insts.push(crate::netlist::inst("b1", "buf"));
        Arc::make_mut(&mut next.nets[2]).pins = vec![Conn::Inst(0, "Y".into()), Conn::Inst(1, "A".into())];
        next.nets.push(Net { name: "y2".into(), pins: vec![Conn::Inst(1, "Y".into()), Conn::Port(2)] }.into());
        let events: Vec<String> = ["inst_create|b1|buf", "net_create|y2", "iterm_connect|b1/A|y|x1/Y,y,b1/A", "iterm_connect|b1/Y|y2|b1/Y", "bterm_disconnect|y|y|x1/Y,y,b1/A", "bterm_connect|y|y2|b1/Y,y"].map(String::from).to_vec();
        let next = Arc::new(next);
        apply_edits(&mut gs, 0, |g| g.apply_edits(&events, next.clone(), None)).unwrap();
        assert!(!Arc::ptr_eq(&gs[0].vertices, &gs[1].vertices), "each keeps its own structure");
        for (k, libs) in [(0, &slow[..]), (1, &fast[..])] {
            let fresh = Graph::build_shared(libs, next.clone(), None).unwrap();
            assert_eq!(gs[k].differs_from_build(&fresh), None, "scene {k}");
        }
        assert_eq!(gate_edges(&gs[1]).iter().map(|e| e.2).collect::<Vec<_>>(), gate_edges(&Graph::build_shared(&fast, next, None).unwrap()).iter().map(|e| e.2).collect::<Vec<_>>());
    }

    /// A failed edit through the link view, the views holding a timer's values (`hold_failed`):
    /// every view takes the part-edited structure back, its arrays the length of it, so each
    /// one's values can still be read by name; without `hold_failed` they stay let go.
    #[test]
    fn a_failed_edit_leaves_holding_views_readable() {
        let (slow, fast) = ([lib("slow", true, 1.0)], [lib("fast", true, 0.5)]);
        let mut next = netlist();
        Arc::make_mut(&mut next.nets[2]).pins = vec![Conn::Inst(0, "Y".into())];
        let next = Arc::new(next);
        // a port deleted is not made in place: refused after the pin before it moved
        let ev = ["bterm_disconnect|y|y|x1/Y,y".to_string(), "bterm_destroy|y".to_string()];
        for hold in [true, false] {
            let link = Graph::build_shared(&slow, Arc::new(netlist()), None).unwrap();
            let mut views = scene_views(link, 0, &[&slow, &fast]).map_err(|(_, w)| w).unwrap();
            views.iter_mut().for_each(|g| g.hold_failed = hold);
            assert!(apply_edits(&mut views, 0, |g| g.apply_edits(&ev, next.clone(), None)).is_err());
            if hold {
                assert!(!views[1].vertices.is_empty() && Arc::ptr_eq(&views[0].vertices, &views[1].vertices));
                assert_eq!((views[1].slew.len(), views[1].delay.len()), (views[1].vertices.len(), views[1].edges.len()));
                assert_eq!(views[1].vname(0), views[0].vname(0));
            } else {
                assert!(views[1].vertices.is_empty(), "let go");
            }
        }
    }

    /// Rule (`Sta::setAnnotatedSlew(pin, mode, …)` at the b6cfa691 pin, OpenSTA `8682580` +
    /// `66b6210` + `7eb891d`): an annotation belongs to a MODE and holds in every scene of it, in
    /// no scene of another mode, and only at the min/max it names. Observed on the reference
    /// (nangate45 ss + tt in mode m1, ff in m2; `set_assigned_transition -max 0.5` on a load in
    /// m1): ss and tt report max 0.5 and their own min, ff its computed slews. Here scenes 1 (the
    /// link view) and 2 are one mode, scene 0 the other: a max annotation on port y survives its
    /// driver's re-timing in both, not in scene 0, and no min slew moves. (Under the #581 fold a
    /// mode without the first scene set only the min bit, so its max was re-timed over.)
    #[test]
    fn a_max_annotation_holds_in_every_scene_of_its_mode_and_no_other() {
        let (slow, fast, typ) = ([lib("slow", true, 1.0)], [lib("fast", true, 0.5)], [lib("typ", true, 0.75)]);
        let link = Graph::build_shared(&fast, Arc::new(netlist()), None).unwrap();
        let mut views = scene_views(link, 1, &[&slow, &fast, &typ]).map_err(|(_, w)| w).unwrap();
        for g in views.iter_mut() {
            g.find_delays(&HashMap::new(), None).unwrap();
        }
        // the load: port y, driven by x1/Y (slew 0.1 ns from every library)
        let (a, x1a) = (views[0].index()["x1/Y"], views[0].index()["y"]);
        let timed: Vec<_> = views.iter().map(|g| g.slew[x1a]).collect();
        let mode = [(1, x1a), (2, x1a)];
        set_annotated_slew(&mut views, &mode, &[RISE, FALL], &[MAX], 0.5e-9);
        for (k, g) in views.iter_mut().enumerate() {
            let index = g.pin_index();
            g.find_vertex_delays(a, &HashMap::new(), &index, None).unwrap();
            let held = k != 0;
            assert_eq!(g.slew[x1a][RISE][MAX] == 0.5e-9 && g.slew[x1a][FALL][MAX] == 0.5e-9, held, "scene {k}");
            assert_eq!([g.slew[x1a][RISE][MIN], g.slew[x1a][FALL][MIN]], [timed[k][RISE][MIN], timed[k][FALL][MIN]], "scene {k}: min untouched");
        }
        assert_eq!(views[0].slew[x1a], timed[0], "the other mode's scene re-timed as before");
        // unset in the mode: the next timing of the driver gives each scene its own slew back
        unset_annotated_slew(&mut views, &mode, &[RISE, FALL], &[MAX]);
        for (k, g) in views.iter_mut().enumerate() {
            assert!(g.slew_annotated.is_empty());
            let index = g.pin_index();
            g.find_vertex_delays(a, &HashMap::new(), &index, None).unwrap();
            assert_eq!(g.slew[x1a], timed[k], "scene {k}");
        }
        // by name, for a graph made anew: every vertex of the name, nothing else
        let by_pin = HashMap::from([("y".to_string(), crate::graph::slew_annotation(&[RISE], &[MIN, MAX], 0.2e-9))]);
        let m = mode_slew_annotations(&views[0], &by_pin);
        assert_eq!(m.len(), 1);
        assert_eq!(m[&x1a], [[Some(0.2e-9), Some(0.2e-9)], [None, None]]);
    }

    /// Ports a, b into x1; x1/Y to port y; a clock port clk on no net.
    fn clocked() -> Netlist {
        let mut nl = netlist();
        nl.ports.push(("clk".into(), PortDir::Input));
        nl
    }

    /// A clock of 2 ns on clk, 0.1 ns input and output delays on a, b and y.
    fn sdc() -> crate::sdc::Sdc {
        use crate::sdc::{Clock, PortDelay, Sdc};
        Sdc { clocks: vec![Clock::new("clk", 2e-9, "clk", false)], input_delays: vec![PortDelay::uniform("a", 1e-10), PortDelay::uniform("b", 1e-10)], output_delays: vec![PortDelay::uniform("y", 1e-10)], path_delays: Vec::new() }
    }

    /// Net y's wire as an RC network of `cap` at each end.
    fn wire(cap: f32) -> HashMap<String, crate::graph::NetParasitics> {
        let net = crate::graph::NetParasitics { node_names: vec!["x1/Y".into(), "y".into()], network: crate::parasitics::Network { node_caps: vec![cap, cap], resistors: vec![(0, 1, 100.0)] }, ..Default::default() };
        [("y".to_string(), net)].into()
    }

    fn timers<'a>(scenes: &[&'a [Library]], nl: &'a Netlist) -> SceneTimers<'a> {
        let c = SceneConstraints { sdc: sdc(), envs: vec![crate::graph::SdcEnv::default(); scenes.len()], notes: Vec::new() };
        SceneTimers::for_design(scenes, 0, crate::graph::NetlistRef::Borrowed(nl), None, c).unwrap()
    }

    /// The one-scene read as the router's timer makes it today (a graph built per read, one
    /// incremental timer imported, timed, exported): the reference for one scene.
    fn router_read(libs: &[Library], nl: &Netlist, par: &HashMap<String, crate::graph::NetParasitics>, inc: &mut crate::incr::IncTimer) -> HashMap<String, f32> {
        let sdc = sdc();
        let mut g = Graph::build(libs, nl).unwrap();
        inc.import(&mut g);
        inc.find_delays(&mut g, par, None).unwrap();
        inc.export(&g);
        let mut s = crate::search::Search::in_graph_order(&g, &sdc);
        inc.import_paths(&mut s);
        inc.find_arrivals(&mut s, None).unwrap();
        inc.find_requireds(&mut s, None).unwrap();
        let index: HashMap<String, usize> = (0..g.vertices.len()).map(|v| (g.vname(v), v)).collect();
        nl.nets.iter().map(|n| (n.name.clone(), s.net_slack(&n.pins.iter().filter_map(|c| index.get(&nl.pin_name(c)).copied()).filter(|&v| !g.vertices[v].is_driver).collect::<Vec<_>>()))).collect()
    }

    /// One scene: every read, first and incremental, is the router's own timer's bit for bit.
    #[test]
    fn one_scene_net_slacks_are_the_router_timers() {
        let slow = [lib("slow", true, 1.0)];
        let nl = clocked();
        let mut t = timers(&[&slow], &nl);
        let mut inc = crate::incr::IncTimer::default();
        let first = net_slacks(&[&HashMap::new()], &mut t).unwrap();
        assert_eq!(first, router_read(&slow, &nl, &HashMap::new(), &mut inc));
        assert!(first["y"] < 1.0, "net y is timed: {first:?}");
        let par = wire(0.5e-12);
        for pin in ["x1/Y", "y"] {
            t.delays_invalid_from(pin);
            inc.delays_invalid_from(pin);
        }
        let next = net_slacks(&[&par], &mut t).unwrap();
        let bits = |m: &HashMap<String, f32>| m.iter().map(|(k, v)| (k.clone(), v.to_bits())).collect::<std::collections::BTreeMap<_, _>>();
        assert_eq!(bits(&next), bits(&router_read(&slow, &nl, &par, &mut inc)));
        assert_ne!(next["y"], first["y"], "the wire moved net y's slack");
    }

    /// Rule (`Sta::slack(net)`: the least over the loads, each the least over its ONE path array
    /// holding every scene's paths): three scenes read as the least of three one-scene timers.
    #[test]
    fn three_scenes_read_the_least_of_their_one_scene_slacks() {
        let libs = [[lib("ss", true, 1.5)], [lib("tt", true, 1.0)], [lib("ff", false, 0.5)]];
        let nl = clocked();
        let scenes: Vec<&[Library]> = libs.iter().map(|l| &l[..]).collect();
        let mut t = timers(&scenes, &nl);
        assert!(t.incs[1..].iter().all(|i| i.levels.is_empty()), "the scenes' timers follow the first");
        let all = net_slacks(&[&HashMap::new(); 3], &mut t).unwrap();
        let each: Vec<HashMap<String, f32>> = libs.iter().map(|l| net_slacks(&[&HashMap::new()], &mut timers(&[&l[..]], &nl)).unwrap()).collect();
        for (net, s) in &all {
            let least = each.iter().map(|m| m[net]).fold(crate::search::INF_SLACK, f32::min);
            assert_eq!(*s, least, "{net}");
        }
        assert_eq!(all["y"], each[0]["y"], "the slow scene is the worst");
        assert_ne!(each[0]["y"], each[2]["y"]);
    }

    /// `Sta::slack(net)` folds the loads in ascending pin id (`PinSet` ordered by `PinIdLess`:
    /// an instance terminal's id × 2, a block terminal's × 2 + 1), and the fold is fuzzy: of two
    /// loads within the band, the FIRST in that order is kept — so the order is a value.
    #[test]
    fn net_pins_fold_in_ascending_pin_id() {
        assert_eq!(pin_fold_order(3, Some(&[1721 << 1, (1 << 1) | 1, 5 << 1])), vec![1, 2, 0]);
        assert_eq!(pin_fold_order(2, Some(&[(7 << 1) | 1, 7 << 1])), vec![1, 0], "an instance terminal before the port of the same id");
        assert_eq!(pin_fold_order(3, None), vec![0, 1, 2], "no ids: the netlist's order");
        let fold = |vals: &[f32], ids: &[u64]| pin_fold_order(vals.len(), Some(ids)).into_iter().map(|k| vals[k]).fold(crate::search::INF_SLACK, |s, x| if crate::fuzzy::less(x, s) { x } else { s });
        let near = [1.0f32, 1.0 + 4.0 * f32::EPSILON];
        assert!(!crate::fuzzy::less(near[0], near[1]) && !crate::fuzzy::less(near[1], near[0]), "within the band");
        assert_eq!(fold(&near, &[2, 4]), near[0]);
        assert_eq!(fold(&near, &[4, 2]).to_bits(), near[1].to_bits(), "the lower id's load is kept");
    }

    /// The pin-ordered read takes ids aligned with the netlist's pins, refuses misaligned ones, and
    /// with the ids in netlist order reads what the netlist-order read reads.
    #[test]
    fn pin_ordered_net_slacks_take_aligned_ids() {
        let libs = [[lib("ss", true, 1.5)], [lib("ff", false, 0.5)]];
        let nl = clocked();
        let scenes: Vec<&[Library]> = libs.iter().map(|l| &l[..]).collect();
        let plain = net_slacks(&[&HashMap::new(); 2], &mut timers(&scenes, &nl)).unwrap();
        let ids: Vec<Vec<u64>> = nl.nets.iter().map(|n| (0..n.pins.len() as u64).collect()).collect();
        let ordered = net_slacks_in_pin_order(&[&HashMap::new(); 2], &mut timers(&scenes, &nl), &ids).unwrap();
        assert_eq!(ordered, plain);
        let short: Vec<Vec<u64>> = ids[1..].to_vec();
        assert!(net_slacks_in_pin_order(&[&HashMap::new(); 2], &mut timers(&scenes, &nl), &short).is_err());
    }

    /// An incremental read after the caller invalidated a re-estimated net's pins equals a full
    /// timing of the same parasitics.
    #[test]
    fn an_incremental_read_equals_a_full_one() {
        let libs = [[lib("ss", true, 1.5)], [lib("ff", false, 0.5)]];
        let nl = clocked();
        let scenes: Vec<&[Library]> = libs.iter().map(|l| &l[..]).collect();
        let mut t = timers(&scenes, &nl);
        net_slacks(&[&HashMap::new(); 2], &mut t).unwrap();
        let par = wire(0.5e-12);
        for pin in ["x1/Y", "y"] {
            t.delays_invalid_from(pin);
        }
        let inc = net_slacks(&[&par, &par], &mut t).unwrap();
        let full = net_slacks(&[&par, &par], &mut timers(&scenes, &nl)).unwrap();
        assert_eq!(inc, full);
        let stale = {
            let mut u = timers(&scenes, &nl);
            net_slacks(&[&HashMap::new(); 2], &mut u).unwrap();
            net_slacks(&[&par, &par], &mut u).unwrap()
        };
        assert_ne!(stale["y"], full["y"], "without the invalidation the read is stale (the test can fail)");
    }

    #[cfg(feature = "loom")]
    /// Rule (one `Sdc` and one `Sim` per `Mode`; `Sim::evalInstance` reads the link cell): the mode
    /// is read once on the link scene and each other scene adds its own environment. Where the
    /// scenes' cells share their functions it equals reading every scene in full; where a scene's
    /// cell computes another function, the constants are still the link cells' (a per-scene
    /// simulation would give that scene its own, so the check can fail); a scene with another time
    /// scale is still read in full and refused when its `Sdc` differs.
    #[test]
    fn mode_constraints_read_the_mode_once_on_the_link_scene() {
        let (slow, fast) = ([lib("slow", true, 1.0)], [lib("fast", true, 0.5)]);
        let nl = clocked();
        let design = crate::load::Design { netlist: nl.clone(), constant_nets: Vec::new() };
        let text = "create_clock -name clk -period 2 [get_ports clk]\nset_input_delay 0.1 -clock clk [get_ports {a b}]\nset_output_delay 0.1 -clock clk [get_ports y]\nset_load 0.01 [get_ports y]\nset_input_transition 0.05 [get_ports a]\nset_case_analysis 0 [get_ports b]\n";
        let s = vyges_loom::sdc::Sdc::parse_with(text, &crate::load::sdc_design(&nl, &slow)).expect("the constraints read");
        let d = DesignRef::Design(&design);
        let each = scene_constraints(&s, d, &[&slow, &fast]).unwrap();
        let once = mode_constraints(&s, d, &[&slow, &fast], 0).unwrap();
        assert_eq!((&once.sdc, &once.envs, &once.notes), (&each.sdc, &each.envs, &each.notes));
        assert_eq!(once.envs[0].constants.get("x1/B"), Some(&false), "the simulation ran");
        // scene 1's xor2 computes XNOR: case values a = 0 via b = 0 is not enough, hold a too
        let text2 = text.replace("set_case_analysis 0 [get_ports b]", "set_case_analysis 0 [get_ports {a b}]");
        let s2 = vyges_loom::sdc::Sdc::parse_with(&text2, &crate::load::sdc_design(&nl, &slow)).expect("the constraints read");
        let mut xnor = lib("fast", true, 0.5);
        xnor.cells.get_mut("xor2").expect("xor2").ports.iter_mut().find(|p| p.name == "Y").expect("Y").function = Some("!(A^B)".into());
        let xnor = [xnor];
        let each = scene_constraints(&s2, d, &[&slow, &xnor]).unwrap();
        let once = mode_constraints(&s2, d, &[&slow, &xnor], 0).unwrap();
        assert_eq!(each.envs[1].constants.get("x1/Y"), Some(&true), "scene 1's own cell: XNOR of 0, 0");
        assert_eq!(once.envs[1].constants.get("x1/Y"), Some(&false), "the link cell: XOR of 0, 0");
        assert_eq!(once.envs[1].constants, once.envs[0].constants);
        let mut ps = lib("ps", true, 1.0);
        ps.time_scale = 1e-12;
        let why = mode_constraints(&s, d, &[&slow, &[ps]], 0).unwrap_err();
        assert!(why.contains("scene 1") && why.contains("one mode"), "{why}");
    }

    /// Every scene reads the SDC as `load::constraints` reads it for that scene alone; scenes that
    /// read it into different `Sdc` (here another time unit) are refused, not merged.
    #[cfg(feature = "loom")]
    #[test]
    fn scene_constraints_read_the_sdc_per_scene_as_one_mode() {
        let (slow, fast) = ([lib("slow", true, 1.0)], [lib("fast", true, 0.5)]);
        let nl = clocked();
        let text = "create_clock -name clk -period 2 [get_ports clk]\nset_input_delay 0.1 -clock clk [get_ports {a b}]\nset_output_delay 0.1 -clock clk [get_ports y]\n";
        let s = vyges_loom::sdc::Sdc::parse_with(text, &crate::load::sdc_design(&nl, &slow)).expect("the constraints read");
        let c = scene_constraints(&s, DesignRef::Netlist(&nl), &[&slow, &fast]).unwrap();
        let (one, env, _) = crate::load::constraints(&s, &nl, &fast).unwrap();
        assert_eq!((&c.sdc, c.envs.len(), &c.envs[1]), (&one, 2, &env));
        assert_eq!(c.sdc.clocks.len(), 1);
        let mut ps = lib("ps", true, 1.0);
        ps.time_scale = 1e-12;
        let ps = [ps];
        let why = scene_constraints(&s, DesignRef::Netlist(&nl), &[&slow, &ps]).unwrap_err();
        assert!(why.contains("scene 1") && why.contains("one mode"), "{why}");
    }
}
