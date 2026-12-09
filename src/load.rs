// SPDX-License-Identifier: Apache-2.0
//! A design read by loom, as this timer reads it (feature `loom`): the netlist ([`netlist`]) and
//! the constraints ([`search_sdc_on`], [`sdc_env`]). Everything loom read that the timer cannot
//! represent is REFUSED with a reason, never dropped: a construct left out here would time a
//! different design than the one written. The Liberty is the timer's own reader's.
//!
//! The netlist is laid out in the order the reference network (OpenSTA's `ConcreteNetwork`, read
//! by its `VerilogReader`) gives it, because the graph is numbered from that order and an
//! equal-slack tie is decided by it:
//! - instances in NAME order (the top's children are a `std::map` by name), which is the order
//!   the graph makes their vertices and gate edges in;
//! - ports in HEADER order across directions, a bus's left index first (`linkNetwork`);
//! - a net's port FIRST, then its pins in REVERSE connection order (`ConcreteNet::addPin`
//!   prepends), connections made statement by statement as the module is written. The port is the
//!   net's term, and `visitConnectedPins` visits the terms before the pins — the order wire edges
//!   are made in and a net's pin capacitances are summed in (in float: the order is the last
//!   bit);
//! - nets in the order of their driver — leaf instances' drivers in instance order, each cell's
//!   ports in library order, then the input ports — because the reference makes wire edges per
//!   driver (`makeWireEdges`), and this timer makes them per net.

use std::collections::HashMap;

use vyges_loom::netlist::CompactDesign;

use crate::liberty::{Direction, Library};
use crate::netlist::{inst, Conn, Net, Netlist, PortDir};

/// A design as the timer reads it: the netlist, and the nets the reader holds constant
/// ([`crate::sim::constant_nets`]: `supply0` / `supply1` nets, and the `zero_` / `one_` nets every
/// `1'b0` / `1'b1` connection is bound to). The constants reach the search through
/// [`design_constraints`].
#[derive(Debug, Clone)]
pub struct Design {
    pub netlist: Netlist,
    pub constant_nets: Vec<(String, bool)>,
}

/// The top module of `design` as the timer's netlist, its cells linked in `libs` (the first
/// library that has a cell wins, as the reference links). Err names the first construct the
/// timer cannot represent — and a constant net, which only [`design`] carries to the search.
pub fn netlist(design: &CompactDesign, libs: &[Library]) -> Result<Netlist, String> {
    let d = self::design(design, libs)?;
    match d.constant_nets.first() {
        Some((n, _)) => Err(format!("net {n} is held constant (a pin tied to a constant, or a supply net): read the design with load::design so the simulation takes it")),
        None => Ok(d.netlist),
    }
}

/// [`netlist`] with the constant nets kept: each pin tied to `1'b0` / `1'b1` is a pin of the net
/// [`crate::sim::ZERO_NET`] / [`crate::sim::ONE_NET`], as the reader binds it
/// (`VerilogConstantNetNameIterator`, `ensureNetBinding`).
pub fn design(design: &CompactDesign, libs: &[Library]) -> Result<Design, String> {
    let m = design.top();
    let name = design.str(m.name);
    // What loom read and the timer has no place for.
    if m.has_bundle_ports() {
        return Err(format!("module {name}: a port bundle (`.X(expr)` in the header) is not modelled"));
    }
    if m.skipped_assigns > 0 {
        return Err(format!("module {name}: {} assigns of unequal widths (reference warning 203) are not modelled", m.skipped_assigns));
    }
    if m.unbound_pins > 0 {
        return Err(format!("module {name}: {} unbound instance pins are not modelled", m.unbound_pins));
    }
    if m.behavioural > 0 {
        return Err(format!("module {name}: {} behavioural constructs: not a structural netlist", m.behavioural));
    }
    if let Some(p) = m.undirected.first() {
        return Err(format!("module {name}: port {} has no direction (reference warning 166); not modelled", design.str(*p)));
    }
    let find_cell = |cell: &str| libs.iter().find_map(|l| l.cells.get(cell));
    // ports, header order
    let dir_of: HashMap<_, PortDir> = m
        .inputs
        .iter()
        .map(|s| (*s, PortDir::Input))
        .chain(m.outputs.iter().map(|s| (*s, PortDir::Output)))
        .chain(m.inouts.iter().map(|s| (*s, PortDir::Inout)))
        .collect();
    let ports: Vec<(String, PortDir)> = m.port_bits().iter().map(|s| (design.str(*s).to_string(), dir_of[s])).collect();
    // instances, name order; `order[k]` is the k-th instance as written
    let mut by_name: Vec<usize> = (0..m.insts.len()).collect();
    by_name.sort_by(|&a, &b| design.str(m.insts[a].name).cmp(design.str(m.insts[b].name)));
    let mut index = vec![0; m.insts.len()];
    for (k, &w) in by_name.iter().enumerate() {
        index[w] = k;
    }
    let mut insts = Vec::with_capacity(m.insts.len());
    for &w in &by_name {
        let x = &m.insts[w];
        let (iname, cname) = (design.str(x.name), design.str(x.cell));
        if design.module(cname).is_some() {
            return Err(format!("instance {iname}: module {cname} is hierarchy, which is not modelled (flatten first)"));
        }
        if find_cell(cname).is_none() {
            return Err(format!("instance {iname}: cell {cname} is in no library read"));
        }
        insts.push(inst(iname, cname));
    }
    // each net's terms and pins as the reference links them, nets in first-connection order
    let (mut nets, port_net) = link_nets(design, libs, &ports, &index)?;
    // nets in their driver's order (`makeWireEdges`); a net with no driver after, as connected
    let mut rank: Vec<usize> = vec![usize::MAX; nets.len()];
    let mut next = 0;
    let mut pins_of: Vec<Vec<(&str, usize)>> = vec![Vec::new(); insts.len()];
    for (k, (_, pins)) in nets.iter().enumerate() {
        for c in pins {
            if let Conn::Inst(i, p) = c {
                pins_of[*i].push((p.as_str(), k));
            }
        }
    }
    for (i, x) in insts.iter().enumerate() {
        let cell = find_cell(&x.1).expect("every instance's cell was found above");
        for port in cell.ports.iter().filter(|p| matches!(p.direction, Direction::Output | Direction::Tristate | Direction::Bidirect)) {
            for &(_, k) in pins_of[i].iter().filter(|(p, _)| *p == port.name) {
                if rank[k] == usize::MAX {
                    rank[k] = next;
                    next += 1;
                }
            }
        }
    }
    for (i, (_, dir)) in ports.iter().enumerate() {
        if matches!(dir, PortDir::Input | PortDir::Inout) {
            let k = port_net[i];
            debug_assert!(nets[k].1.contains(&Conn::Port(i)));
            if rank[k] == usize::MAX {
                rank[k] = next;
                next += 1;
            }
        }
    }
    let mut order: Vec<usize> = (0..nets.len()).collect();
    order.sort_by_key(|&k| rank[k]); // stable: undriven nets keep their first-connection order
    let nets = order.into_iter().map(|k| std::sync::Arc::new(Net { name: nets[k].0.clone(), pins: std::mem::take(&mut nets[k].1) })).collect();
    let netlist = Netlist { insts, ports, nets };
    let supply: Vec<(String, bool)> = m.constants.iter().map(|(n, v)| (design.str(*n).to_string(), *v)).collect();
    let constant_nets = crate::sim::constant_nets(&netlist, &supply);
    Ok(Design { netlist, constant_nets })
}

/// A linked net: its name, then its terms and pins as the reference walks them.
type LinkedNet = (String, Vec<Conn>);

/// One net while the top is linked: its name, the net it was merged into, its pins and its port
/// terms in the order each was added (the reference PREPENDS both, so the lists it walks are these
/// reversed), and the place of its first pin among every pin connected.
struct LinkNet<'a> {
    name: &'a str,
    into: Option<usize>,
    pins: Vec<Conn>,
    terms: Vec<usize>,
    first: usize,
}

/// The nets as `linkNetwork` makes them.
struct Linker<'a> {
    ids: HashMap<&'a str, usize>,
    nets: Vec<LinkNet<'a>>,
    seq: usize,
}

impl<'a> Linker<'a> {
    /// `VerilogBindingTbl::ensureNetBinding`: the net of a name, made if new, followed to the net
    /// that survived its merges (`ConcreteBindingTbl::find`).
    fn ensure(&mut self, name: &'a str) -> usize {
        let k = *self.ids.entry(name).or_insert_with(|| {
            self.nets.push(LinkNet { name, into: None, pins: Vec::new(), terms: Vec::new(), first: usize::MAX });
            self.nets.len() - 1
        });
        self.find(k)
    }

    fn find(&self, mut k: usize) -> usize {
        while let Some(t) = self.nets[k].into {
            k = t;
        }
        k
    }

    /// `makeTerm(pin, net)` for a top port bit.
    fn make_term(&mut self, port: usize, name: &'a str) {
        let k = self.ensure(name);
        self.nets[k].terms.push(port);
    }

    /// `ConcreteNet::addPin`.
    fn add_pin(&mut self, name: &'a str, c: Conn) {
        let k = self.ensure(name);
        self.nets[k].first = self.nets[k].first.min(self.seq);
        self.seq += 1;
        self.nets[k].pins.push(c);
    }

    /// `mergeAssignNet` at the top, both nets one level: `mergeInto(lhs, rhs)`. The right-hand net
    /// survives; `ConcreteNet::mergeInto` walks the left's pins, then its terms, from the head
    /// and prepends each to the survivor's, so in the order added they follow the survivor's,
    /// reversed. A net merged into itself is left alone.
    fn merge_assign(&mut self, lhs: &'a str, rhs: &'a str) {
        let (l, r) = (self.ensure(lhs), self.ensure(rhs));
        if l == r {
            return;
        }
        let pins = std::mem::take(&mut self.nets[l].pins);
        self.nets[r].pins.extend(pins.into_iter().rev());
        let terms = std::mem::take(&mut self.nets[l].terms);
        self.nets[r].terms.extend(terms.into_iter().rev());
        self.nets[r].first = self.nets[r].first.min(self.nets[l].first);
        self.nets[l].into = Some(r);
    }
}

/// The top's nets as the reference links them (`linkNetwork`, then `makeModuleInstBody`): each
/// port bit's term on the net of its name, in header order; then the statements in the order
/// written — an instance's pins as it is reached (connections, then the constant ties loom keeps
/// apart), an `assign` merging its two nets where it stands ([`Linker::merge_assign`]). A net is
/// named by the net that survived, and lists its terms, then its pins, each as the reference walks
/// them. Nets in first-connection order, a net with no pin after, in port order. Returns the nets
/// and each port's net.
///
/// Refused: an alias whose place among the instances loom does not know (a module not read from a
/// file), a constant other than `1'b0` / `1'b1` assigned, a held-constant net merged away (the
/// reference holds the net it was declared on, which the merge empties), and an alias naming a
/// bit of a one-bit vector the connections call by its bare name.
fn link_nets(design: &CompactDesign, libs: &[Library], ports: &[(String, PortDir)], index: &[usize]) -> Result<(Vec<LinkedNet>, Vec<usize>), String> {
    let m = design.top();
    let name = design.str(m.name);
    if m.alias_at.len() != m.aliases.len() {
        return Err(format!("module {name}: assign aliases whose place among the instances is unknown (a module not read from a file) are not modelled"));
    }
    let side = |s: &vyges_loom::netlist::Sym| -> Result<&str, String> {
        match design.str(*s) {
            "1'b0" => Ok(crate::sim::ZERO_NET),
            "1'b1" => Ok(crate::sim::ONE_NET),
            t if t.contains('\'') => Err(format!("module {name}: assign of the constant {t} is not modelled")),
            t => Ok(t),
        }
    };
    let aliases = m.aliases.iter().map(|(l, r)| Ok((side(l)?, side(r)?))).collect::<Result<Vec<_>, String>>()?;
    let find_cell = |cell: &str| libs.iter().find_map(|l| l.cells.get(cell));
    let mut written: Vec<Vec<(&str, &str)>> = Vec::with_capacity(m.insts.len());
    for x in &m.insts {
        let mut cs = Vec::new();
        for (p, n) in m.conns_as_written(x) {
            cs.push((design.str(p), design.str(n)));
        }
        written.push(cs);
    }
    if !aliases.is_empty() {
        let known: std::collections::HashSet<&str> = ports.iter().map(|(p, _)| p.as_str()).chain(written.iter().flatten().map(|(_, n)| *n)).collect();
        for &(l, r) in &aliases {
            for s in [l, r] {
                if let Some((base, _)) = s.strip_suffix(']').and_then(|t| t.rsplit_once('[')) {
                    if !known.contains(s) && known.contains(base) {
                        return Err(format!("module {name}: assign names {s}, a one-bit vector the connections call {base}: not modelled"));
                    }
                }
            }
        }
    }
    let mut lk = Linker { ids: HashMap::new(), nets: Vec::new(), seq: 0 };
    for (i, (pname, _)) in ports.iter().enumerate() {
        lk.make_term(i, pname.as_str());
    }
    let mut next_alias = 0;
    for (w, x) in m.insts.iter().enumerate() {
        while next_alias < aliases.len() && m.alias_at[next_alias] as usize <= w {
            lk.merge_assign(aliases[next_alias].0, aliases[next_alias].1);
            next_alias += 1;
        }
        let (iname, cname) = (design.str(x.name), design.str(x.cell));
        let cell = find_cell(cname).expect("every instance's cell was found before the link");
        for &(pin, net) in &written[w] {
            if pin.is_empty() {
                return Err(format!("instance {iname}: a positional connection loom could not name is not modelled"));
            }
            if cell.port(pin).is_none() {
                return Err(format!("instance {iname}: cell {cname} has no port {pin}"));
            }
            lk.add_pin(net, Conn::Inst(index[w], pin.to_string()));
        }
        // a constant on a pin: the pin is on the reader's constant net of that value
        for (p, v) in m.ties(x) {
            let pin = design.str(*p);
            if cell.port(pin).is_none() {
                return Err(format!("instance {iname}: cell {cname} has no port {pin}"));
            }
            lk.add_pin(if *v { crate::sim::ONE_NET } else { crate::sim::ZERO_NET }, Conn::Inst(index[w], pin.to_string()));
        }
    }
    for &(l, r) in &aliases[next_alias..] {
        lk.merge_assign(l, r);
    }
    for (c, _) in &m.constants {
        let c = design.str(*c);
        if let Some(&k) = lk.ids.get(c) {
            if lk.nets[k].into.is_some() {
                return Err(format!("module {name}: net {c} is held constant and merged into {} by an assign: not modelled", lk.nets[lk.find(k)].name));
            }
        }
    }
    for c in [crate::sim::ZERO_NET, crate::sim::ONE_NET] {
        if let Some(&k) = lk.ids.get(c) {
            if lk.nets[k].into.is_some() {
                return Err(format!("module {name}: the constant net {c} merged into {} by an assign: not modelled", lk.nets[lk.find(k)].name));
            }
        }
    }
    // survivors with a pin, by their first pin; then those with only terms, by their first port
    let mut live: Vec<usize> = (0..lk.nets.len()).filter(|&k| lk.nets[k].into.is_none() && !(lk.nets[k].pins.is_empty() && lk.nets[k].terms.is_empty())).collect();
    let key = |k: usize| {
        let n = &lk.nets[k];
        if n.pins.is_empty() {
            (1, n.terms.iter().copied().min().unwrap_or(usize::MAX))
        } else {
            (0, n.first)
        }
    };
    live.sort_by_key(|&k| key(k));
    let mut at = vec![usize::MAX; lk.nets.len()];
    for (j, &k) in live.iter().enumerate() {
        at[k] = j;
    }
    let port_net = ports.iter().map(|(p, _)| at[lk.find(lk.ids[p.as_str()])]).collect();
    let nets = live
        .into_iter()
        .map(|k| {
            let n = &mut lk.nets[k];
            let mut conns: Vec<Conn> = n.terms.iter().rev().map(|&i| Conn::Port(i)).collect();
            conns.extend(std::mem::take(&mut n.pins).into_iter().rev());
            (n.name.to_string(), conns)
        })
        .collect();
    Ok((nets, port_net))
}

// ---- the constraints ---------------------------------------------------------------------------
// loom keeps an SDC as written (values in the library's units, objects as named); the timer keeps
// seconds and farads in `f32` through the user unit (`Unit::userToSta`), and only what it models.
// Each function refuses, with the command and flag named, what it does not map.

/// The design as an SDC object query sees it (`Sdc::parse_with`): the netlist's ports (direction
/// as the reference names it), instances, and instance pins with the direction of their liberty
/// port and their net — so `[get_ports {d[*]}]`, `[all_inputs]` and the like name what the
/// reference's queries name rather than staying unexpanded.
pub fn sdc_design(nl: &Netlist, libs: &[Library]) -> vyges_loom::sdc::SdcDesign {
    let dir_name = |d: &Direction| match d {
        Direction::Input => "input",
        Direction::Output => "output",
        Direction::Tristate => "tristate",
        Direction::Bidirect => "bidirect",
        Direction::Internal => "internal",
        Direction::Unknown => "unknown",
    };
    let ports = nl
        .ports
        .iter()
        .map(|(n, d)| (n.clone(), match d { PortDir::Input => "input", PortDir::Output => "output", PortDir::Inout => "bidirect" }.to_string()))
        .collect();
    let mut pins = Vec::new();
    for net in &nl.nets {
        for c in &net.pins {
            if let Conn::Inst(i, p) = c {
                let dir = link_cell(libs, &nl.insts[*i].1).and_then(|cell| cell.port(p)).map_or("unknown", |port| dir_name(&port.direction));
                pins.push((*i, p.clone(), dir.to_string(), Some(net.name.clone())));
            }
        }
    }
    // `libs` (the group names an operating condition or wire load model is looked up in): this
    // reader's libraries do not keep them, so those lookups are not checked here
    vyges_loom::sdc::SdcDesign { ports, insts: nl.insts.iter().map(|i| (**i).clone()).collect(), pins, libs: Vec::new(), ..Default::default() }
}

/// `[get_ports P …]` against the netlist: each pattern's ports (`object_matches`, the reference's
/// bus-aware match), in port order, each once — loom keeps a query's patterns as written. A
/// pattern no port matches names nothing (the reference warns and applies the command to the
/// ports it found), said in `notes`. The every-input collection `*INPUTS*` is kept.
fn ports_matching(names: &[String], nl: &Netlist, cmd: &str, notes: &mut Vec<String>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for n in names {
        if n == "*INPUTS*" {
            out.push(n.clone());
            continue;
        }
        let hits: Vec<&String> = nl.ports.iter().map(|(p, _)| p).filter(|p| vyges_loom::sdc::object_matches(n, p)).collect();
        if hits.is_empty() {
            notes.push(format!("{cmd} [get_ports {n}]: no port matches; nothing applied"));
        }
        for h in hits {
            if !out.contains(h) {
                out.push(h.clone());
            }
        }
    }
    out
}

/// Whether a name is a pattern (`*` / `?`) rather than one object.
fn is_pattern(name: &str) -> bool {
    name.contains(['*', '?'])
}

/// The constraints with every port pattern expanded to the ports it names ([`ports_matching`]):
/// I/O delays, loads and input transitions, driving cells and clock sources. Pin objects are
/// found where they are read ([`pin_objects`]).
fn expanded_ports(s: &vyges_loom::sdc::Sdc, nl: &Netlist, notes: &mut Vec<String>) -> Result<vyges_loom::sdc::Sdc, String> {
    let mut s = s.clone();
    for (list, cmd) in [(&mut s.input_delays, "set_input_delay"), (&mut s.output_delays, "set_output_delay")] {
        for d in list.iter_mut().filter(|d| d.accessor == "get_ports" && !d.default) {
            d.ports = ports_matching(&d.ports, nl, cmd, notes);
        }
    }
    for e in s.env.iter_mut().filter(|e| e.accessor == "get_ports") {
        e.objects = ports_matching(&e.objects, nl, &e.cmd, notes);
    }
    for d in &mut s.driving_cells {
        d.objects = ports_matching(&d.objects, nl, "set_driving_cell", notes);
    }
    for c in &mut s.clocks {
        if c.sources.iter().any(|x| is_pattern(x)) {
            c.sources = ports_matching(&c.sources, nl, "create_clock", notes);
        }
    }
    Ok(s)
}

/// `-from [all_registers]` (no options) in the exceptions, as the pins it starts paths at:
/// every register clock pin on a net. Rules: `all_registers` with no options is every leaf
/// instance with a register clock pin (`LibertyPort::isRegClk`: the from port of a clock-to-Q or
/// enable-to-Q arc), and a `-from` naming an instance matches a path whose start pin is on it
/// (`Sdc::exceptionFromStates`, instances after pins) — a register's paths start at its clock
/// pin. The reference's `write_sdc` writes this collection back since OpenSTA `842c479`. A `-to`
/// or `-through` on it, or an option, stays refused (an instance `-to` matches its input pins).
/// Needs the libraries: [`crate::scenes::mode_search_sdc`] callers apply it first.
pub fn registers_expanded(s: &mut vyges_loom::sdc::Sdc, nl: &Netlist, libs: &[Library]) {
    let is_reg_clk = |cell: &str, port: &str| link_cell(libs, cell).is_some_and(|c| c.arc_sets.iter().any(|a| a.from == port && matches!(a.role, crate::liberty::Role::RegClkToQ | crate::liberty::Role::LatchEnToQ)));
    let mut at: Vec<(usize, usize, String)> = Vec::new();
    for net in &nl.nets {
        for c in &net.pins {
            if let Conn::Inst(i, port) = c {
                let cell = &nl.insts[*i].1;
                if is_reg_clk(cell, port) {
                    let order = link_cell(libs, cell).and_then(|c| c.ports.iter().position(|p| &p.name == port)).unwrap_or(usize::MAX);
                    at.push((*i, order, format!("{}/{port}", nl.insts[*i].0)));
                }
            }
        }
    }
    at.sort();
    at.dedup();
    let pins: Vec<String> = at.into_iter().map(|(_, _, n)| n).collect();
    fn expand(o: &mut vyges_loom::sdc::Objects, pins: &[String]) {
        if matches!(o.accessor.as_str(), "list" | "concat") {
            o.items.iter_mut().for_each(|x| expand(x, pins));
            o.names = o.items.iter().flat_map(|x| x.names.clone()).collect();
        } else if o.accessor == "all_registers" && o.flags.is_empty() && o.keys.is_empty() {
            o.accessor = "get_pins".into();
            o.names = pins.to_vec();
        }
    }
    for e in &mut s.exceptions {
        e.args.iter_mut().filter(|(f, _)| f == "-from").for_each(|(_, o)| expand(o, &pins));
    }
    for x in &mut s.other_exceptions {
        x.args.iter_mut().filter(|(f, _)| f == "-from").for_each(|(_, o)| expand(o, &pins));
    }
    for d in &mut s.path_delays {
        d.objects.iter_mut().filter(|(f, _)| f == "-from").for_each(|(_, o)| expand(o, &pins));
    }
}

/// The constraints a standalone timer applies, from loom's SDC: the clocks, I/O delays and path
/// delays the search reads ([`search_sdc_on`], clocks ideal unless `set_propagated_clock` names
/// them) and the loads, slews and drives delay calculation reads ([`sdc_env`]) — or Err naming
/// the first command that would move a slack and that the timer does not model. Design-rule
/// limits, and commands that move no slack, are returned as notes.
pub fn constraints(s: &vyges_loom::sdc::Sdc, nl: &Netlist, libs: &[Library]) -> Result<(crate::sdc::Sdc, crate::graph::SdcEnv, Vec<String>), String> {
    constraints_with(s, nl, libs, None)
}

/// [`constraints`] on a [`Design`]: the logic simulation's constants too — the design's constant
/// nets, `set_logic_zero` / `set_logic_one` / `set_logic_dc` and `set_case_analysis` — in
/// [`crate::graph::SdcEnv::constants`], where delay calculation and the search read them. The
/// simulation's warnings (a propagated value against a constraint's) are notes.
pub fn design_constraints(s: &vyges_loom::sdc::Sdc, d: &Design, libs: &[Library]) -> Result<(crate::sdc::Sdc, crate::graph::SdcEnv, Vec<String>), String> {
    constraints_with(s, &d.netlist, libs, Some(&d.constant_nets))
}

/// Each pin or port a `set_case_analysis` (or `set_logic_*`) command names, with the value it holds
/// (`None`: a transition or don't-care), a later command replacing an earlier on the same pin
/// (`Sdc::setCaseAnalysis` / `setLogicValue` are maps). The values the reference takes: `0`,
/// `zero`, `1`, `one`, `rise`, `rising`, `fall`, `falling`; `set_logic_dc` is `X`.
fn logic_values(cmds: &[vyges_loom::sdc::LogicValueCmd], nl: &Netlist) -> Result<HashMap<String, Option<crate::sim::Logic>>, String> {
    use crate::sim::Logic;
    let mut out = HashMap::new();
    for c in cmds {
        let value = match c.value.as_str() {
            "0" | "zero" => Some(Logic::Zero),
            "1" | "one" => Some(Logic::One),
            "rise" | "rising" => Some(Logic::Rise),
            "fall" | "falling" => Some(Logic::Fall),
            "X" => None,
            v => return Err(format!("{}: value {v} is not one the reference takes", c.cmd)),
        };
        for o in &c.objects {
            if is_pattern(o) {
                return Err(format!("{} {o}: a pattern is not expanded by this timer", c.cmd));
            }
            let found = nl.ports.iter().any(|(p, _)| p == o) || o.rsplit_once('/').is_some_and(|(i, _)| nl.insts.iter().any(|x| x.0 == i));
            if !found {
                return Err(format!("{} {o}: no such pin or port", c.cmd));
            }
            out.insert(o.clone(), value);
        }
    }
    Ok(out)
}

/// Whether leaving `cmd` unapplied can move a slack here: everything but the directives no timer
/// consults (loom's `BENIGN_FOR_TIMING`: area and power limits, voltage areas, …) and the
/// design-rule limits, which this timer reads and does not check.
/// `set_drive 0`, with no `set_input_transition` or `set_driving_cell` in the constraints: the
/// reference seeds the port at `load × 0` — no delay, a zero slew — and its drive resistance reads
/// 0, which is what an undriven port has here, so it moves no slack. Any other value, or a zero
/// beside an input transition (which a drive resistance overrides) or a driving cell, still does.
fn zero_drive_is_ideal(k: &vyges_loom::sdc::KeptCmd, s: &vyges_loom::sdc::Sdc) -> bool {
    k.cmd == "set_drive" && k.number(0) == Some(0.0) && s.driving_cells.is_empty() && !s.env.iter().any(|e| e.cmd == "set_input_transition")
}

fn moves_a_slack(cmd: &str) -> bool {
    const DESIGN_RULES: [&str; 4] = ["set_max_capacitance", "set_max_transition", "set_max_fanout", "set_min_capacitance"];
    !vyges_loom::sdc::BENIGN_FOR_TIMING.contains(&cmd) && !DESIGN_RULES.contains(&cmd)
}

fn constraints_with(s: &vyges_loom::sdc::Sdc, nl: &Netlist, libs: &[Library], constant_nets: Option<&[(String, bool)]>) -> Result<(crate::sdc::Sdc, crate::graph::SdcEnv, Vec<String>), String> {
    constraints_mode(s, nl, libs, constant_nets).map(|m| (m.sdc, m.env, m.notes))
}

/// One mode's constraints as read for one scene's libraries ([`constraints_mode`]), with what
/// another scene of the same mode reads its own environment from ([`ModeRead::scene_env`]).
pub(crate) struct ModeRead {
    pub sdc: crate::sdc::Sdc,
    pub env: crate::graph::SdcEnv,
    pub notes: Vec<String>,
    /// The constraints with their port patterns expanded: what `sdc_env` reads.
    expanded: vyges_loom::sdc::Sdc,
}

impl ModeRead {
    /// Another scene's environment in the same mode: its own `sdc_env` (its libraries' loads and
    /// slews), the mode's derates, and the mode's one simulation (`Mode::sim_`: the reference
    /// evaluates constants once per mode, on the link cells, not per scene).
    pub fn scene_env(&self, nl: &Netlist, libs: &[Library]) -> Result<crate::graph::SdcEnv, String> {
        let mut env = sdc_env(&self.expanded, libs, nl)?;
        env.derates.clone_from(&self.env.derates);
        env.constants.clone_from(&self.env.constants);
        env.sim_transitions.clone_from(&self.env.sim_transitions);
        Ok(env)
    }
}

/// [`constraints_with`], keeping what [`ModeRead::scene_env`] needs.
pub(crate) fn constraints_mode(s: &vyges_loom::sdc::Sdc, nl: &Netlist, libs: &[Library], constant_nets: Option<&[(String, bool)]>) -> Result<ModeRead, String> {
    // everything loom read and carries in no record (`Sdc::not_applied`, the rejected commands
    // and unevaluated queries among them): refused if it can move a slack, else a note
    let mut notes = Vec::new();
    for n in s.not_applied() {
        if n.affects_timing {
            return Err(format!("{} ({}): not modelled by this timer", n.command, n.why));
        }
        notes.push(format!("{}: {} (no slack moves with it)", n.command, n.why));
    }
    let simulated = constant_nets.is_some();
    let refused: [(&str, bool); 6] = [
        ("set_case_analysis", !simulated && !s.case_values.is_empty()),
        ("set_logic_zero / set_logic_one / set_logic_dc", !simulated && !s.logic_values.is_empty()),
        ("set_disable_timing", !s.disabled_timing.is_empty()),
        ("set_sense / set_clock_sense", !s.senses.is_empty()),
        ("set_disable_clock_gating_check", !s.disabled_gating_checks.is_empty()),
        ("set_path_margin", s.other_exceptions.iter().any(|x| x.cmd == "set_path_margin")),
    ];
    if let Some((what, _)) = refused.iter().find(|(_, set)| *set) {
        return Err(format!("{what}: not modelled by this timer"));
    }
    // a command kept as written (loom's `Sdc::kept`) by the same rule as the rest: refused if it
    // can move a slack, else a note with its count
    let mut kept: Vec<(&str, usize)> = Vec::new();
    for k in &s.kept {
        if moves_a_slack(&k.cmd) && !zero_drive_is_ideal(k, s) {
            return Err(format!("{} (kept as written): not modelled by this timer", k.cmd));
        }
        match kept.iter_mut().find(|(c, _)| *c == k.cmd) {
            Some((_, n)) => *n += 1,
            None => kept.push((&k.cmd, 1)),
        }
    }
    for (c, n) in kept {
        let times = if n == 1 { String::new() } else { format!(" ({n} commands)") };
        notes.push(format!("{c}{times}: kept and written back, not applied (no slack moves with it)"));
    }
    // design-rule limits are carried, and move no slack: read, not checked
    if s.max_fanout.is_some() || !s.max_fanout_objects.is_empty() {
        notes.push("set_max_fanout: a design-rule limit, read and not checked".into());
    }
    if s.max_transition.is_some() || !s.max_transition_objects.is_empty() {
        notes.push("set_max_transition: a design-rule limit, read and not checked".into());
    }
    if s.max_capacitance.is_some() || !s.max_capacitance_objects.is_empty() {
        notes.push("set_max_capacitance: a design-rule limit, read and not checked".into());
    }
    let mut s = expanded_ports(s, nl, &mut notes)?;
    registers_expanded(&mut s, nl, libs);
    let lib0 = libs.first().ok_or("constraints before any liberty library")?;
    let (sdc, derates) = mode_search(&mut s, nl, lib0.time_scale, false, &mut notes)?;
    let mut env = sdc_env(&s, libs, nl)?;
    env.derates = derates;
    if let Some(constant_nets) = constant_nets {
        let (logic, case) = (logic_values(&s.logic_values, nl)?, logic_values(&s.case_values, nl)?);
        let v = crate::sim::simulate(libs, nl, constant_nets, &logic, &case)?;
        env.constants = v.constants.into();
        env.sim_transitions = v.transitions;
        notes.extend(v.warnings.into_iter().map(|w| format!("sim: {w}")));
    }
    Ok(ModeRead { sdc, env, notes, expanded: s })
}

/// The search's constraints as one mode holds them (`Mode::sdc_`), whatever command searches
/// them: the timer's own report ([`constraints_mode`]) and a repair's search
/// ([`crate::scenes::mode_search_sdc`]) read the SAME constraints, so a slack the repair ranks
/// is the slack the timer reports. Takes out of `s` what goes elsewhere: the uncertainties, the
/// clock groups and transitions (per clock), the false / multicycle / group paths (one list in
/// creation order) and the derates (returned, for the graph). `propagated`: the run's command
/// made every clock the file names in no `set_propagated_clock` propagated.
fn mode_search(s: &mut vyges_loom::sdc::Sdc, nl: &Netlist, time_scale: f32, propagated: bool, notes: &mut Vec<String>) -> Result<(crate::sdc::Sdc, Option<Box<crate::graph::DerateFactors>>), String> {
    // uncertainties are applied per clock below; the search's design-wide refusal is for rsz
    let uncertainties = std::mem::take(&mut s.uncertainties);
    (s.setup_uncertainty, s.hold_uncertainty) = (0.0, 0.0);
    // false paths go to the search with the path delays (one priority ranks them); the search's
    // design-wide refusal of exceptions is for rsz
    let exceptions = std::mem::take(&mut s.exceptions);
    // clock groups likewise: per clock below (`async_groups` is their merged projection)
    let groups = std::mem::take(&mut s.clock_groups);
    s.async_groups.clear();
    // derates too: onto the graph below (`late_derate` / `early_derate` are their projection)
    let derates = timing_derates(&std::mem::take(&mut s.derates))?;
    (s.late_derate, s.early_derate) = (None, None);
    // group paths after the false paths below (the search's reader would read them first)
    let group_cmds = std::mem::take(&mut s.other_exceptions);
    let mut sdc = search_sdc_on(s, nl, time_scale, propagated, false)?;
    clock_uncertainties(&uncertainties, &mut sdc.clocks, time_scale)?;
    clock_groups(&groups, &mut sdc.clocks)?;
    clock_transitions(&s.clock_transitions, &mut sdc.clocks, time_scale, notes)?;
    // what `get_pins` patterns match: built once, and only when a pattern needs it
    let pins = std::cell::OnceCell::new();
    let falses = timing_exceptions_made(&exceptions, s, nl, &pins)?;
    if !falses.is_empty() && !sdc.path_delays.is_empty() {
        return Err("set_false_path / set_multicycle_path with set_max_delay / set_min_delay: not modelled (the ids across them are the order they were made in)".into());
    }
    let groups = group_paths_made(&group_cmds, s, nl, &pins)?;
    // Group paths beside path delays: their relative ids decide nothing ([`search_sdc_on`]).
    sdc.path_delays.extend(in_creation_order(falses, groups)?);
    Ok((sdc, derates))
}

/// [`mode_search`] on a loom-parsed SDC as written (its port patterns expanded first).
pub(crate) fn mode_search_sdc(s: &vyges_loom::sdc::Sdc, nl: &Netlist, time_scale: f32, propagated: bool) -> Result<(crate::sdc::Sdc, Vec<String>), String> {
    let mut notes = Vec::new();
    let mut s = expanded_ports(s, nl, &mut notes)?;
    let (sdc, _) = mode_search(&mut s, nl, time_scale, propagated, &mut notes)?;
    Ok((sdc, notes))
}

/// `set_clock_uncertainty` as the reference's command sets it, in file order, the later value
/// replacing the earlier for the same target and min/max (`ClockUncertainties::setValue`):
/// `-setup` alone sets the max (setup) value, `-hold` alone the min, else both. On clocks
/// (`get_clocks`, `all_clocks`, or a bare clock name — `parse_clk_port_pin_arg` takes a clock
/// first): the clock's own. With `-from`/`-to` (`-rise_from`, `-fall_to`, … or `-rise`/`-fall`
/// after `-to`): each pair's inter-clock value. On pins or ports: refused.
/// Every `set_clock_groups` as the reference applies it (`Sdc::makeClkGroupExclusions`): each
/// `-group`'s names resolved against the defined clocks (`get_clocks_warn`: a name matching none
/// is dropped, and a group left empty is not made); then, per command not `-asynchronous
/// -allow_paths`, clocks in different groups are cut apart, and a command of ONE group cuts its
/// clocks from every other clock ([`vyges_loom::sdc::clocks_unrelated`], over the resolved
/// groups). A clock in two groups of one command is refused: the reference cuts it from the
/// clocks of both.
fn clock_groups(cgs: &[vyges_loom::sdc::ClockGroups], clocks: &mut [crate::sdc::Clock]) -> Result<(), String> {
    let mut resolved = Vec::new();
    for cg in cgs {
        let mut groups: Vec<Vec<String>> = Vec::new();
        for g in &cg.groups {
            let mut names: Vec<String> = Vec::new();
            for c in clocks.iter() {
                if g.iter().any(|n| vyges_loom::sdc::object_matches(n, &c.name)) {
                    names.push(c.name.clone());
                }
            }
            if !names.is_empty() {
                groups.push(names);
            }
        }
        for c in clocks.iter() {
            if groups.iter().filter(|g| g.contains(&c.name)).count() > 1 {
                return Err(format!("set_clock_groups: clock {} in two groups of one command: not modelled", c.name));
            }
        }
        resolved.push(vyges_loom::sdc::ClockGroups { groups, ..cg.clone() });
    }
    let names: Vec<String> = clocks.iter().map(|c| c.name.clone()).collect();
    for (i, c) in clocks.iter_mut().enumerate() {
        c.excluded = (0..names.len()).filter(|&j| j != i && vyges_loom::sdc::clocks_unrelated(&resolved, &names[i], &names[j])).collect();
    }
    Ok(())
}

/// Every `set_clock_transition` in order (`set_clock_slew_cmd`): the value (`time_ui_sta`) on
/// each named clock for `-rise` / `-fall` (else both) and `-min` / `-max` (else both), a later
/// command overwriting what it sets. A virtual clock takes none (Warning 419, a note here).
/// Every `set_timing_derate` without objects as the reference sets it (`set_timing_derate` in
/// `Sdc.tcl` → `DeratingFactorsGlobal::setFactor`): `-early` (min) or `-late` (max), one required;
/// `-clock` / `-data` (neither: both); `-rise` / `-fall` (neither: both); the types named among
/// `-cell_delay`, `-cell_check`, `-net_delay`, and with none of them cell and net delays but NOT
/// cell checks. A later command overwrites what it sets. The factor is the command's `float`.
/// Objects (cells, instances, nets) are refused. None with no command.
pub fn timing_derates(ds: &[vyges_loom::sdc::EnvCmd]) -> Result<Option<Box<crate::graph::DerateFactors>>, String> {
    use crate::graph::{DERATE_CELL_CHECK, DERATE_CELL_DELAY, DERATE_CLK, DERATE_DATA, DERATE_NET_DELAY};
    use crate::liberty::{FALL, MAX, MIN, RISE};
    if ds.is_empty() {
        return Ok(None);
    }
    let mut f: crate::graph::DerateFactors = [[[[None; 2]; 2]; 2]; 3];
    for d in ds {
        let known = ["-rise", "-fall", "-early", "-late", "-clock", "-data", "-net_delay", "-cell_delay", "-cell_check"];
        if let Some(x) = d.flags.iter().find(|x| !known.contains(&x.as_str())) {
            return Err(format!("set_timing_derate {x}: not modelled"));
        }
        if !d.objects.is_empty() || !d.accessor.is_empty() {
            return Err("set_timing_derate on cells, instances or nets: not modelled (design-wide factors are)".into());
        }
        let has = |x: &str| d.flags.iter().any(|y| y == x);
        let mm = match (has("-early"), has("-late")) {
            (true, false) => MIN,
            (false, true) => MAX,
            (true, true) => return Err("set_timing_derate: only one of -early and -late can be specified (110)".into()),
            (false, false) => return Err("set_timing_derate: -early or -late must be specified (111)".into()),
        };
        let paths: &[usize] = match (has("-clock"), has("-data")) {
            (true, false) => &[DERATE_CLK],
            (false, true) => &[DERATE_DATA],
            _ => &[DERATE_CLK, DERATE_DATA],
        };
        let rfs: &[usize] = match (has("-rise"), has("-fall")) {
            (true, false) => &[RISE],
            (false, true) => &[FALL],
            _ => &[RISE, FALL],
        };
        let mut kinds: Vec<usize> = Vec::new();
        for (flag, k) in [("-net_delay", DERATE_NET_DELAY), ("-cell_delay", DERATE_CELL_DELAY), ("-cell_check", DERATE_CELL_CHECK)] {
            if has(flag) {
                kinds.push(k);
            }
        }
        if kinds.is_empty() {
            kinds = vec![DERATE_NET_DELAY, DERATE_CELL_DELAY];
        }
        // `check_float`, then the command's `float derate`
        let value = d.value as f32;
        for &k in &kinds {
            for &p in paths {
                for &rf in rfs {
                    f[k][p][rf][mm] = Some(value);
                }
            }
        }
    }
    Ok(Some(Box::new(f)))
}

pub fn clock_transitions(ts: &[vyges_loom::sdc::EnvCmd], clocks: &mut [crate::sdc::Clock], time_scale: f32, notes: &mut Vec<String>) -> Result<(), String> {
    use crate::liberty::{FALL, MAX, MIN, RISE};
    for t in ts {
        if let Some(f) = t.flags.iter().find(|f| !matches!(f.as_str(), "-rise" | "-fall" | "-min" | "-max")) {
            return Err(format!("set_clock_transition {f}: not modelled"));
        }
        if !matches!(t.accessor.as_str(), "get_clocks" | "all_clocks" | "") {
            return Err(format!("set_clock_transition on [{} ...]: not modelled (clocks are)", t.accessor));
        }
        let has = |f: &str| t.flags.iter().any(|x| x == f);
        let rfs: &[usize] = match (has("-rise"), has("-fall")) {
            (true, false) => &[RISE],
            (false, true) => &[FALL],
            _ => &[RISE, FALL],
        };
        let mms: &[usize] = match (has("-min"), has("-max")) {
            (true, false) => &[MIN],
            (false, true) => &[MAX],
            _ => &[MIN, MAX],
        };
        let value = crate::sdc::user_to_sta(t.value, time_scale);
        for c in clocks.iter_mut().filter(|c| t.objects.iter().any(|n| vyges_loom::sdc::object_matches(n, &c.name))) {
            if c.source.is_empty() {
                notes.push(format!("set_clock_transition on the virtual clock {}: none taken (Warning 419)", c.name));
                continue;
            }
            for &rf in rfs {
                for &mm in mms {
                    c.slew[rf][mm] = Some(value);
                }
            }
        }
    }
    Ok(())
}

fn clock_uncertainties(us: &[vyges_loom::sdc::ClockUncertainty], clocks: &mut [crate::sdc::Clock], time_scale: f32) -> Result<(), String> {
    let names: Vec<String> = clocks.iter().map(|c| c.name.clone()).collect();
    let clocks_of = |o: &vyges_loom::sdc::Objects| -> Result<Vec<usize>, String> {
        let names: Vec<usize> = match o.accessor.as_str() {
            "all_clocks" => (0..names.len()).collect(),
            "get_clocks" | "" => {
                let mut out = Vec::new();
                for n in &o.names {
                    let hits: Vec<usize> = (0..names.len()).filter(|&k| vyges_loom::sdc::object_matches(n, &names[k])).collect();
                    if hits.is_empty() && o.accessor.is_empty() {
                        return Err(format!("set_clock_uncertainty on {n}: a pin or port uncertainty, not modelled (clocks are)"));
                    }
                    for k in hits {
                        if !out.contains(&k) {
                            out.push(k);
                        }
                    }
                }
                out
            }
            other => return Err(format!("set_clock_uncertainty on [{other} …]: not modelled (clocks are)")),
        };
        Ok(names)
    };
    for u in us {
        let mm: &[usize] = match (u.setup, u.hold) {
            (true, false) => &[crate::liberty::MAX],
            (false, true) => &[crate::liberty::MIN],
            _ => &[crate::liberty::MIN, crate::liberty::MAX],
        };
        let v = crate::sdc::user_to_sta(u.value, time_scale);
        if u.from.is_empty() && u.to.is_empty() {
            let mut targets = Vec::new();
            for o in &u.written {
                for k in clocks_of(o)? {
                    if !targets.contains(&k) {
                        targets.push(k);
                    }
                }
            }
            for k in targets {
                for &m in mm {
                    clocks[k].uncertainty[m] = Some(v);
                }
            }
            continue;
        }
        let rfs = |r: bool, f: bool| -> Vec<usize> {
            match (r, f) {
                (true, false) => vec![crate::liberty::RISE],
                (false, true) => vec![crate::liberty::FALL],
                _ => vec![crate::liberty::RISE, crate::liberty::FALL],
            }
        };
        let side = |keys: &[&str]| -> Vec<&vyges_loom::sdc::Objects> { u.written_sides.iter().filter(|(k, _)| keys.contains(&k.as_str())).map(|(_, o)| o).collect() };
        let has = |f: &str| u.flags.iter().any(|x| x == f);
        let from_key = u.written_sides.iter().map(|(k, _)| k.as_str()).find(|k| k.ends_with("from")).unwrap_or("-from");
        let to_key = u.written_sides.iter().map(|(k, _)| k.as_str()).find(|k| k.ends_with("to")).unwrap_or("-to");
        let src_rfs = rfs(from_key == "-rise_from", from_key == "-fall_from");
        let tgt_rfs = if to_key == "-to" { rfs(has("-rise"), has("-fall")) } else { rfs(to_key == "-rise_to", to_key == "-fall_to") };
        let mut froms = Vec::new();
        for o in side(&["-from", "-rise_from", "-fall_from"]) {
            froms.extend(clocks_of(&clock_side(o))?);
        }
        let mut tos = Vec::new();
        for o in side(&["-to", "-rise_to", "-fall_to"]) {
            tos.extend(clocks_of(&clock_side(o))?);
        }
        for &f in &froms {
            for &t in &tos {
                let i = match clocks[t].inter_uncertainties.iter().position(|x| x.from == f) {
                    Some(i) => i,
                    None => {
                        clocks[t].inter_uncertainties.push(crate::sdc::InterClockUncertainty { from: f, value: [[[None; 2]; 2]; 2] });
                        clocks[t].inter_uncertainties.len() - 1
                    }
                };
                for &sr in &src_rfs {
                    for &tr in &tgt_rfs {
                        for &m in mm {
                            clocks[t].inter_uncertainties[i].value[sr][tr][m] = Some(v);
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
thread_local! {
    /// How many times [`connected_pins`] was built on this thread (tests of the lazy build).
    static CONNECTED_PINS_BUILT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Every connected instance pin, `inst/port`, in net order: what `get_pins` patterns match.
fn connected_pins(nl: &Netlist) -> ConnectedPins<'_> {
    #[cfg(test)]
    CONNECTED_PINS_BUILT.with(|c| c.set(c.get() + 1));
    let mut pins = ConnectedPins { insts: nl.insts.iter().map(|i| i.0.as_str()).collect(), at: Vec::new(), names: Vec::new() };
    for net in &nl.nets {
        for c in &net.pins {
            if let Conn::Inst(i, port) = c {
                pins.at.push((*i, port.as_str()));
                pins.names.push(format!("{}/{port}", nl.insts[*i].0));
            }
        }
    }
    pins
}

/// The instance pins on nets, in net order: `(instance, port)` and the pin's name.
struct ConnectedPins<'n> {
    insts: Vec<&'n str>,
    at: Vec<(usize, &'n str)>,
    names: Vec<String>,
}

impl ConnectedPins<'_> {
    /// `get_pins <pattern>` ([`vyges_loom::sdc::pins_matching`]): the pins' names, in net order.
    /// A hierarchical database names a leaf instance by its path with plain dividers (`u/ff`; a
    /// flat one escapes them, `u\/ff`), and the reference's hierarchical network walks
    /// `u/ff/D0` level by level to that instance's pin: a plain name the flat split finds
    /// nothing for is that pin when an instance with an unescaped divider has it.
    fn matching(&self, pattern: &str) -> Vec<String> {
        let flat: Vec<String> = vyges_loom::sdc::pins_matching(pattern, &self.insts, &self.at).into_iter().map(|j| self.names[j].clone()).collect();
        if !flat.is_empty() || is_pattern(pattern) || pattern.contains('\\') {
            return flat;
        }
        let hier = |k: usize| self.insts[k].contains('/') && !self.insts[k].contains('\\');
        (0..self.at.len()).filter(|&j| hier(self.at[j].0) && self.names[j] == pattern).map(|j| self.names[j].clone()).take(1).collect()
    }
}

/// The pins a `[get_pins …]` object names, as the netlist's pin names: each pattern found as the
/// reference's SDC network finds it ([`ConnectedPins::matching`]: `out[1]$_DFF_P_/CLK` is the
/// database's `out\[1\]$_DFF_P_/CLK`), in pattern order, each pin once. A pattern that matches
/// nothing names nothing (`get_pins` warns, STA-0363). Without the netlist the names are read as
/// written, a `*` / `?` pattern refused.
/// `get_ports <names>` as `-from` / `-to` objects: each port of the netlist a name (or glob)
/// matches, in port order; without the netlist the names as given (no pattern).
fn port_objects(what: &str, names: &[String], nl: Option<&Netlist>) -> Result<Vec<String>, String> {
    let Some(nl) = nl else {
        if let Some(p) = names.iter().find(|p| is_pattern(p)) {
            return Err(format!("{what} [get_ports {p}] without the netlist: not modelled"));
        }
        return Ok(names.to_vec());
    };
    let mut out: Vec<String> = Vec::new();
    for (port, _) in &nl.ports {
        if names.iter().any(|n| vyges_loom::sdc::object_matches(n, port)) && !out.contains(port) {
            out.push(port.clone());
        }
    }
    Ok(out)
}

fn pin_objects(what: &str, names: &[String], pins: Option<&ConnectedPins<'_>>) -> Result<Vec<String>, String> {
    let Some(pins) = pins else {
        if let Some(p) = names.iter().find(|p| is_pattern(p)) {
            return Err(format!("{what} [get_pins {p}] without the netlist: not modelled"));
        }
        return Ok(names.to_vec());
    };
    let mut out: Vec<String> = Vec::new();
    for n in names {
        for p in pins.matching(n) {
            if !out.contains(&p) {
                out.push(p);
            }
        }
    }
    Ok(out)
}

/// The false and multicycle paths and the group paths as ONE list, in the order their commands
/// made them: the reference numbers every exception as it is made, whatever its type
/// (`Sdc::recordException`), and that number is the exception's id here (its index in
/// [`crate::sdc::Sdc::path_delays`]). A false path of both checks is two entries here (one per
/// min/max) and one exception there: they stay together, at its place. Of one kind alone the
/// list is as read. Mixed, an exception with no creation number (left by `-reset_path`, which the
/// reference re-adds at the reset and may merge) is refused.
fn in_creation_order(falses: Vec<(Option<usize>, crate::sdc::PathDelay)>, groups: Vec<(Option<usize>, crate::sdc::PathDelay)>) -> Result<Vec<crate::sdc::PathDelay>, String> {
    if falses.is_empty() || groups.is_empty() {
        return Ok(falses.into_iter().chain(groups).map(|(_, p)| p).collect());
    }
    if falses.iter().chain(&groups).any(|(seq, _)| seq.is_none()) {
        return Err("group_path with an exception left by set_false_path / set_multicycle_path -reset_path: not modelled (the reference re-adds those at the reset, and may merge them)".into());
    }
    let mut all: Vec<(Option<usize>, crate::sdc::PathDelay)> = falses.into_iter().chain(groups).collect();
    // stable: the two entries of one false path keep their order
    all.sort_by_key(|(seq, _)| *seq);
    Ok(all.into_iter().map(|(_, p)| p).collect())
}

/// Every `set_false_path` (`FalsePath`) and `set_multicycle_path` (`MultiCyclePath`) as the
/// reference makes it, in file order: `-from` and `-to` on ports or pins (patterns matched against
/// the netlist, as `get_ports` / `get_pins` do) or on the one clock. A false path of `-setup` alone
/// is the max paths', `-hold` alone the min paths', else one for each; a multicycle path is one
/// exception of `-setup`, `-hold` or neither (`set_multicycle_path` in `Sdc.tcl`: `-end` unless
/// `-hold` alone or `-start`). Each `-through` is a point, in order ([`thru_point`]). The edge
/// forms (`-rise_from`, `-rise_through`, `-rise`, …), `-reset_path`, instances on `-from` / `-to`
/// and several clocks are refused. (The tests read it; the loader takes [`timing_exceptions_made`].)
#[cfg(test)]
fn timing_exceptions(es: &[vyges_loom::sdc::Exception], s: &vyges_loom::sdc::Sdc, nl: &Netlist) -> Result<Vec<crate::sdc::PathDelay>, String> {
    Ok(timing_exceptions_made(es, s, nl, &std::cell::OnceCell::new())?.into_iter().map(|(_, p)| p).collect())
}

/// Every false and multicycle path as `timing_exceptions` reads it, each with the creation number of the command that made it
/// (`vyges_loom::sdc::Exception::seq`).
fn timing_exceptions_made<'n>(es: &[vyges_loom::sdc::Exception], s: &vyges_loom::sdc::Sdc, nl: &'n Netlist, pins: &std::cell::OnceCell<ConnectedPins<'n>>) -> Result<Vec<(Option<usize>, crate::sdc::PathDelay)>, String> {
    use crate::liberty::{MAX, MIN};
    let mut out = Vec::new();
    for e in es {
        let multiplier = match e.kind {
            vyges_loom::sdc::ExcKind::FalsePath => None,
            vyges_loom::sdc::ExcKind::Multicycle(n) => Some(i32::try_from(n).map_err(|_| format!("set_multicycle_path {n}: out of range"))?),
        };
        let cmd = if multiplier.is_some() { "set_multicycle_path" } else { "set_false_path" };
        let allowed = |f: &str| matches!(f, "-setup" | "-hold") || (multiplier.is_some() && matches!(f, "-start" | "-end"));
        if let Some(f) = e.flags.iter().find(|f| !allowed(f)) {
            return Err(format!("{cmd} {f}: not modelled"));
        }
        if let Some((f, _)) = e.args.iter().find(|(f, _)| f != "-from" && f != "-to" && f != "-through") {
            return Err(format!("{cmd} {f}: not modelled"));
        }
        let thrus = e.args.iter().filter(|(f, _)| f == "-through").map(|(_, o)| thru_point(cmd, o, nl, pins.get_or_init(|| connected_pins(nl)))).collect::<Result<Vec<_>, _>>()?;
        let side = |flag: &str| -> Result<(Vec<String>, bool), String> {
            let (mut names, mut clock) = (Vec::new(), false);
            for o in e.args.iter().filter(|(f, _)| f == flag).flat_map(|(_, o)| object_items(o)) {
                match o.accessor.as_str() {
                    "get_ports" => {
                        for n in &o.names {
                            names.extend(nl.ports.iter().map(|(p, _)| p).filter(|p| vyges_loom::sdc::object_matches(n, p)).cloned());
                        }
                    }
                    "get_pins" => {
                        for n in &o.names {
                            names.extend(pins.get_or_init(|| connected_pins(nl)).matching(n));
                        }
                    }
                    "get_clocks" if s.clocks.len() == 1 && o.names.iter().all(|n| vyges_loom::sdc::object_matches(n, &s.clocks[0].name)) => clock = true,
                    other => return Err(format!("{cmd} {flag} [{other} {}]: not modelled (ports, pins or the one clock are)", o.names.join(" "))),
                }
            }
            names.dedup();
            Ok((names, clock))
        };
        let (from_pins, from_clock) = side("-from")?;
        let (to_pins, to_clock) = side("-to")?;
        // Warnings 471 / 473: a side given whose objects match nothing makes no exception at all
        // (read as no side, `-from [get_ports -quiet nope]` would cut every path)
        let given = |flag: &str| e.args.iter().any(|(f, _)| f == flag);
        if (given("-from") && from_pins.is_empty() && !from_clock) || (given("-to") && to_pins.is_empty() && !to_clock) {
            continue;
        }
        if !given("-from") && !given("-to") && thrus.is_empty() {
            return Err(format!("{cmd} with no -from / -through / -to: not modelled"));
        }
        let has = |f: &str| e.flags.iter().any(|x| x == f);
        if let Some(n) = multiplier {
            let (setup, hold) = (has("-setup"), has("-hold"));
            if has("-start") && has("-end") {
                return Err("set_multicycle_path: cannot use -start with -end (446)".into());
            }
            let use_end_clk = if has("-start") { false } else if has("-end") { true } else { !(hold && !setup) };
            out.push((e.seq, crate::sdc::PathDelay {
                from_pins,
                from_clock,
                to_pins,
                to_clock,
                min_max: if hold && !setup { MIN } else { MAX },
                ignore_clk_latency: false,
                break_path: false,
                delay: 0.0,
                false_path: false,
                multicycle: Some(crate::sdc::Multicycle { multiplier: n, use_end_clk, all: setup == hold }),
                thrus,
                group: None,
            }));
            continue;
        }
        let mms: &[usize] = match (has("-setup"), has("-hold")) {
            (true, false) => &[MAX],
            (false, true) => &[MIN],
            _ => &[MIN, MAX],
        };
        for &mm in mms {
            out.push((e.seq, crate::sdc::PathDelay {
                from_pins: from_pins.clone(),
                from_clock,
                to_pins: to_pins.clone(),
                to_clock,
                min_max: mm,
                ignore_clk_latency: false,
                break_path: false,
                delay: 0.0,
                false_path: true,
                multicycle: None,
                thrus: thrus.clone(),
                group: None,
            }));
        }
    }
    Ok(out)
}

/// Every `group_path -name` as the reference makes it (`Sdc::makeGroupPath`: one `GroupPath`, of
/// every min/max), in file order: `-from` / `-to` on ports, pins or the one clock — each object
/// list `[get_ports …]`, `[get_pins …]`, `[all_inputs …]` / `[all_outputs]` or a `[list …]` of
/// them, patterns matched against the netlist — and `-through` points as [`thru_point`] reads them. `-weight` and `-critical_range` are
/// read and ignored, as the reference ignores them. Refused: `-default` (its paths go to the path
/// delay group), the edge forms and `-rise` / `-fall`, two of one name (`addException` would merge
/// them), a side that matches nothing, and no point at all.
fn group_paths(xs: &[vyges_loom::sdc::ExceptionCmd], s: &vyges_loom::sdc::Sdc, nl: &Netlist) -> Result<Vec<crate::sdc::PathDelay>, String> {
    Ok(group_paths_made(xs, s, nl, &std::cell::OnceCell::new())?.into_iter().map(|(_, p)| p).collect())
}

/// [`group_paths`], each with the creation number of its command (`ExceptionCmd::seq`).
fn group_paths_made<'n>(xs: &[vyges_loom::sdc::ExceptionCmd], s: &vyges_loom::sdc::Sdc, nl: &'n Netlist, pins: &std::cell::OnceCell<ConnectedPins<'n>>) -> Result<Vec<(Option<usize>, crate::sdc::PathDelay)>, String> {
    use crate::liberty::MAX;
    let mut out: Vec<(Option<usize>, crate::sdc::PathDelay)> = Vec::new();
    for x in xs.iter().filter(|x| x.cmd == "group_path") {
        if x.default {
            return Err("group_path -default: not modelled".into());
        }
        let Some(name) = &x.name else { return Err("group_path without -name: not modelled".into()) };
        if let Some(f) = x.flags.first() {
            return Err(format!("group_path {f}: not modelled"));
        }
        if let Some((f, _)) = x.args.iter().find(|(f, _)| f != "-from" && f != "-to" && f != "-through") {
            return Err(format!("group_path {f}: not modelled"));
        }
        if out.iter().any(|(_, g)| g.group.as_deref() == Some(name.as_str())) {
            return Err(format!("group_path -name {name} twice: not modelled (the reference merges them)"));
        }
        let thrus = x.args.iter().filter(|(f, _)| f == "-through").map(|(_, o)| thru_point("group_path", o, nl, pins.get_or_init(|| connected_pins(nl)))).collect::<Result<Vec<_>, _>>()?;
        let side = |flag: &str| -> Result<(Vec<String>, bool), String> {
            let (mut names, mut clock) = (Vec::new(), false);
            for (_, o) in x.args.iter().filter(|(f, _)| f == flag) {
                for o in object_items(o) {
                    match o.accessor.as_str() {
                        "get_ports" => {
                            for n in &o.names {
                                names.extend(nl.ports.iter().map(|(p, _)| p).filter(|p| vyges_loom::sdc::object_matches(n, p)).cloned());
                            }
                        }
                        "get_pins" => {
                            for n in &o.names {
                                names.extend(pins.get_or_init(|| connected_pins(nl)).matching(n));
                            }
                        }
                        "all_inputs" | "all_outputs" => {
                            let sources: std::collections::HashSet<&str> = s.clocks.iter().flat_map(|c| c.sources.iter().map(String::as_str)).collect();
                            names.extend(port_collection(&o.accessor, &o.flags, &nl.ports, &sources).map_err(|f| format!("group_path {flag} [{} {f}]: not modelled", o.accessor))?);
                        }
                        "get_clocks" if s.clocks.len() == 1 && o.names.iter().all(|n| vyges_loom::sdc::object_matches(n, &s.clocks[0].name)) => clock = true,
                        other => return Err(format!("group_path {flag} [{other} {}]: not modelled (ports, pins or the one clock are)", o.names.join(" "))),
                    }
                }
            }
            names.dedup();
            let given = x.args.iter().any(|(f, _)| f == flag);
            if given && names.is_empty() && !clock {
                return Err(format!("group_path -name {name} {flag}: matches nothing: not modelled"));
            }
            Ok((names, clock))
        };
        let (from_pins, from_clock) = side("-from")?;
        let (to_pins, to_clock) = side("-to")?;
        if from_pins.is_empty() && !from_clock && to_pins.is_empty() && !to_clock && thrus.is_empty() {
            return Err(format!("group_path -name {name} with no -from / -through / -to: not modelled"));
        }
        out.push((x.seq, crate::sdc::PathDelay {
            from_pins,
            from_clock,
            to_pins,
            to_clock,
            min_max: MAX,
            ignore_clk_latency: false,
            break_path: false,
            delay: 0.0,
            false_path: false,
            multicycle: None,
            thrus,
            group: Some(name.clone()),
        }));
    }
    Ok(out)
}

/// One `-through` point (`ExceptionThru`): `get_pins` and `get_ports` are its pins, `get_nets` its
/// nets, `get_cells` its instances, patterns matched against the netlist. Bare names (no finder),
/// and a point that matches nothing, are refused.
fn thru_point(cmd: &str, o: &vyges_loom::sdc::Objects, nl: &Netlist, pins: &ConnectedPins<'_>) -> Result<crate::sdc::Thru, String> {
    let mut t = crate::sdc::Thru::default();
    let hit = |n: &str, x: &str| vyges_loom::sdc::object_matches(n, x);
    for (o, n) in object_items(o).into_iter().flat_map(|o| o.names.iter().map(move |n| (o, n))) {
        match o.accessor.as_str() {
            "get_pins" => t.pins.extend(pins.matching(n)),
            "get_ports" => t.pins.extend(nl.ports.iter().map(|(p, _)| p).filter(|p| hit(n, p)).cloned()),
            "get_nets" => t.nets.extend(nl.nets.iter().map(|x| &x.name).filter(|x| hit(n, x)).cloned()),
            // `SdcNetwork::findInstancesMatching` ([`vyges_loom::sdc::insts_matching`])
            "get_cells" => t.insts.extend(vyges_loom::sdc::insts_matching(n, &pins.insts).into_iter().map(|k| nl.insts[k].0.clone())),
            other => return Err(format!("{cmd} -through [{other} {}]: not modelled (pins, ports, nets or cells are)", o.names.join(" "))),
        }
    }
    if t.pins.is_empty() && t.nets.is_empty() && t.insts.is_empty() {
        return Err(format!("{cmd} -through [{} {}]: matches nothing: not modelled", o.accessor, o.names.join(" ")));
    }
    Ok(t)
}

/// The queries of one `-from` / `-to` / `-through` argument as the reference's `get_object_args`
/// walks them: an element of a `[list …]` / `[concat …]` that is itself a list is walked in turn,
/// in order, however deep; any other element is one query (`write_sdc` writes a merged exception's
/// side as `[list [get_ports {a}] [get_ports {b}] …]`).
fn object_items(o: &vyges_loom::sdc::Objects) -> Vec<&vyges_loom::sdc::Objects> {
    if matches!(o.accessor.as_str(), "list" | "concat") {
        o.items.iter().flat_map(object_items).collect()
    } else {
        vec![o]
    }
}

/// A `-from` / `-to` side as `get_clocks_warn` reads it: names are clocks.
fn clock_side(o: &vyges_loom::sdc::Objects) -> vyges_loom::sdc::Objects {
    let mut o = o.clone();
    if o.accessor.is_empty() {
        o.accessor = "get_clocks".into();
    }
    o
}

/// One design timed for setup: the worst and total negative slack over the endpoints and every
/// pin's slack (`Sta::pinSlack(pin, max)`), seconds.
#[derive(Debug, Clone)]
pub struct Timing {
    pub wns: f32,
    pub tns: f32,
    /// `(pin, slack)` in vertex order; a pin no constrained path reaches has none
    pub pin_slacks: Vec<(String, f32)>,
    /// Per `group_path -name`, in id order: the group's path ends, worst first, as `(pin, slack)`
    /// ([`crate::search::Search::group_path_ends`], every end, no slack limit).
    pub group_ends: Vec<(String, Vec<(String, f32)>)>,
}

impl Timing {
    /// The report as the reference prints it, one line each: `worst <s>`, `tns <s>` and
    /// `slack <pin> <s>` per pin, in the library's time unit to six digits — `Unit::asString`,
    /// the value divided by the unit's scale in FLOAT, under 1e-6 printed as 0.
    pub fn report_lines(&self, time_scale: f32) -> Vec<String> {
        let user = |x: f32| {
            let u = x / time_scale;
            if u.abs() < 1e-6 {
                0.0
            } else {
                u
            }
        };
        // The worst slack with no constrained path is the reference's `INF` (`INF` = 1e30:
        // `report_worst_slack` prints that delay by name), not the scaled value.
        let worst = if self.wns >= crate::search::INF_SLACK { "INF".to_string() } else if self.wns <= -crate::search::INF_SLACK { "-INF".to_string() } else { format!("{:.6}", user(self.wns)) };
        let mut out = vec![format!("worst {worst}"), format!("tns {:.6}", user(self.tns))];
        out.extend(self.pin_slacks.iter().map(|(pin, slack)| format!("slack {pin} {:.6}", user(*slack))));
        // `find_timing_paths -path_group g -sort_by_slack`: `group <g> <k> <endpoint> <slack>`
        for (g, ends) in &self.group_ends {
            out.extend(ends.iter().enumerate().map(|(k, (pin, slack))| format!("group {g} {k:06} {pin} {:.6}", user(*slack))));
        }
        out
    }
}

/// The design timed as the reference times it with no parasitics read: the graph built from
/// [`netlist`], delays with every net's wire ideal (pin capacitance only), the ideal clocks' network
/// at the ideal slew, arrivals and requireds from [`constraints`]. `wns` / `tns` are over the
/// endpoints' setup slacks (`Search::wnsSlacks`; `tns` the sum of the negative ones).
pub fn time_design(libs: &[Library], nl: &Netlist, sdc: &crate::sdc::Sdc, env: crate::graph::SdcEnv) -> Result<Timing, String> {
    time_design_for(libs, nl, sdc, env, crate::liberty::MAX)
}

/// [`time_design`] for min (`MIN`: hold, `report_worst_slack -min`, `report_tns -min`,
/// `slack_min`) or max (`MAX`).
pub fn time_design_for(libs: &[Library], nl: &Netlist, sdc: &crate::sdc::Sdc, env: crate::graph::SdcEnv, mm: usize) -> Result<Timing, String> {
    time_design_with(libs, nl, sdc, env, mm, &HashMap::new())
}

/// [`time_design_for`] with the nets' RC networks as `read_spef` reads them ([`crate::spef::read`]),
/// keyed by net name; a net with none keeps its wire ideal.
pub fn time_design_with(libs: &[Library], nl: &Netlist, sdc: &crate::sdc::Sdc, env: crate::graph::SdcEnv, mm: usize, parasitics: &HashMap<String, crate::graph::NetParasitics>) -> Result<Timing, String> {
    use crate::search::Search;
    let mut g = crate::graph::Graph::build(libs, nl)?;
    g.sdc = env;
    g.ideal_clock = crate::search::ideal_clock_pins(&g, sdc);
    g.ideal_clock_slew = crate::search::ideal_clock_slews(&g, sdc);
    g.find_delays(parasitics, None)?;
    let mut s = Search::in_graph_order(&g, sdc);
    s.constraints_modelled()?;
    s.find_arrivals()?;
    s.find_requireds()?;
    // `Search::findTotalNegativeSlacks`: over the endpoints in vertex order, each slack fuzzily
    // under 0 added in DOUBLE (`DelayDbl`), narrowed to float once (`delayDblAsDelay`)
    let (mut wns, mut tns) = (crate::search::INF, 0.0f64);
    for v in (0..g.vertices.len()).filter(|&v| s.is_endpoint(v)) {
        let slack = s.wns_slack(v, mm == crate::liberty::MAX);
        if crate::fuzzy::less(slack, wns) {
            wns = slack;
        }
        if crate::fuzzy::less(slack, 0.0) {
            tns += f64::from(slack);
        }
    }
    let tns = tns as f32;
    let pin_slacks = (0..g.vertices.len())
        .filter_map(|v| {
            let slack = s.slack_of(v, mm, None);
            (slack < crate::search::INF).then(|| (g.vname(v), slack))
        })
        .collect();
    let group_ends = sdc
        .path_delays
        .iter()
        .filter_map(|pd| pd.group.clone())
        .map(|name| {
            let ends = s.group_path_ends(&name, mm, usize::MAX, -crate::search::INF, crate::search::INF);
            let ends = ends.into_iter().map(|e| (g.vname(e.vertex), e.slack)).collect();
            (name, ends)
        })
        .collect();
    Ok(Timing { wns, tns, pin_slacks, group_ends })
}

/// `network_->findLibertyCell(name)`: the first library that has the name.
fn link_cell<'l>(libs: &'l [Library], name: &str) -> Option<&'l crate::liberty::Cell> {
    libs.iter().find_map(|l| l.cells.get(name))
}

/// `parse_min_max_all_flags`: `-min` alone is min, `-max` alone max, neither or both all — as
/// `[min, max]` membership.
pub fn min_max_all(flags: &[String]) -> [bool; 2] {
    match (flags.iter().any(|f| f == "-min"), flags.iter().any(|f| f == "-max")) {
        (true, false) => [true, false],
        (false, true) => [false, true],
        _ => [true, true],
    }
}

/// `parse_rise_fall_flags`: `-rise` alone rise, `-fall` alone fall, neither or both both.
pub fn rise_fall(flags: &[String]) -> [bool; 2] {
    match (flags.iter().any(|f| f == "-rise"), flags.iter().any(|f| f == "-fall")) {
        (true, false) => [true, false],
        (false, true) => [false, true],
        _ => [true, true],
    }
}

/// The ports `[all_outputs]` / `[all_inputs …]` name. The reference's `allOutputs` keeps every
/// top-level port whose direction is any output (output, bidirect, tristate); `allInputs(no_clks)`
/// every any-input port (input, bidirect), less the clock-source pins under `-no_clocks`. Bus
/// members are already single ports here; netlist order is kept. Each port then takes the setting
/// exactly as `[get_ports …]` would. Err names an accessor flag not modelled.
pub fn port_collection(accessor: &str, flags: &[String], ports: &[(String, crate::netlist::PortDir)], clock_sources: &std::collections::HashSet<&str>) -> Result<Vec<String>, String> {
    use crate::netlist::PortDir;
    let outputs = accessor == "all_outputs";
    if let Some(f) = flags.iter().find(|f| f.as_str() != "-no_clocks" || outputs) {
        return Err(f.clone());
    }
    let no_clocks = flags.iter().any(|f| f == "-no_clocks");
    Ok(ports
        .iter()
        .filter(|(name, dir)| {
            let any = if outputs { matches!(dir, PortDir::Output | PortDir::Inout) } else { matches!(dir, PortDir::Input | PortDir::Inout) };
            any && !(no_clocks && clock_sources.contains(name.as_str()))
        })
        .map(|(name, _)| name.clone())
        .collect())
}


/// The SDC's `set_load` and `set_input_transition`, as the timer keeps them: values through the
/// user unit (`capacitance_ui_sta` / `time_ui_sta`: the value times the default library's FLOAT
/// unit scale, in double, narrowed to the float setter), applied in file order (a later command
/// overwrites); a net's load keyed by the net's DRIVER pins when it is set (`setNetWireCap`); a
/// port's load is its pin load (the default). Refused: `-wire_load`, objects named by anything
pub fn sdc_env(s: &vyges_loom::sdc::Sdc, libs: &[Library], nl: &crate::netlist::Netlist) -> Result<crate::graph::SdcEnv, String> {
    let mut env = crate::graph::SdcEnv::default();
    // `set_driving_cell -lib_cell C -pin P [-from_pin F] [-input_transition_rise/-fall S]`: the
    // port is driven through C's arcs into P, from F (else the default from-port), at slews S
    // (user time unit; 0 when absent).
    for d in &s.driving_cells {
        if let Some(f) = d.flags.first() {
            return Err(format!("set_driving_cell {f}: not modelled"));
        }
        if d.library.is_some() {
            return Err("set_driving_cell -library: not modelled".into());
        }
        if d.multiply_by.is_some() {
            return Err("set_driving_cell -multiply_by: not modelled".into());
        }
        let Some(cell) = &d.lib_cell else {
            return Err("set_driving_cell without -lib_cell: not modelled".into());
        };
        // Without `-pin` the reference takes the cell's ONE output port (output, tristate or
        // bidirect); a cell with several is its error 456, "-pin argument required".
        let inferred;
        let pin = match &d.pin {
            Some(p) => p,
            None => {
                use crate::liberty::Direction;
                let outs: Vec<&str> = link_cell(libs, cell)
                    .map(|c| c.ports.iter().filter(|p| matches!(p.direction, Direction::Output | Direction::Tristate | Direction::Bidirect)).map(|p| p.name.as_str()).collect())
                    .unwrap_or_default();
                match outs.as_slice() {
                    [one] => {
                        inferred = one.to_string();
                        &inferred
                    }
                    [] => return Err(format!("set_driving_cell -lib_cell {cell}: no output port (not modelled)")),
                    _ => return Err(format!("set_driving_cell -lib_cell {cell}: -pin argument required for cells with multiple outputs")),
                }
            }
        };
        let lib0 = libs.first().ok_or("set_driving_cell before any liberty library")?;
        if link_cell(libs, cell).and_then(|c| c.port(pin)).is_none() {
            return Err(format!("set_driving_cell -lib_cell {cell} -pin {pin}: no such cell port (not modelled)"));
        }
        let slews = [crate::sdc::user_to_sta(d.input_transition[0], lib0.time_scale), crate::sdc::user_to_sta(d.input_transition[1], lib0.time_scale)];
        // ⛔ `[all_inputs]` arrives as the collection `*INPUTS*`, not a port: inserted as a name
        // it drove nothing. It is every input and bidirect port — the clocks included, as the
        // reference applies it.
        use crate::netlist::PortDir;
        let ports: Vec<String> = d
            .objects
            .iter()
            .flat_map(|o| -> Vec<String> {
                if o == "*INPUTS*" {
                    nl.ports.iter().filter(|(_, dir)| matches!(dir, PortDir::Input | PortDir::Inout)).map(|(n, _)| n.clone()).collect()
                } else {
                    vec![o.clone()]
                }
            })
            .collect();
        for port in ports {
            env.input_drive.insert(port, crate::graph::InputDrive { cell: cell.clone(), from_port: d.from_pin.clone(), to_port: pin.clone(), from_slews: slews });
        }
    }
    env.clock_slews = clock_slews(s, libs)?;
    if s.env.is_empty() {
        return Ok(env);
    }
    let lib0 = libs.first().ok_or("set_load / set_input_transition before any liberty library")?;
    // the graph only for a net `set_load` (its drivers), built when one asks
    let mut graph = None;
    for e in &s.env {
        let known = ["-min", "-max", "-rise", "-fall", "-pin_load", "-subtract_pin_load"];
        if let Some(f) = e.flags.iter().find(|f| !known.contains(&f.as_str())) {
            return Err(format!("{} {f}: not modelled", e.cmd));
        }
        let mm = min_max_all(&e.flags);
        let rf = rise_fall(&e.flags);
        let expanded;
        let (accessor, objects) = match e.accessor.as_str() {
            "all_outputs" | "all_inputs" => {
                let clock_sources: std::collections::HashSet<&str> = s.clocks.iter().flat_map(|c| c.sources.iter().map(String::as_str)).collect();
                expanded = port_collection(&e.accessor, &e.accessor_flags, &nl.ports, &clock_sources).map_err(|f| format!("{} [{} {f}]: not modelled", e.cmd, e.accessor))?;
                ("get_ports", &expanded)
            }
            other => (other, &e.objects),
        };
        match (e.cmd.as_str(), accessor) {
            ("set_load", "get_nets") => {
                let cap = (e.value * f64::from(lib0.cap_scale)) as f32;
                let subtract = e.flags.iter().any(|f| f == "-subtract_pin_load");
                for net in objects {
                    let n = nl.nets.iter().position(|x| &x.name == net).ok_or_else(|| format!("set_load: net {net} not found (not modelled)"))?;
                    let graph = match &mut graph {
                        Some(g) => g,
                        none => none.insert(crate::graph::Graph::build(libs, nl).map_err(|e| format!("{e} (not modelled)"))?),
                    };
                    for d in (0..graph.vertices.len()).filter(|&i| graph.vertices[i].is_driver && graph.vertex_net[i] == Some(n)) {
                        let slot = env.net_wire_cap.entry(graph.vname(d)).or_insert([None; 2]);
                        for k in 0..2 {
                            if mm[k] {
                                slot[k] = Some((cap, subtract));
                            }
                        }
                    }
                }
            }
            ("set_load", "get_ports") => {
                let cap = (e.value * f64::from(lib0.cap_scale)) as f32;
                for port in objects {
                    let slot = env.port_pin_cap.entry(port.clone()).or_insert([[None; 2]; 2]);
                    for r in 0..2 {
                        for k in 0..2 {
                            if rf[r] && mm[k] {
                                slot[r][k] = Some(cap);
                            }
                        }
                    }
                }
            }
            ("set_input_transition", "get_ports") if e.clock.is_none() => {
                let slew = crate::sdc::user_to_sta(e.value, lib0.time_scale);
                for port in objects {
                    let slot = env.input_slew.entry(port.clone()).or_insert([[None; 2]; 2]);
                    for r in 0..2 {
                        for k in 0..2 {
                            if rf[r] && mm[k] {
                                slot[r][k] = Some(slew);
                            }
                        }
                    }
                }
            }
            (cmd, acc) => return Err(format!("{cmd} on [{acc} …]{}: not modelled", if e.clock.is_some() { " -clock" } else { "" })),
        }
    }
    Ok(env)
}

/// Each clock's `set_clock_transition` values as [`clock_transitions`] sets them on the clock
/// (`set_clock_slew_cmd` → `Clock::setSlew`, in file order), for the clocks that took any. With no
/// such command: none, and no library is asked for.
fn clock_slews(s: &vyges_loom::sdc::Sdc, libs: &[Library]) -> Result<Vec<crate::graph::ClockSlew>, String> {
    if s.clock_transitions.is_empty() {
        return Ok(Vec::new());
    }
    let lib0 = libs.first().ok_or("set_clock_transition before any liberty library")?;
    let mut clocks: Vec<crate::sdc::Clock> = s.clocks.iter().map(|c| crate::sdc::Clock::new(&c.name, c.period as f32, &c.source, false)).collect();
    let mut notes = Vec::new();
    clock_transitions(&s.clock_transitions, &mut clocks, lib0.time_scale, &mut notes)?;
    Ok(s.clocks
        .iter()
        .zip(&clocks)
        .filter(|(_, c)| c.slew.iter().flatten().any(Option::is_some))
        .map(|(lc, c)| crate::graph::ClockSlew { name: lc.name.clone(), sources: lc.sources.clone(), slew: c.slew })
        .collect())
}

/// The input and output delays with `[all_inputs]` / `[all_outputs]` expanded, as
/// [`expand_io_delay_ports`] leaves them, the constraints themselves untouched.
pub fn expanded_io_delays(s: &vyges_loom::sdc::Sdc, nl: &crate::netlist::Netlist) -> [Vec<vyges_loom::sdc::IoDelay>; 2] {
    use crate::netlist::PortDir;
    // the source ports of each clock, by name
    let sources: std::collections::HashMap<String, Vec<String>> = s.clocks.iter().map(|c| (c.name.clone(), c.sources.clone())).collect();
    let mut out = [s.input_delays.clone(), s.output_delays.clone()];
    let [ins, outs] = &mut out;
    for (list, want) in [(ins, PortDir::Input), (outs, PortDir::Output)] {
        let accessor = if want == PortDir::Input { "all_inputs" } else { "all_outputs" };
        let except = format!("{accessor}_except");
        for d in list.iter_mut().filter(|d| d.accessor == accessor || d.accessor == except) {
            // ⛔ A delay relative to a clock is not applied to that clock's own source port — the
            // reference skips it (STA-0441, "set_input_delay relative to a clock defined on the
            // same port/pin not allowed"); expanded with it, the clock port got a data arrival.
            let own: &[String] = d.clock.as_ref().and_then(|c| sources.get(c)).map(Vec::as_slice).unwrap_or(&[]);
            // `[lsearch -not -exact [all_inputs] P]` (`all_inputs_except`): every input but P.
            let excluded: Vec<String> = if d.accessor == except { d.ports.clone() } else { Vec::new() };
            d.ports = nl
                .ports
                .iter()
                .filter(|(n, dir)| (*dir == want || *dir == PortDir::Inout) && !own.contains(n) && !excluded.contains(n))
                .map(|(n, _)| n.clone())
                .collect();
            d.accessor = "get_ports".into();
            d.default = false;
        }
    }
    out
}

/// [`search_sdc`] on the design's ports: `[all_inputs]` / `[all_outputs]` in an I/O delay first
/// expanded to the ports they name ([`expand_io_delay_ports`]), as every caller with a netlist
/// must — read unexpanded, a flow's own `set_input_delay … [all_inputs]` stopped repair_timing.
pub fn search_sdc_on(
    s: &vyges_loom::sdc::Sdc,
    nl: &crate::netlist::Netlist,
    time_scale: f32,
    propagated: bool,
    hold_repair: bool,
) -> Result<crate::sdc::Sdc, String> {
    let [i, o] = expanded_io_delays(s, nl);
    search_sdc_with(s, Some(nl), [&i, &o], time_scale, propagated, hold_repair)
}

/// `create_generated_clock` (`Sta::makeGeneratedClock`, then `Clock::generate` from its master,
/// [`crate::sdc::generate`]): the master is `-master_clock`, else the clock defined on the
/// `-source` pin — among the clocks made before it. With an IDEAL master its source latency is 0
/// (`Search::clockInsertion`: `isGeneratedWithPropagatedMaster` false), so it is a clock at its
/// pins like any other, with the derived waveform. Refused: a master found only by searching up
/// from `-source` (`Genclks::ensureMaster`), a propagated master or generated clock (the
/// generated-clock insertion search and its CRPR), edges outside one period.
fn generated_clock(clock: &vyges_loom::sdc::SdcClock, g: &vyges_loom::sdc::GeneratedClock, source: &str, prop: bool, made: &[crate::sdc::Clock], time_scale: f32) -> Result<crate::sdc::Clock, String> {
    let cmd = format!("create_generated_clock {}", clock.name);
    let master = match &g.master_clock {
        Some(m) => made.iter().find(|c| &c.name == m),
        None => g.source.names.first().and_then(|src| made.iter().find(|c| !c.source.is_empty() && &c.source == src)),
    };
    let Some(master) = master else {
        return Err(format!("{cmd}: no clock defined on the -source pin before it (the master found by searching up from -source is not modelled)"));
    };
    if prop || master.propagated {
        return Err(format!("{cmd}: a propagated generated clock or master (the generated-clock insertion search) is not modelled"));
    }
    if g.edges.iter().any(|&e| e < 1) {
        return Err(format!("{cmd} -edges: an edge below 1 is not modelled"));
    }
    let int = |v: Option<i64>, f: &str| -> Result<i32, String> { v.map_or(Ok(0), |v| i32::try_from(v).map_err(|_| format!("{cmd} {f} {v}: out of range"))) };
    let spec = crate::sdc::Generated {
        // `-combinational` alone is a divide by 1
        divide_by: if g.divide_by.is_none() && g.multiply_by.is_none() && g.edges.is_empty() && g.combinational { 1 } else { int(g.divide_by, "-divide_by")? },
        multiply_by: int(g.multiply_by, "-multiply_by")?,
        duty_cycle: if g.multiply_by.is_some() { g.duty_cycle.unwrap_or(0.0) as f32 } else { 0.0 },
        edges: g.edges.iter().map(|&e| e as i32).collect(),
        edge_shifts: g.edge_shift.iter().map(|&x| crate::sdc::user_to_sta(x, time_scale)).collect(),
        invert: g.invert,
    };
    let Some((period, waveform)) = crate::sdc::generate(master, &spec) else {
        return Err(format!("{cmd}: none of -divide_by, -multiply_by, -edges or -combinational"));
    };
    if !(waveform[0] >= 0.0 && waveform[0] < period && waveform[1] > waveform[0] && waveform[1] - waveform[0] < period) {
        return Err(format!("{cmd}: edges {waveform:?} on period {period}: not modelled (a rise then a fall within one period is)"));
    }
    let mut c = crate::sdc::Clock::new(&clock.name, period, source, false);
    c.waveform = waveform;
    Ok(c)
}

/// The constraints the setup search reads (one clock and its port delays), from the SDC as the
/// reference wrote it. Everything else that moves a setup slack is refused here, never dropped.
///
/// An I/O delay's flags place its value: `-max` / `-rise` / `-fall`; a `-min`-only delay bounds
/// hold paths and is not a setup input; `-add_delay` is read; any other flag is refused.
/// `[all_inputs]` / `[all_outputs]` in `set_input_delay` / `set_output_delay` as the ports they
/// name (`Sdc::allInputs`: every input or bidirect port; `allOutputs`: every output or bidirect —
/// the clock ports included, as without `-no_clocks` — less the delay's own clock's source ports,
/// which the reference skips), in the netlist's port order. Other delays
/// are kept as written. [`search_sdc`] reads only named ports; a caller with the netlist expands
/// first.
pub fn search_sdc(s: &vyges_loom::sdc::Sdc, time_scale: f32, propagated: bool, hold_repair: bool) -> Result<crate::sdc::Sdc, String> {
    search_sdc_with(s, None, [&s.input_delays, &s.output_delays], time_scale, propagated, hold_repair)
}

/// [`search_sdc`] with the input and output delays given (`io`: inputs, outputs).
fn search_sdc_with(
    s: &vyges_loom::sdc::Sdc,
    nl: Option<&Netlist>,
    io: [&[vyges_loom::sdc::IoDelay]; 2],
    time_scale: f32,
    propagated: bool,
    hold_repair: bool,
) -> Result<crate::sdc::Sdc, String> {
    use crate::sdc::{Clock, PortDelay};
    // The clocks in the order they were made (`Clock::index`): each on one source port, or virtual
    // (no source — its edges launch input delays and close output delays). None: every path
    // unclocked. A clock is propagated when `set_propagated_clock` names it (the reference writes it
    // per clock; a virtual clock never is), or — named by none — when the run's command set it.
    let mut named_propagated: Vec<String> = Vec::new();
    for o in &s.propagated {
        if o.accessor != "get_clocks" {
            return Err(format!("set_propagated_clock on [{} {}]: not modelled (clocks are)", o.accessor, o.names.join(" ")));
        }
        named_propagated.extend(o.names.iter().cloned());
    }
    let mut clocks = Vec::new();
    for clock in &s.clocks {
        let source: &str = if clock.is_virtual() {
            ""
        } else {
            let [source] = clock.sources.as_slice() else {
                return Err(format!("clock {} on {} sources: not modelled (one is)", clock.name, clock.sources.len()));
            };
            source
        };
        let prop = !clock.is_virtual() && if named_propagated.is_empty() { propagated } else { named_propagated.contains(&clock.name) };
        if let Some(g) = &clock.generated {
            clocks.push(generated_clock(clock, g, source, prop, &clocks, time_scale)?);
            continue;
        }
        let mut c = Clock::new(&clock.name, crate::sdc::user_to_sta(clock.period, time_scale), source, prop);
        // `-waveform {rise fall}`: each edge `time_ui_sta`, like the period. Two edges, the rise
        // first and within a period of the start, the fall after it and less than a period later.
        if let Some(w) = &clock.waveform {
            match w.as_slice() {
                &[r, f] if r >= 0.0 && r < clock.period && f > r && f - r < clock.period => {
                    c.waveform = [crate::sdc::user_to_sta(r, time_scale), crate::sdc::user_to_sta(f, time_scale)];
                }
                _ => return Err(format!("create_clock -waveform {{{}}} on period {}: not modelled (a rise then a fall within one period is)", w.iter().map(f64::to_string).collect::<Vec<_>>().join(" "), clock.period)),
            }
        }
        clocks.push(c);
    }
    let clock_index = |name: &str| s.clocks.iter().position(|c| c.name == name);
    // `hold_repair` (rsz: a hold-only repair_timing) applies the per-clock uncertainties: the
    // search reads them into its hold checks and the setup checks the hold repair guards
    // (`PathEnd::checkClkUncertainty`). Witness: repair_hold14 call 2 (0.7 on clk).
    // A setup repair with setup uncertainty is unwitnessed: refused. A hold uncertainty moves
    // only hold checks, which a setup repair does not read: left out, as before.
    if hold_repair {
        clock_uncertainties(&s.uncertainties, &mut clocks, time_scale)?;
    } else if s.setup_uncertainty != 0.0 {
        return Err("set_clock_uncertainty -setup on a setup repair: not modelled".into());
    }
    if s.late_derate.is_some() || s.early_derate.is_some() || !s.exceptions.is_empty() || !s.async_groups.is_empty() {
        return Err("derates, timing exceptions or clock groups: not modelled".into());
    }
    // `set_clock_latency` on pins (`Sdc::setClockLatency(clk | null, pin)`): an ideal clock's network
    // latency from that pin on. On clocks, `-source`, `-early` / `-late`, or on a propagated clock
    // (where the pin would turn it ideal) — refused.
    let connected = nl.map(connected_pins);
    for l in &s.clock_latencies {
        let on_clocks = matches!(l.accessor.as_str(), "get_clocks" | "all_clocks");
        if l.accessor != "get_pins" && !on_clocks {
            return Err(format!("set_clock_latency on [{} …]: not modelled (pins and clocks are)", l.accessor));
        }
        let source = l.flags.iter().any(|f| f == "-source");
        let allowed = |f: &str| matches!(f, "-rise" | "-fall" | "-min" | "-max") || (source && on_clocks && matches!(f, "-source" | "-early" | "-late"));
        if let Some(f) = l.flags.iter().find(|f| !allowed(f)) {
            return Err(format!("set_clock_latency {f}: not modelled{}", if f == "-source" { " (on clocks it is)" } else { "" }));
        }
        let rfs: Vec<usize> = match (l.flags.iter().any(|f| f == "-rise"), l.flags.iter().any(|f| f == "-fall")) {
            (true, false) => vec![0],
            (false, true) => vec![1],
            _ => vec![0, 1],
        };
        let mms: Vec<usize> = match (l.flags.iter().any(|f| f == "-min"), l.flags.iter().any(|f| f == "-max")) {
            (true, false) => vec![0],
            (false, true) => vec![1],
            _ => vec![0, 1],
        };
        let targets: Vec<usize> = match &l.clock {
            Some(name) => vec![s.clocks.iter().position(|c| &c.name == name).ok_or_else(|| format!("set_clock_latency -clock {name}: no such clock"))?],
            None => (0..clocks.len()).collect(),
        };
        let v = crate::sdc::user_to_sta(l.value, time_scale);
        if on_clocks {
            // `Sdc::setClockLatency(clk, nullptr, …)`: on each clock named
            // `-source`: `ClockInsertion::setDelay`, `-early` / `-late` (neither: both)
            let els: Vec<usize> = match (l.flags.iter().any(|f| f == "-early"), l.flags.iter().any(|f| f == "-late")) {
                (true, false) => vec![0],
                (false, true) => vec![1],
                _ => vec![0, 1],
            };
            for c in clocks.iter_mut().filter(|c| l.objects.iter().any(|n| vyges_loom::sdc::object_matches(n, &c.name))) {
                // `Sdc::setPropagatedClock(clk)` REMOVES the clock's network latency and
                // `Sdc::setClockLatency(clk)` removes its propagation: the later command wins.
                // The run's command (`set_propagated_clock` after the file, CTS's
                // `setAllClocksPropagated`; virtual clocks are skipped, Warning 450) comes
                // later, so the latency is gone. Both in the file: loom keeps the later one, so
                // a network latency left on a clock the file propagates is refused. A source
                // latency (`ClockInsertion`) is not removed; on a propagated clock it is not
                // modelled.
                if c.propagated {
                    if !source && named_propagated.is_empty() {
                        continue;
                    }
                    return Err(format!(
                        "set_clock_latency{} on a propagated clock: not modelled{}",
                        if source { " -source" } else { "" },
                        if source { "" } else { " (a network latency left on a clock the file propagates)" }
                    ));
                }
                if source {
                    for &rf in &rfs {
                        for &mm in &mms {
                            for &el in &els {
                                c.insertion[rf][mm][el] = Some(v);
                            }
                        }
                    }
                    continue;
                }
                for &rf in &rfs {
                    for &mm in &mms {
                        c.latency[rf][mm] = Some(v);
                    }
                }
            }
            continue;
        }
        let latency_pins = pin_objects("set_clock_latency", &l.objects, connected.as_ref())?;
        for k in targets {
            let c: &mut Clock = &mut clocks[k];
            if c.propagated {
                return Err("set_clock_latency on a pin of a propagated clock: not modelled".into());
            }
            for pin in &latency_pins {
                let specific = l.clock.is_some();
                let i = match c.pin_latencies.iter().position(|x| &x.pin == pin && x.specific == specific) {
                    Some(i) => i,
                    None => {
                        c.pin_latencies.push(crate::sdc::PinLatency { pin: pin.clone(), specific, delay: [[None; 2]; 2] });
                        c.pin_latencies.len() - 1
                    }
                };
                for &rf in &rfs {
                    for &mm in &mms {
                        c.pin_latencies[i].delay[rf][mm] = Some(v);
                    }
                }
            }
        }
    }
    // Per side (input, output): each delay by `[rf][min/max]` as set so far, keyed by port and
    // clock (`Sdc::findInputDelay` / `findOutputDelay`), in the order made. Without `-add_delay`,
    // `setInputDelay` deletes the port's delays on other clocks and overwrites the values it
    // names; with it, merges them — a max kept if larger, a min if smaller (`mergeValue`).
    type Delays = Vec<(String, usize, [[Option<f32>; 2]; 2])>;
    let mut delays: [Delays; 2] = [Vec::new(), Vec::new()];
    for (side, list) in [(0, io[0]), (1, io[1])] {
        let cmd = ["set_input_delay", "set_output_delay"][side];
        for d in list {
            if !d.value_read {
                return Err(format!("{cmd} on {}: the delay value is not modelled", d.ports.join(" ")));
            }
            if let Some(f) = d.flags.iter().find(|f| !matches!(f.as_str(), "-max" | "-min" | "-rise" | "-fall" | "-add_delay")) {
                return Err(format!("{cmd} {f}: not modelled"));
            }
            if d.reference_pin.is_some() {
                return Err(format!("{cmd} -reference_pin: not modelled"));
            }
            let flag = |f: &str| d.flags.iter().any(|x| x == f);
            let Some(clock_name) = d.clock.as_deref() else {
                return Err(format!("{cmd} on {}: a delay without -clock is not modelled", d.ports.join(" ")));
            };
            let Some(ci) = clock_index(clock_name) else {
                return Err(format!("{cmd} -clock {clock_name}: a delay on an unknown clock is not modelled"));
            };
            if d.default || d.accessor != "get_ports" {
                return Err(format!("{cmd} -clock {clock_name} on [{} …]: ports not read (get_ports are)", d.accessor));
            }
            let mms: Vec<usize> = match (flag("-min"), flag("-max")) {
                (true, false) => vec![0],
                (false, true) => vec![1],
                _ => vec![0, 1],
            };
            let rfs: Vec<usize> = match (flag("-rise"), flag("-fall")) {
                (true, false) => vec![0],
                (false, true) => vec![1],
                _ => vec![0, 1],
            };
            let add = flag("-add_delay");
            let v = crate::sdc::user_to_sta(d.value, time_scale);
            for port in &d.ports {
                let list = &mut delays[side];
                if !add {
                    list.retain(|(p, c, _)| p != port || *c == ci);
                }
                let k = match list.iter().position(|(p, c, _)| p == port && *c == ci) {
                    Some(k) => k,
                    None => {
                        list.push((port.clone(), ci, [[None; 2]; 2]));
                        list.len() - 1
                    }
                };
                for &rf in &rfs {
                    for &mm in &mms {
                        let slot = &mut list[k].2[rf][mm];
                        // `MinMax::compare`: max keeps the larger, min the smaller.
                        if !add || slot.is_none_or(|old| if mm == 1 { v > old } else { v < old }) {
                            *slot = Some(v);
                        }
                    }
                }
            }
        }
    }
    // An input delay: both maxima set (a min value missing takes the max's), every value present.
    // ⚠️ One set for min only is left out, as before hold was modelled — it would move only min
    // arrivals; no capture has one.
    let inputs = |list: &Delays| -> Result<Vec<PortDelay>, String> {
        list.iter()
            .filter(|(_, _, d)| d[0][1].is_some() || d[1][1].is_some())
            .map(|(p, clock, d)| {
                let max = |rf: usize| d[rf][1].ok_or_else(|| format!("port {p}: an input delay without its max value for both transitions is not modelled"));
                let (r, f) = (max(0)?, max(1)?);
                Ok(PortDelay { port: p.clone(), delay: [[d[0][0].unwrap_or(r), r], [d[1][0].unwrap_or(f), f]], exists: [[true; 2]; 2], clock: *clock })
            })
            .collect()
    };
    // An output delay: each `[rf][min/max]` value as set (`RiseFallMinMax`) — a missing one makes no
    // path end. A max set for one transition only is refused (unwitnessed).
    let outputs = |list: &Delays| -> Result<Vec<PortDelay>, String> {
        list.iter()
            .map(|(p, clock, d)| {
                if d[0][1].is_some() != d[1][1].is_some() {
                    return Err(format!("port {p}: an output delay set for one transition only is not modelled"));
                }
                let exists = [[d[0][0].is_some(), d[0][1].is_some()], [d[1][0].is_some(), d[1][1].is_some()]];
                let v = |rf: usize, mm: usize| d[rf][mm].unwrap_or(0.0);
                Ok(PortDelay { port: p.clone(), delay: [[v(0, 0), v(0, 1)], [v(1, 0), v(1, 1)]], exists, clock: *clock })
            })
            .collect()
    };
    // `group_path -name` (read as [`constraints`] reads it): its pins are the netlist's, so a
    // search without one refuses it; beside a path delay the ids across them are the order they
    // were made in, which the file may not keep.
    let mut pds = path_delays(s, nl, time_scale)?;
    if s.other_exceptions.iter().any(|x| x.cmd == "group_path") {
        let nl = nl.ok_or("group_path without the netlist: not modelled")?;
        // The file keeps no creation order across the two kinds (`write_sdc` sorts exceptions by
        // type priority), and none is needed: a path delay and a group path are never matched
        // against each other (`exceptionTo` filters by kind, the priorities differ, a group path
        // is never tighter) and `groupPathsTo` lists group paths alone.
        pds.extend(group_paths(&s.other_exceptions, s, nl)?);
    }
    Ok(crate::sdc::Sdc {
        clocks,
        input_delays: inputs(&delays[0])?,
        output_delays: outputs(&delays[1])?,
        path_delays: pds,
    })
}

/// Every `set_max_delay` / `set_min_delay` as the reference's `write_sdc` writes it:
/// `[-ignore_clock_latency] [-probe] [-from <objs>] [-through <objs>]... [-to <objs>] <delay>`,
/// objects `[get_pins {..}]` or `[get_clocks {..}]`, `-through` points as [`thru_point`] reads them. Any other flag is refused; so is more than one (an
/// exception's id is the order it was MADE in, which the file may not keep). Which forms the
/// timer models is the search's to say (`Search::path_delays_modelled`).
pub fn path_delays(s: &vyges_loom::sdc::Sdc, nl: Option<&Netlist>, time_scale: f32) -> Result<Vec<crate::sdc::PathDelay>, String> {
    use crate::liberty::{MAX, MIN};
    let mut out = Vec::new();
    for d in &s.path_delays {
        let cmd = if d.max { "set_max_delay" } else { "set_min_delay" };
        if let Some(f) = d.flags.iter().find(|f| !matches!(f.as_str(), "-ignore_clock_latency" | "-probe")) {
            return Err(format!("{cmd} {f}: not modelled"));
        }
        if let Some((f, _)) = d.objects.iter().find(|(f, _)| f != "-from" && f != "-to" && f != "-through") {
            return Err(format!("{cmd} {f}: not modelled"));
        }
        let connected = nl.map(connected_pins);
        let mut thrus = Vec::new();
        for (_, o) in d.objects.iter().filter(|(f, _)| f == "-through") {
            // A point's objects are matched against the netlist ([`search_sdc_on`] has it).
            let (Some(nl), Some(pins)) = (nl, connected.as_ref()) else { return Err(format!("{cmd} -through read without the netlist: not modelled")) };
            thrus.push(thru_point(cmd, o, nl, pins)?);
        }
        if d.value.is_nan() {
            return Err(format!("{cmd}: the delay value is not modelled"));
        }
        // The objects of one flag: (pins, names the clock).
        let objs = |flag: &str| -> Result<(Vec<String>, bool), String> {
            let Some((_, o)) = d.objects.iter().find(|(f, _)| f == flag) else { return Ok((Vec::new(), false)) };
            if o.accessor == "get_pins" {
                Ok((pin_objects(&format!("{cmd} {flag}"), &o.names, connected.as_ref())?, false))
            } else if o.accessor == "get_ports" {
                // A top-level port's pin is named by the port (`write_sdc` writes a port as
                // `[get_ports {..}]`).
                Ok((port_objects(&format!("{cmd} {flag}"), &o.names, nl)?, false))
            } else if o.accessor == "get_clocks" && o.names.len() == 1 && s.clocks.iter().any(|c| c.name == o.names[0]) {
                Ok((Vec::new(), true))
            } else {
                Err(format!("{cmd} {flag} [{} {}]: not modelled (pins, ports or the clock are)", o.accessor, o.names.join(" ")))
            }
        };
        let (from_pins, from_clock) = objs("-from")?;
        let (to_pins, to_clock) = objs("-to")?;
        // Warnings 471 / 473 (`parse_from_arg` / `parse_to_arg`): a side given whose objects
        // match nothing makes no path delay at all
        let given = |flag: &str| d.objects.iter().any(|(f, _)| f == flag);
        if (given("-from") && from_pins.is_empty() && !from_clock) || (given("-to") && to_pins.is_empty() && !to_clock) {
            continue;
        }
        let flag = |f: &str| d.flags.iter().any(|x| x == f);
        out.push(crate::sdc::PathDelay {
            from_pins,
            from_clock,
            to_pins,
            to_clock,
            min_max: if d.max { MAX } else { MIN },
            ignore_clk_latency: flag("-ignore_clock_latency"),
            break_path: !flag("-probe"),
            delay: crate::sdc::user_to_sta(d.value, time_scale),
            false_path: false,
            multicycle: None,
            thrus,
            group: None,
        });
    }
    if out.len() > 1 {
        return Err(format!("{} path delays: not modelled (one is; ids are the order they were made in)", out.len()));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Upstream rule (`Sdc::recordException`: `setId(++exception_id_)` whatever the type; a
    /// trace of the reference on `group_false_path.sdc` numbers group, false, group, false,
    /// multicycle, group, false, group, false 1..9 in file order): false / multicycle paths and
    /// group paths are ONE list in the order their commands made them. A false path of both
    /// checks (two entries here, one exception there) stays together at its place.
    #[test]
    fn false_and_group_paths_are_one_list_in_creation_order() {
        let pd = |tag: &str, mm: usize, group: bool| crate::sdc::PathDelay {
            from_pins: vec![tag.to_string()],
            from_clock: false,
            to_pins: Vec::new(),
            to_clock: false,
            min_max: mm,
            ignore_clk_latency: false,
            break_path: false,
            delay: 0.0,
            false_path: !group,
            multicycle: None,
            thrus: Vec::new(),
            group: group.then(|| tag.to_string()),
        };
        let falses = vec![(Some(2), pd("f2", 0, false)), (Some(2), pd("f2", 1, false)), (Some(5), pd("f5", 1, false))];
        let groups = vec![(Some(1), pd("g1", 1, true)), (Some(3), pd("g3", 1, true)), (Some(6), pd("g6", 1, true))];
        let order: Vec<(String, usize)> = in_creation_order(falses, groups).expect("all made by commands").into_iter().map(|p| (p.from_pins[0].clone(), p.min_max)).collect();
        let want = [("g1", 1), ("f2", 0), ("f2", 1), ("g3", 1), ("f5", 1), ("g6", 1)];
        assert_eq!(order, want.map(|(t, m)| (t.to_string(), m)), "creation order, a two-check false path's entries together");
        // one kind alone: as read, numbers or not
        let alone = in_creation_order(vec![(None, pd("f", 1, false)), (Some(1), pd("f1", 1, false))], Vec::new()).expect("one kind");
        assert_eq!(alone.iter().map(|p| p.from_pins[0].as_str()).collect::<Vec<_>>(), ["f", "f1"]);
        // mixed with what a -reset_path left (re-added at the reset there): refused
        assert!(in_creation_order(vec![(None, pd("f", 1, false))], vec![(Some(1), pd("g", 1, true))]).is_err());
    }

    fn lib() -> Library {
        let text = "library (t) { time_unit : \"1ns\"; capacitive_load_unit (1, pf);\n\
            cell (BUF) { pin (A) { direction : input; capacitance : 0.001; }\n\
              pin (X) { direction : output; function : \"A\"; timing () { related_pin : \"A\"; } } }\n}\n";
        Library::read(&crate::liberty_parse::parse(text).unwrap()).unwrap()
    }

    fn pins(nl: &Netlist, net: &str) -> Vec<String> {
        let n = nl.nets.iter().find(|n| n.name == net).unwrap();
        n.pins.iter().map(|c| nl.pin_name(c)).collect()
    }

    /// Rules, each witnessed by the reference's graph build on the same netlist: instances in name
    /// order; a net's pins last connected first (`ConcreteNet::addPin` prepends), so swapping the
    /// statements reverses the wire edges' loads; its port before them (`visitConnectedPins`
    /// visits terms first: with a port load the float sum of a net's capacitance moved by one ulp
    /// in the last place otherwise, on rv_plic_lite); nets in driver order.
    #[test]
    fn the_netlist_is_laid_out_as_the_reference_network_is() {
        let src = "module ord2 (a, y);\n input a; output y; wire n1;\n\
                   BUF drv (.A(a), .X(n1));\n BUF la (.A(n1), .X());\n BUF lm (.A(n1), .X());\n BUF lz (.A(n1), .X(y));\nendmodule\n";
        let d = vyges_loom::netlist::parse_compact(src).unwrap();
        let nl = netlist(&d, &[lib()]).unwrap();
        let names: Vec<&str> = nl.insts.iter().map(|i| i.0.as_str()).collect();
        assert_eq!(names, ["drv", "la", "lm", "lz"]);
        assert_eq!(pins(&nl, "n1"), ["lz/A", "lm/A", "la/A", "drv/X"]);
        assert_eq!(pins(&nl, "y"), ["y", "lz/X"], "the port (a term) is visited before the pins");
        // drivers: drv/X (n1), lz/X (y) in instance order, then the input a
        let nets: Vec<&str> = nl.nets.iter().map(|n| n.name.as_str()).collect();
        assert_eq!(nets, ["n1", "y", "a"]);

        let swapped = "module ord2 (a, y);\n input a; output y; wire n1;\n\
                   BUF lz (.A(n1), .X(y));\n BUF lm (.A(n1), .X());\n BUF drv (.A(a), .X(n1));\n BUF la (.A(n1), .X());\nendmodule\n";
        let d = vyges_loom::netlist::parse_compact(swapped).unwrap();
        let nl = netlist(&d, &[lib()]).unwrap();
        assert_eq!(pins(&nl, "n1"), ["la/A", "drv/X", "lm/A", "lz/A"]);
    }

    /// Rule (`VerilogReader::mergeAssignNet` at the top, both nets one level: `mergeInto(lhs, rhs)`;
    /// `ConcreteNet::mergeInto` prepends the left net's pins, then its terms, to the right's, which
    /// survives and keeps its name; `makeModuleInstBody` merges where the assign is written): an
    /// `assign` is one net named by its right-hand side, its terms then its pins as the reference
    /// walks them. Witness: the reference's own `term_iterator` / `pin_iterator` on
    /// `tests/data/assign/assign.v`, each list below as it printed it — n6's `u4/A u7/A` is the
    /// merge reversing n5's two earlier loads, `w z` and `f a` the terms prepended in turn.
    #[test]
    fn an_assign_is_one_net_named_and_ordered_as_the_reference_merges_it() {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/");
        let text = std::fs::read_to_string(format!("{dir}correlation/sky130_fd_sc_hd__tt_025C_1v80.lib")).unwrap();
        let libs = [Library::read(&crate::liberty_parse::parse(&text).unwrap()).unwrap()];
        let d = vyges_loom::netlist::load_compact(&format!("{dir}assign/assign.v")).unwrap();
        let nl = design(&d, &libs).unwrap().netlist;
        for (net, want) in [
            ("n1", &["r1/D", "u0/Y"][..]),
            ("q1", &["y", "u1/A", "r1/Q"]),
            ("n2", &["u2/A", "u1/Y"]),
            ("b", &["b", "u1/B"]),
            ("n3", &["w", "z", "u3/A", "u2/X"]),
            ("n6", &["r3/D", "r2/D", "u5/A", "u4/A", "u7/A", "u3/X"]),
            ("a", &["f", "a", "u0/A"]),
            (crate::sim::ZERO_NET, &["k"]),
        ] {
            assert_eq!(pins(&nl, net), want, "net {net}");
        }
        for merged in ["y", "n4", "z", "w", "n5", "f", "k"] {
            assert!(!nl.nets.iter().any(|n| n.name == merged), "{merged} names the net it was merged into");
        }
    }

    /// What the timer has no place for is refused, naming it: a tie, hierarchy, a cell no library
    /// holds, a pin the cell lacks.
    #[test]
    fn what_cannot_be_represented_is_refused() {
        let refused = |src: &str, why: &str| {
            let d = vyges_loom::netlist::parse_compact(src).unwrap();
            let e = netlist(&d, &[lib()]).unwrap_err();
            assert!(e.contains(why), "{e}");
        };
        refused("module t (y); output y; BUF b (.A(1'b0), .X(y)); endmodule\n", "tied to a constant");
        refused("module t (a, y); input a; output y; NAND2 b (.A(a), .B(a), .Y(y)); endmodule\n", "in no library");
        refused("module t (a, y); input a; output y; BUF b (.A(a), .Z(y)); endmodule\n", "no port Z");
        refused("module s (a, y); input a; output y; BUF b (.A(a), .X(y)); endmodule\nmodule t (a, y); input a; output y; s u (.a(a), .y(y)); endmodule\n", "hierarchy");
    }

    /// A clock sense is not modelled by this timer, so a file with one is refused, naming it:
    /// `set_clock_sense`, `set_sense -type clock`, and `set_sense` without `-type` (read as clock,
    /// the SDC 2.1 default). `set_sense -type data` is refused too, as a command not applied.
    #[test]
    fn a_clock_sense_is_refused_naming_it() {
        let d = vyges_loom::netlist::parse_compact("module t (a, y); input a; output y; BUF b (.A(a), .X(y)); endmodule\n").unwrap();
        let nl = netlist(&d, &[lib()]).unwrap();
        let refusal = |line: &str| {
            let s = vyges_loom::sdc::Sdc::parse(&format!("create_clock -name c -period 2 [get_ports a]\n{line}\n")).unwrap();
            constraints_with(&s, &nl, &[lib()], None).err().unwrap_or_default()
        };
        for line in ["set_sense -stop_propagation [get_pins b/X]", "set_sense -type clock -positive [get_pins b/X]", "set_clock_sense -negative [get_pins b/X]"] {
            assert_eq!(refusal(line), "set_sense / set_clock_sense: not modelled by this timer", "{line}");
        }
        let data = refusal("set_sense -type data -positive [get_pins b/X]");
        assert!(data.starts_with("set_sense (rejected: -type data is not modelled"), "{data}");
    }

    /// A command kept as written is judged as every other: one that can move a slack is refused,
    /// naming it; an area or power limit, or a design-rule limit, is a note with its count.
    #[test]
    fn a_kept_command_is_refused_only_when_it_moves_a_slack() {
        let d = vyges_loom::netlist::parse_compact("module t (a, y); input a; output y; BUF b (.A(a), .X(y)); endmodule\n").unwrap();
        let nl = netlist(&d, &[lib()]).unwrap();
        let read = |lines: &str| {
            let s = vyges_loom::sdc::Sdc::parse(&format!("create_clock -name c -period 2 [get_ports a]\n{lines}\n")).unwrap();
            constraints_with(&s, &nl, &[lib()], None).map(|(_, _, notes)| notes)
        };
        let notes = read("set_max_area 0\nset_max_dynamic_power 1\nset_max_leakage_power 1\nset_max_leakage_power 2\nset_min_capacitance 0.01 [get_ports a]")
            .unwrap_or_else(|e| panic!("refused: {e}"));
        for want in [
            "set_max_area: kept and written back, not applied (no slack moves with it)",
            "set_max_leakage_power (2 commands): kept and written back, not applied (no slack moves with it)",
            "set_min_capacitance: kept and written back, not applied (no slack moves with it)",
        ] {
            assert!(notes.iter().any(|n| n == want), "{want}: {notes:?}");
        }
        assert_eq!(read("set_drive 1 [get_ports a]").unwrap_err(), "set_drive (kept as written): not modelled by this timer");
        // Rule (`seedNoDrvrCellSlew`): a zero drive resistance seeds no delay and a zero slew, as
        // an undriven port; beside an input transition it would override that slew.
        assert!(read("set_drive -rise -max 0.0000 [get_ports a]\nset_drive -fall -max 0.0000 [get_ports a]").is_ok());
        assert_eq!(read("set_input_transition 0.1 [get_ports a]\nset_drive 0 [get_ports a]").unwrap_err(), "set_drive (kept as written): not modelled by this timer");
        assert_eq!(read("set_max_area 0\nset_operating_conditions typ").unwrap_err(), "set_operating_conditions (kept as written): not modelled by this timer");
    }

    /// Rules (`Sdc::makeGroupPath`, `group_path` in the reference's `sdc/Sdc.tcl`): a named group
    /// path is one exception of every min/max, its sides ports, pins or `[list …]` of them; the
    /// ids across it and the other exceptions are the order they were made in — kept beside false
    /// and multicycle paths, still refused beside a path delay. `-weight` is read and ignored; `-default`, a second
    /// group of one name (merged by `addException`), a side matching nothing and
    /// `set_path_margin` are refused.
    /// Rule (`get_object_args` in the reference's `CmdArgs.tcl`, which `parse_from_arg`,
    /// `parse_to_arg` and `parse_thrus_arg` read their objects through): an element of a list that
    /// is itself a list is walked in turn, recursively; every other element is one object query.
    /// So `-from [list [get_ports {a}] [list [get_ports c]]]` names what `-from [get_ports {a c}]`
    /// names, on a false path, a multicycle path, a group path and a `-through`. `write_sdc`
    /// writes a merged exception's side in that form. A bare name in a list stays refused.
    #[test]
    fn a_nested_list_of_queries_names_what_its_queries_name() {
        let d = vyges_loom::netlist::parse_compact("module t (a, c, y, z); input a, c; output y, z; BUF b (.A(a), .X(y)); BUF e (.A(c), .X(z)); endmodule\n").unwrap();
        let nl = netlist(&d, &[lib()]).unwrap();
        let read = |lines: &str| {
            let s = vyges_loom::sdc::Sdc::parse(&format!("create_clock -name c -period 2\n{lines}\n")).unwrap();
            constraints_with(&s, &nl, &[lib()], None).map(|(sdc, _, _)| sdc.path_delays)
        };
        for (flat, nested) in [
            ("set_false_path -from [get_ports {a c}] -to [get_ports {y z}]", "set_false_path -from [list [get_ports {a}] [list [get_ports c]]] -to [concat [get_ports y] [list [list [get_ports z]]]]"),
            ("set_multicycle_path 2 -setup -from [get_ports {a c}]", "set_multicycle_path 2 -setup -from [list [list [get_ports a] [get_ports {c}]]]"),
            ("set_false_path -through [get_pins {b/A e/A}]", "set_false_path -through [list [get_pins b/A] [list [get_pins e/A]]]"),
            ("group_path -name g -from [get_ports {a c}]", "group_path -name g -from [list [get_ports a] [list [get_ports c]]]"),
        ] {
            let (f, n) = (read(flat).unwrap(), read(nested).unwrap());
            assert!(!f.is_empty());
            assert_eq!(format!("{f:?}"), format!("{n:?}"), "{nested}");
        }
        let e = read("set_false_path -from [list [get_ports a] c]").unwrap_err();
        assert!(e.contains("not modelled"), "{e}");
    }

    #[test]
    fn a_group_path_is_one_exception_of_every_min_max() {
        let d = vyges_loom::netlist::parse_compact("module t (a, y); input a; output y; BUF b (.A(a), .X(y)); endmodule\n").unwrap();
        let nl = netlist(&d, &[lib()]).unwrap();
        let read = |lines: &str| {
            let s = vyges_loom::sdc::Sdc::parse(&format!("create_clock -name c -period 2\n{lines}\n")).unwrap();
            constraints_with(&s, &nl, &[lib()], None).map(|(sdc, _, _)| sdc.path_delays)
        };
        let g = read("group_path -name g -weight 2 -from [all_inputs -no_clocks] -to [list [get_pins b/A] [get_ports y]]").unwrap();
        assert_eq!(g.len(), 1);
        assert_eq!((g[0].group.as_deref(), &g[0].from_pins, &g[0].to_pins), (Some("g"), &vec!["a".to_string()], &vec!["b/A".to_string(), "y".to_string()]));
        assert!(!g[0].is_path_delay() && !g[0].false_path && g[0].multicycle.is_none());
        for (lines, why) in [
            ("group_path -default -to [get_ports y]", "group_path -default: not modelled"),
            ("group_path -name g -to [get_ports y]\ngroup_path -name g -from [get_ports a]", "twice"),
            ("group_path -name g -to [get_ports nope]", "matches nothing"),
            ("set_path_margin 0.1 -to [get_ports y]", "set_path_margin"),
        ] {
            let e = read(lines).unwrap_err();
            assert!(e.contains(why), "{lines}: {e}");
        }
        // beside a path delay: both read, the path delay first (their relative ids decide nothing)
        let both = read("set_max_delay 1 -from [get_pins b/A] -to [get_pins b/X]\ngroup_path -name g -to [get_ports y]").unwrap();
        assert_eq!(both.iter().map(|p| p.group.is_some()).collect::<Vec<_>>(), [false, true]);
    }

    /// The search's reader for rsz: a hold-only repair carries the per-clock uncertainties (the
    /// reference's hold repair reads them through `PathEnd::checkClkUncertainty`, in hold slacks and
    /// in the setup slacks it guards; witness repair_hold14 call 2); a setup repair with setup
    /// uncertainty is refused (unwitnessed); a hold uncertainty alone leaves a setup repair as is.
    #[test]
    fn a_hold_repair_reads_the_clock_uncertainties() {
        let sdc = |text: &str| vyges_loom::sdc::Sdc::parse(&format!("create_clock -name clk -period 2 [get_ports clk]\n{text}")).unwrap();
        let ns = |v: f64| crate::sdc::user_to_sta(v, 1e-9);
        let both = sdc("set_clock_uncertainty 0.7 clk\n");
        let hold = search_sdc(&both, 1e-9, false, true).unwrap();
        assert_eq!(hold.clocks[0].uncertainty, [Some(ns(0.7)), Some(ns(0.7))]);
        assert!(search_sdc(&both, 1e-9, false, false).unwrap_err().contains("setup repair"));
        let hold_only = sdc("set_clock_uncertainty -hold 0.2 clk\n");
        assert_eq!(search_sdc(&hold_only, 1e-9, false, false).unwrap().clocks[0].uncertainty, [None, None], "a setup repair leaves a hold uncertainty out");
    }

    /// Rules (`Sdc::setPropagatedClock(clk)`: `removeClockLatency(clk, nullptr)`;
    /// `Sdc::setClockLatency(clk)`: `removePropagatedClock(clk)`; `set_propagated_clock` in
    /// `sdc/Sdc.tcl` skips a virtual clock, Warning 450; CTS's `setAllClocksPropagated` skips
    /// virtual clocks too): a clock the run propagates after the file loses the file's network
    /// latency, and a virtual clock keeps its own for the I/O paths. Both commands on one clock in
    /// one file: the later wins (loom applies it as it reads). `-source` on a propagated clock is
    /// refused.
    #[test]
    fn propagating_a_clock_removes_its_network_latency() {
        let nl = netlist(&vyges_loom::netlist::parse_compact("module t (ck, a, y); input ck, a; output y; BUF b (.A(a), .X(y)); endmodule\n").unwrap(), &[lib()]).unwrap();
        let sdc = |t: &str| vyges_loom::sdc::Sdc::parse(&format!("create_clock -name ck -period 5 [get_ports {{ck}}]\ncreate_clock -name vck -period 5\n{t}")).unwrap();
        let ns = |v: f64| crate::sdc::user_to_sta(v, 1e-9);
        let both = sdc("set_clock_latency 1.05 [get_clocks {ck}]\nset_clock_latency 1.05 [get_clocks {vck}]\n");
        let ideal = crate::scenes::mode_search_sdc(&both, &nl, 1e-9, false).unwrap();
        assert_eq!((ideal.clocks[0].latency[0][1], ideal.clocks[1].latency[0][1]), (Some(ns(1.05)), Some(ns(1.05))));
        let prop = crate::scenes::mode_search_sdc(&both, &nl, 1e-9, true).unwrap();
        assert!(prop.clocks[0].propagated && !prop.clocks[1].propagated, "the virtual clock is never propagated");
        assert_eq!(prop.clocks[0].latency, [[None; 2]; 2], "the propagated clock's latency is removed");
        assert_eq!(prop.clocks[1].latency[0][1], Some(ns(1.05)), "the virtual clock keeps its latency");
        // in one file the later command wins (loom applies both rules as it reads)
        let later_latency = crate::scenes::mode_search_sdc(&sdc("set_propagated_clock [get_clocks {ck}]\nset_clock_latency 1.05 [get_clocks {ck}]\n"), &nl, 1e-9, false).unwrap();
        assert!(!later_latency.clocks[0].propagated && later_latency.clocks[0].latency[0][1] == Some(ns(1.05)), "a later latency makes it ideal");
        let source = sdc("set_clock_latency -source 0.2 [get_clocks {ck}]\n");
        assert!(crate::scenes::mode_search_sdc(&source, &nl, 1e-9, true).unwrap_err().contains("-source on a propagated clock"));
    }

    /// Rule (`set_clock_uncertainty` in the reference's `sdc/Sdc.tcl`): `-setup` alone sets the
    /// max value, `-hold` alone the min, neither both; a later command replaces an earlier one's
    /// value for the same clock and min/max; `-from/-to` sets the pair (`-rise_from` / `-fall_to`
    /// one edge each); on a pin it is a pin uncertainty, which this timer refuses.
    #[test]
    fn clock_uncertainties_land_on_their_clocks() {
        use crate::liberty::{FALL, MAX, MIN, RISE};
        let ns = |v: f64| crate::sdc::user_to_sta(v, 1e-9);
        let read = |text: &str| -> Result<Vec<crate::sdc::Clock>, String> {
            let s = vyges_loom::sdc::Sdc::parse(&format!("create_clock -name a -period 2 [get_ports ca]\ncreate_clock -name b -period 3\n{text}")).unwrap();
            let mut clocks = vec![crate::sdc::Clock::new("a", 2e-9, "ca", false), crate::sdc::Clock::new("b", 3e-9, "", false)];
            clock_uncertainties(&s.uncertainties, &mut clocks, 1e-9).map(|_| clocks)
        };
        let c = read("set_clock_uncertainty 0.3 [all_clocks]\nset_clock_uncertainty -setup 0.1 [get_clocks a]\n").unwrap();
        assert_eq!(c[0].uncertainty, [Some(ns(0.3)), Some(ns(0.1))], "a: hold kept, setup replaced");
        assert_eq!(c[1].uncertainty, [Some(ns(0.3)), Some(ns(0.3))]);
        let c = read("set_clock_uncertainty -hold 0.02 -rise_from [get_clocks a] -fall_to [get_clocks b]\n").unwrap();
        assert_eq!(c[1].inter_uncertainties.len(), 1);
        let u = &c[1].inter_uncertainties[0];
        assert_eq!((u.from, u.value[RISE][FALL][MIN], u.value[RISE][FALL][MAX], u.value[FALL][FALL][MIN]), (0, Some(ns(0.02)), None, None));
        let c = read("set_clock_uncertainty -setup 0.2 -from a -to b -rise\n").unwrap();
        assert_eq!((c[1].inter_uncertainties[0].value[FALL][RISE][MAX], c[1].inter_uncertainties[0].value[FALL][FALL][MAX]), (Some(ns(0.2)), None), "-rise after -to: the target's rise edge");
        assert!(read("set_clock_uncertainty 0.1 [get_pins r/CK]\n").unwrap_err().contains("not modelled"));
    }


    /// Rules (`Sdc::makeFalsePath` / `makeExceptionFrom`, probed on the reference with
    /// `rv_plic_lite`): `-setup` is the max paths, `-hold` the min ones, neither both; a side
    /// given whose objects match nothing warns (471 `-from`, 473 `-to`) and makes NO exception —
    /// the slacks were the ones without the command, not those of a path cut everywhere.
    #[test]
    fn false_paths_split_by_min_max_and_skip_an_empty_side() {
        use crate::liberty::{MAX, MIN};
        let src = "module ord2 (a, y);\n input a; output y; wire n1;\n BUF drv (.A(a), .X(n1));\n BUF lz (.A(n1), .X(y));\nendmodule\n";
        let nl = netlist(&vyges_loom::netlist::parse_compact(src).unwrap(), &[lib()]).unwrap();
        let read = |text: &str| {
            let s = vyges_loom::sdc::Sdc::parse(text).unwrap();
            timing_exceptions(&s.exceptions, &s, &nl)
        };
        let f = read("set_false_path -setup -from [get_ports a] -to [get_pins lz/X]\n").unwrap();
        assert_eq!(f.len(), 1);
        assert_eq!((f[0].min_max, f[0].from_pins.clone(), f[0].to_pins.clone()), (MAX, vec!["a".to_string()], vec!["lz/X".to_string()]));
        let f = read("set_false_path -to [get_ports y]\n").unwrap();
        assert_eq!(f.iter().map(|p| p.min_max).collect::<Vec<_>>(), vec![MIN, MAX]);
        assert!(read("set_false_path -from [get_ports -quiet nope]\nset_false_path -from [get_ports a] -to [get_ports -quiet nope2]\n").unwrap().is_empty(), "an empty side: no exception");
        // Each `-through` a point, in order: pins and ports, nets, cells.
        let f = read("set_false_path -from [get_ports a] -through [get_pins lz/A] -through [get_nets n1] -through [get_cells drv] -through [get_ports y]\n").unwrap();
        let t = |pins: &[&str], nets: &[&str], insts: &[&str]| crate::sdc::Thru { pins: pins.iter().map(|x| x.to_string()).collect(), nets: nets.iter().map(|x| x.to_string()).collect(), insts: insts.iter().map(|x| x.to_string()).collect() };
        assert_eq!(f[0].thrus, vec![t(&["lz/A"], &[], &[]), t(&[], &["n1"], &[]), t(&[], &[], &["drv"]), t(&["y"], &[], &[])]);
        assert!(read("set_false_path -through n1\n").unwrap_err().contains("not modelled"), "a bare name: refused");
        assert!(read("set_false_path -through [get_nets -quiet nope]\n").unwrap_err().contains("matches nothing"));
        assert!(read("set_false_path -rise_through [get_nets n1]\n").unwrap_err().contains("not modelled"));
    }

    /// What `get_pins` patterns match (every connected pin's `inst/port`) is built only when an
    /// exception's pin pattern needs it, and once for the false paths and the group paths
    /// together: an SDC without one never pays for it (a large design spent seconds on it, twice,
    /// for nothing).
    #[test]
    fn the_exception_pin_list_is_built_once_and_only_when_needed() {
        let src = "module ord3 (a, y);\n input a; output y; wire n1;\n BUF drv (.A(a), .X(n1));\n BUF lz (.A(n1), .X(y));\nendmodule\n";
        let nl = netlist(&vyges_loom::netlist::parse_compact(src).unwrap(), &[lib()]).unwrap();
        let built = |text: &str| {
            let s = vyges_loom::sdc::Sdc::parse(text).unwrap();
            let before = CONNECTED_PINS_BUILT.with(|c| c.get());
            let pins = std::cell::OnceCell::new();
            timing_exceptions_made(&s.exceptions, &s, &nl, &pins).unwrap();
            group_paths_made(&s.other_exceptions, &s, &nl, &pins).unwrap();
            CONNECTED_PINS_BUILT.with(|c| c.get()) - before
        };
        assert_eq!(built("set_false_path -from [get_ports a] -to [get_ports y]\ngroup_path -name g -from [get_ports a]\n"), 0, "no pin pattern: never built");
        assert_eq!(built("set_false_path -through [get_pins lz/A]\ngroup_path -name g -through [get_pins drv/X]\n"), 1, "two commands with pin patterns: built once");
    }

    /// Rules (`Sdc::makeClkGroupExclusions`, `get_clocks_warn`; witnessed by the `clock_groups`
    /// correlation variant): clocks in different groups of one command are cut apart; one group
    /// cuts its clocks from every other; a name matching no clock is dropped, and a group left
    /// empty is not made — so `-group {a} -group {nope}` is one group and cuts `a` from all;
    /// `-asynchronous -allow_paths` cuts nothing; a command of an existing `-name` replaces it.
    #[test]
    fn clock_groups_cut_the_clocks_the_reference_cuts() {
        let cut = |text: &str| -> Vec<Vec<usize>> {
            let s = vyges_loom::sdc::Sdc::parse(&format!("create_clock -name a -period 2 [get_ports ca]\ncreate_clock -name b -period 3\ncreate_clock -name c -period 4\n{text}")).unwrap();
            let mut clocks: Vec<crate::sdc::Clock> = ["a", "b", "c"].iter().map(|n| crate::sdc::Clock::new(n, 2e-9, "", false)).collect();
            clock_groups(&s.clock_groups, &mut clocks).unwrap();
            clocks.into_iter().map(|c| c.excluded).collect()
        };
        assert_eq!(cut("set_clock_groups -asynchronous -group {a} -group {b}\n"), vec![vec![1], vec![0], vec![]]);
        assert_eq!(cut("set_clock_groups -logically_exclusive -group {c}\n"), vec![vec![2], vec![2], vec![0, 1]]);
        assert_eq!(cut("set_clock_groups -asynchronous -group {a} -group {nope}\n"), vec![vec![1, 2], vec![0], vec![0]]);
        assert_eq!(cut("set_clock_groups -asynchronous -allow_paths -group {a} -group {b}\n"), vec![Vec::<usize>::new(); 3]);
        assert_eq!(cut("set_clock_groups -name g -asynchronous -group {a} -group {b}\nset_clock_groups -name g -asynchronous -allow_paths -group {a} -group {b}\n"), vec![Vec::<usize>::new(); 3]);
    }

    /// Rule (`Sdc::makeGroupPath` on the repair's timer, as [`constraints`] reads it): the
    /// search's constraints carry each named group too — read against the netlist, so the
    /// netlist-less reader refuses it. Beside a path delay it is read too: the two kinds are never
    /// matched against each other, so their relative ids (which `write_sdc` does not keep) decide
    /// nothing. `-from [get_ports ..]` names the port's pin.
    #[test]
    fn the_search_constraints_carry_a_group_path() {
        let nl = netlist(&vyges_loom::netlist::parse_compact("module t (a, y); input a; output y; BUF b (.A(a), .X(y)); endmodule\n").unwrap(), &[lib()]).unwrap();
        let sdc = |t: &str| vyges_loom::sdc::Sdc::parse(&format!("create_clock -name c -period 2\n{t}\n")).unwrap();
        let g = search_sdc_on(&sdc("group_path -name reg2out -from [get_ports a] -to [get_ports y]"), &nl, 1e-9, false, false).unwrap();
        assert_eq!(g.path_delays.len(), 1);
        assert_eq!((g.path_delays[0].group.as_deref(), &g.path_delays[0].to_pins), (Some("reg2out"), &vec!["y".to_string()]));
        assert!(search_sdc(&sdc("group_path -name g -to [get_ports y]"), 1e-9, false, false).unwrap_err().contains("without the netlist"));
        let both = search_sdc_on(&sdc("set_max_delay 1 -from [get_ports a] -to [get_pins b/X]\ngroup_path -name g -to [get_ports y]"), &nl, 1e-9, false, false).unwrap();
        assert_eq!(both.path_delays.len(), 2);
        assert_eq!((&both.path_delays[0].from_pins, both.path_delays[0].group.is_none()), (&vec!["a".to_string()], true));
        assert_eq!(both.path_delays[1].group.as_deref(), Some("g"));
        // a hierarchical database's leaf `u/ff` (plain divider): `u/ff/A` is its pin
        let hier = netlist(&vyges_loom::netlist::parse_compact("module t (a, y); input a; output y; BUF \\u/ff  (.A(a), .X(y)); endmodule\n").unwrap(), &[lib()]).unwrap();
        let h = search_sdc_on(&sdc("set_max_delay 1 -from [get_ports a] -to [get_pins u/ff/X]"), &hier, 1e-9, false, false).unwrap();
        assert_eq!(h.path_delays[0].to_pins, vec!["u/ff/X".to_string()]);
        let none = search_sdc_on(&sdc("set_max_delay 1 -from [get_ports nope] -to [get_pins b/X]"), &nl, 1e-9, false, false).unwrap();
        assert!(none.path_delays.is_empty(), "a -from matching nothing makes no path delay");
    }

    /// Rule (one `Sta` per run: `Resizer` ranks the slacks `Search` finds on the mode's one
    /// `Sdc`): a repair's search reads the constraints the timer reports on —
    /// [`crate::scenes::mode_search_sdc`] equals [`constraints`]' `Sdc`. Each clock keeps BOTH
    /// uncertainties (`ClockUncertainties` holds `-setup` and `-hold` whatever the command), the
    /// latency on the ideal real clock and the virtual one, and the group and false paths in the
    /// order they were made (`write_sdc` writes the groups first). The design-wide search reader
    /// a setup repair used refused all of it.
    #[test]
    fn a_repair_searches_the_constraints_the_timer_reports_on() {
        let nl = netlist(&vyges_loom::netlist::parse_compact("module t (ck, a, r, y, h); input ck, a, r; output y, h; BUF b (.A(a), .X(y)); BUF c (.A(r), .X(h)); endmodule
").unwrap(), &[lib()]).unwrap();
        let text = "create_clock -name ck -period 5 [get_ports {ck}]\n\
            set_clock_uncertainty -setup 0.25 ck\nset_clock_uncertainty -hold 0.03 ck\n\
            create_clock -name vck -period 5\n\
            set_clock_uncertainty -setup 0.25 vck\nset_clock_uncertainty -hold 0.03 vck\n\
            set_clock_latency 1.05 [get_clocks {ck}]\nset_clock_latency 1.05 [get_clocks {vck}]\n\
            set_input_delay 1.75 -clock [get_clocks {vck}] -max [get_ports {a r}]\n\
            set_output_delay 1.75 -clock [get_clocks {vck}] -max [get_ports {y h}]\n\
            group_path -name INPUTS -from [list [get_ports {a}] [get_ports {r}]]\n\
            group_path -name COMBO -from [list [get_ports {a}]] -to [list [get_ports {y}]]\n\
            group_path -name OUTPUTS -to [list [get_ports {y}] [get_ports {h}]]\n\
            set_false_path -from [list [get_ports {r}]]\nset_false_path -to [list [get_ports {h}]]\n";
        let s = vyges_loom::sdc::Sdc::parse(text).unwrap();
        let ns = |v: f64| crate::sdc::user_to_sta(v, 1e-9);
        let repair = crate::scenes::mode_search_sdc(&s, &nl, 1e-9, false).unwrap();
        let (timer, _, _) = constraints(&s, &nl, &[lib()]).unwrap();
        assert_eq!(format!("{repair:?}"), format!("{timer:?}"), "the repair's search reads what the timer reads");
        for c in &repair.clocks {
            assert_eq!(c.uncertainty, [Some(ns(0.03)), Some(ns(0.25))], "{}: hold and setup", c.name);
            assert_eq!(c.latency[0][1], Some(ns(1.05)), "{}: the ideal latency", c.name);
        }
        // a false path is one exception per min/max (`-setup` and `-hold` both), in file order
        let (min, max) = (crate::liberty::MIN, crate::liberty::MAX);
        let kinds: Vec<(Option<&str>, bool, usize)> = repair.path_delays.iter().map(|p| (p.group.as_deref(), p.false_path, p.min_max)).collect();
        assert_eq!(kinds, vec![(Some("INPUTS"), false, max), (Some("COMBO"), false, max), (Some("OUTPUTS"), false, max), (None, true, min), (None, true, max), (None, true, min), (None, true, max)]);
        assert!(search_sdc_on(&s, &nl, 1e-9, false, false).is_err(), "the design-wide reader refuses it");
        // the run's command propagating the clocks is read through too
        let prop = crate::scenes::mode_search_sdc(&vyges_loom::sdc::Sdc::parse("create_clock -name ck -period 5 [get_ports {ck}]\nset_clock_uncertainty -setup 0.25 ck\n").unwrap(), &nl, 1e-9, true).unwrap();
        assert!(prop.clocks[0].propagated);
    }

    /// Rules (`SdcNetwork::findPinsMatching` / `findInstancesMatching`, `parse_from_arg`,
    /// `set_clock_latency` in `Sdc.tcl`): the database keeps an instance's brackets escaped
    /// (`b\[1\]`) and written SDC does not, so a pin of a path delay or a clock latency, and a
    /// `-through` cell, written `b[1]` is the instance `b\[1\]` — not a pin that matches nothing.
    /// A side whose pins match nothing makes no path delay (471 / 473); a latency on pins that
    /// match nothing sets none. Without the netlist a pin pattern is refused.
    #[test]
    fn pin_and_cell_objects_are_found_as_the_reference_network_finds_them() {
        let src = "module t (ck, a, y); input ck, a; output y; wire n1; BUF \\b\\[1\\] (.A(a), .X(n1)); BUF lz (.A(n1), .X(y)); endmodule\n";
        let nl = netlist(&vyges_loom::netlist::parse_compact(src).unwrap(), &[lib()]).unwrap();
        assert_eq!(nl.insts[0].0, "b\\[1\\]", "the escaped identifier keeps the database's escapes");
        let sdc = |t: &str| vyges_loom::sdc::Sdc::parse(&format!("create_clock -name c -period 2 [get_ports ck]\n{t}\n")).unwrap();
        let on = |t: &str| search_sdc_on(&sdc(t), &nl, 1e-9, false, false);
        let g = on("set_max_delay 1 -from [get_pins b[1]/A] -to [get_pins {lz/X lz/*}]").unwrap();
        assert_eq!((g.path_delays[0].from_pins.clone(), g.path_delays[0].to_pins.clone()), (vec!["b\\[1\\]/A".to_string()], vec!["lz/X".to_string(), "lz/A".to_string()]), "in pattern order, each pin once");
        assert!(on("set_max_delay 1 -from [get_pins nope/A] -to [get_pins lz/X]").unwrap().path_delays.is_empty(), "an empty side: no path delay");
        let t = on("set_max_delay 1 -through [get_cells b[1]] -through [get_cells l*]").unwrap();
        assert_eq!((t.path_delays[0].thrus[0].insts.clone(), t.path_delays[0].thrus[1].insts.clone()), (vec!["b\\[1\\]".to_string()], vec!["lz".to_string()]));
        let l = on("set_clock_latency 0.2 [get_pins b[1]/A]").unwrap();
        assert_eq!(l.clocks[0].pin_latencies.iter().map(|x| x.pin.as_str()).collect::<Vec<_>>(), ["b\\[1\\]/A"]);
        assert!(on("set_clock_latency 0.2 [get_pins nope/A]").unwrap().clocks[0].pin_latencies.is_empty());
        assert!(search_sdc(&sdc("set_max_delay 1 -from [get_pins b*/A]"), 1e-9, false, false).unwrap_err().contains("without the netlist"));
        assert_eq!(search_sdc(&sdc("set_max_delay 1 -from [get_pins lz/A]"), 1e-9, false, false).unwrap().path_delays[0].from_pins, ["lz/A"], "a name without the netlist: as written");
    }

    /// Rules (`Sdc::setClockLatency(clk, nullptr, …)`): a latency on clocks is the clock's own,
    /// `-rise` / `-fall` and `-min` / `-max` picking what is set; of a network latency and
    /// `set_propagated_clock` on one clock, the later removes the earlier.
    #[test]
    fn a_clock_latency_lands_on_its_clocks() {
        use crate::liberty::{FALL, MAX, MIN, RISE};
        let ns = |v: f64| Some(crate::sdc::user_to_sta(v, 1e-9));
        let src = "module ord2 (ck, a, y);\n input ck, a; output y; wire n1;\n BUF drv (.A(a), .X(n1));\n BUF lz (.A(n1), .X(y));\nendmodule\n";
        let nl = netlist(&vyges_loom::netlist::parse_compact(src).unwrap(), &[lib()]).unwrap();
        let read = |text: &str| {
            let s = vyges_loom::sdc::Sdc::parse(&format!("create_clock -name c -period 2 [get_ports ck]\ncreate_clock -name v -period 2\n{text}")).unwrap();
            search_sdc_on(&s, &nl, 1e-9, false, false)
        };
        let sdc = read("set_clock_latency 0.3 [all_clocks]\nset_clock_latency -max -rise 0.45 [get_clocks c]\n").unwrap();
        assert_eq!((sdc.clocks[0].latency[RISE][MAX], sdc.clocks[0].latency[RISE][MIN], sdc.clocks[0].latency[FALL][MAX]), (ns(0.45), ns(0.3), ns(0.3)));
        assert_eq!(sdc.clocks[1].latency[RISE][MAX], ns(0.3), "a virtual clock takes one too");
        // `-source` (`ClockInsertion`): `[rf][min/max][early/late]`, -early / -late neither: both
        let sdc = read("set_clock_latency -source 0.35 [get_clocks c]\nset_clock_latency -source -late -max 0.5 [get_clocks c]\n").unwrap();
        let ins = sdc.clocks[0].insertion[RISE];
        assert_eq!((ins[MAX][MAX], ins[MAX][MIN], ins[MIN][MAX]), (ns(0.5), ns(0.35), ns(0.35)));
        assert_eq!(sdc.clocks[0].latency, [[None; 2]; 2], "a source latency is no network latency");
        assert!(read("set_clock_latency -source 0.2 [get_pins drv/A]\n").unwrap_err().contains("-source"));
        // `Sdc::setClockLatency` removes an earlier `set_propagated_clock` on the clock (loom)
        let later = read("set_propagated_clock [get_clocks c]\nset_clock_latency 0.3 [get_clocks c]\n").unwrap();
        assert_eq!((later.clocks[0].propagated, later.clocks[0].latency[RISE][MAX]), (false, ns(0.3)), "the later latency wins");
        // `Sdc::setPropagatedClock` → `removeClockLatency(clk)`: and the other way round
        let later = read("set_clock_latency 0.3 [get_clocks c]\nset_propagated_clock [get_clocks c]\n").unwrap();
        assert_eq!((later.clocks[0].propagated, later.clocks[0].latency[RISE][MAX]), (true, None), "the later propagation wins");
    }

    /// Rules (`set_timing_derate` in `Sdc.tcl`): `-early` is min, `-late` max, exactly one
    /// required; with no type flag cell and net delays are derated but NOT cell checks; neither
    /// `-clock` nor `-data` is both, neither `-rise` nor `-fall` both; a later command overwrites
    /// only what it names. (The `derate` correlation variant witnesses cell delays and checks;
    /// `-clock` is unwitnessed there, the design's clock reaching its registers over wires alone.)
    #[test]
    fn timing_derates_set_what_their_flags_name() {
        use crate::graph::{DERATE_CELL_CHECK, DERATE_CELL_DELAY, DERATE_CLK, DERATE_DATA, DERATE_NET_DELAY};
        use crate::liberty::{FALL, MAX, MIN, RISE};
        let read = |text: &str| timing_derates(&vyges_loom::sdc::Sdc::parse(text).unwrap().derates);
        let f = read("set_timing_derate -late 1.05\nset_timing_derate -late -cell_delay -rise -data 1.08\n").unwrap().unwrap();
        assert_eq!((f[DERATE_CELL_DELAY][DERATE_DATA][RISE][MAX], f[DERATE_CELL_DELAY][DERATE_CLK][RISE][MAX], f[DERATE_NET_DELAY][DERATE_DATA][FALL][MAX]), (Some(1.08), Some(1.05), Some(1.05)));
        assert_eq!((f[DERATE_CELL_CHECK][DERATE_DATA][RISE][MAX], f[DERATE_CELL_DELAY][DERATE_DATA][RISE][MIN]), (None, None), "no check, no early");
        assert!(read("set_timing_derate 1.05\n").unwrap_err().contains("111"));
        // both -early and -late (Error 110): loom refuses it as it reads the SDC, before this
        let both = vyges_loom::sdc::Sdc::parse("set_timing_derate -early -late 1.05\n").unwrap();
        assert!(both.derates.is_empty() && both.rejected.iter().any(|r| r.contains("110")), "{:?}", both.rejected);
        assert!(read("").unwrap().is_none());
    }

    /// Rules (`set_clock_transition` in `Sdc.tcl`, `Clock::setSlew`): `-rise` / `-fall` and
    /// `-min` / `-max` pick what is set (neither: both), a later command overwrites only those; a
    /// virtual clock takes none (Warning 419).
    #[test]
    fn clock_transitions_set_what_their_flags_name() {
        use crate::liberty::{FALL, MAX, MIN, RISE};
        let ns = |v: f64| Some(crate::sdc::user_to_sta(v, 1e-9));
        let s = vyges_loom::sdc::Sdc::parse("create_clock -name a -period 2 [get_ports ca]\ncreate_clock -name v -period 3\nset_clock_transition 0.15 [all_clocks]\nset_clock_transition -rise -max 0.25 [get_clocks a]\n").unwrap();
        let mut clocks = vec![crate::sdc::Clock::new("a", 2e-9, "ca", false), crate::sdc::Clock::new("v", 3e-9, "", false)];
        let mut notes = Vec::new();
        clock_transitions(&s.clock_transitions, &mut clocks, 1e-9, &mut notes).unwrap();
        assert_eq!((clocks[0].slew[RISE][MAX], clocks[0].slew[RISE][MIN], clocks[0].slew[FALL][MAX]), (ns(0.25), ns(0.15), ns(0.15)));
        assert_eq!(clocks[1].slew, [[None; 2]; 2], "virtual: none");
        assert_eq!(notes.len(), 1);
    }

    /// Rule (`set_clock_transition` → `Clock::setSlew`, read by `ClkNetwork::idealClkSlew`): the
    /// delay-calculation environment carries each clock's slews as its commands left them, with
    /// the clock's source pins; a virtual clock takes none (Warning 419) and a clock no command
    /// names is absent.
    /// Rules (`all_registers` = every instance with a register clock pin; an instance `-from`
    /// matches a path start pin on it, `Sdc::exceptionFromStates`; written back by the
    /// reference's `write_sdc` since OpenSTA `842c479`): `-from [all_registers]` is the registers'
    /// clock pins, in instance order, inside a `[list …]` too, for false, multicycle, group and
    /// path-delay commands; `-to [all_registers]` and an option stay refused.
    #[test]
    fn from_all_registers_is_every_register_clock_pin() {
        let lib = r#"library (t) { time_unit : "1ns"; capacitive_load_unit (1, pf);
          cell (buf) { pin (A) { direction : input; capacitance : 0.001; }
            pin (X) { direction : output; function : "A"; timing () { related_pin : "A"; } } }
          cell (dff) { ff (IQ, IQN) { clocked_on : "CK"; next_state : "D"; }
            pin (CK) { direction : input; capacitance : 0.001; clock : true; }
            pin (D) { direction : input; capacitance : 0.001; timing () { related_pin : "CK"; timing_type : setup_rising; } }
            pin (Q) { direction : output; function : "IQ"; timing () { related_pin : "CK"; timing_type : rising_edge; } } } }"#;
        let libs = vec![Library::read(&crate::liberty_parse::parse(lib).unwrap()).unwrap()];
        let i = |k: usize, p: &str| Conn::Inst(k, p.into());
        let net = |n: &str, pins: Vec<Conn>| Net { name: n.into(), pins }.into();
        let nl = Netlist {
            insts: vec![crate::netlist::inst("r2", "dff"), crate::netlist::inst("b", "buf"), crate::netlist::inst("r1", "dff")],
            ports: vec![("ck".into(), PortDir::Input), ("a".into(), PortDir::Input), ("y".into(), PortDir::Output)],
            nets: vec![
                net("ck", vec![Conn::Port(0), i(2, "CK"), i(0, "CK")]),
                net("a", vec![Conn::Port(1), i(2, "D")]),
                net("m", vec![i(2, "Q"), i(1, "A")]),
                net("n", vec![i(1, "X"), i(0, "D")]),
                net("y", vec![i(0, "Q"), Conn::Port(2)]),
            ],
        };
        let read = |line: &str| {
            let s = vyges_loom::sdc::Sdc::parse(&format!("create_clock -name c -period 2 [get_ports ck]\n{line}\n")).unwrap();
            constraints(&s, &nl, &libs).map(|(sdc, _, _)| sdc.path_delays)
        };
        let regs = ["r2/CK", "r1/CK"];
        for line in ["set_false_path -setup -from [all_registers] -to [get_ports y]", "set_multicycle_path 2 -from [all_registers]", "group_path -name g -from [list [all_registers]]", "set_max_delay 1 -ignore_clock_latency -from [all_registers] -to [get_pins r2/D]"] {
            let pds = read(line).unwrap_or_else(|e| panic!("{line}: {e}"));
            assert_eq!(pds.len(), 1, "{line}");
            assert_eq!(pds[0].from_pins, regs, "{line}");
        }
        assert!(read("set_false_path -to [all_registers]").is_err(), "an instance -to: refused");
        assert!(read("set_false_path -from [all_registers -clock c]").is_err(), "an option: refused");
    }

    #[test]
    fn sdc_env_carries_each_clocks_transition() {
        use crate::liberty::{FALL, MAX, MIN, RISE};
        let ns = |v: f64| Some(crate::sdc::user_to_sta(v, 1e-9));
        let src = "module t (ca, cb, y);\n input ca, cb; output y;\n BUF b (.A(ca), .X(y));\nendmodule\n";
        let nl = netlist(&vyges_loom::netlist::parse_compact(src).unwrap(), &[lib()]).unwrap();
        let s = vyges_loom::sdc::Sdc::parse("create_clock -name a -period 2 [get_ports ca]\ncreate_clock -name v -period 3\ncreate_clock -name b -period 2 [get_ports cb]\nset_clock_transition 0.15 [get_clocks {a v}]\nset_clock_transition -rise -max 0.25 [get_clocks a]\n").unwrap();
        let env = sdc_env(&s, &[lib()], &nl).unwrap();
        assert_eq!(env.clock_slews.len(), 1, "{:?}", env.clock_slews);
        let a = &env.clock_slews[0];
        assert_eq!((a.name.as_str(), a.sources.clone()), ("a", vec!["ca".to_string()]));
        assert_eq!((a.slew[RISE][MAX], a.slew[RISE][MIN], a.slew[FALL][MAX], a.slew[FALL][MIN]), (ns(0.25), ns(0.15), ns(0.15), ns(0.15)));
        let none = vyges_loom::sdc::Sdc::parse("create_clock -name a -period 2 [get_ports ca]\n").unwrap();
        assert!(sdc_env(&none, &[lib()], &nl).unwrap().clock_slews.is_empty());
    }

    /// Rule (`set_multicycle_path` in `Sdc.tcl`): one exception per command — `-setup` alone is
    /// max, `-hold` alone min, else neither (`all`); `-end` unless `-hold` alone or `-start`.
    #[test]
    fn a_multicycle_path_reads_as_the_reference_makes_it() {
        use crate::liberty::{MAX, MIN};
        let src = "module ord2 (a, y);\n input a; output y; wire n1;\n BUF drv (.A(a), .X(n1));\n BUF lz (.A(n1), .X(y));\nendmodule\n";
        let nl = netlist(&vyges_loom::netlist::parse_compact(src).unwrap(), &[lib()]).unwrap();
        let read = |text: &str| {
            let s = vyges_loom::sdc::Sdc::parse(text).unwrap();
            timing_exceptions(&s.exceptions, &s, &nl).unwrap()
        };
        let one = |text: &str| {
            let f = read(text);
            assert_eq!(f.len(), 1, "{text}");
            let m = f[0].multicycle.expect("a multicycle path");
            (f[0].min_max, m.multiplier, m.use_end_clk, m.all)
        };
        assert_eq!(one("set_multicycle_path 2 -from [get_ports a]\n"), (MAX, 2, true, true));
        assert_eq!(one("set_multicycle_path -setup 3 -to [get_ports y]\n"), (MAX, 3, true, false));
        assert_eq!(one("set_multicycle_path -hold 1 -to [get_ports y]\n"), (MIN, 1, false, false));
        assert_eq!(one("set_multicycle_path -hold -end 1 -to [get_ports y]\n"), (MIN, 1, true, false));
        assert_eq!(one("set_multicycle_path -setup -start 2 -to [get_ports y]\n"), (MAX, 2, false, false));
    }

    /// The constraints a flow generates — every input and output delayed through `[all_inputs]` /
    /// `[all_outputs]` — read for the timing search: expanded to the design's ports, the clock's
    /// own port skipped (STA-0441). Read unexpanded they stopped repair_timing with an error.
    #[test]
    fn io_delays_on_all_inputs_and_outputs_reach_the_search() {
        use crate::netlist::{Netlist, PortDir::*};
        let sdc = vyges_loom::sdc::Sdc::parse(
            "create_clock -name clk -period 25 [get_ports {clk}]\nset_input_delay 5.0 -clock clk [all_inputs]\nset_output_delay 5.0 -clock clk [all_outputs]\n",
        )
        .unwrap();
        let nl = Netlist { insts: vec![], ports: vec![("clk".into(), Input), ("a".into(), Input), ("y".into(), Output)], nets: vec![] };
        assert!(search_sdc(&sdc, 1e-9, false, false).is_err(), "the plain reader reads only named ports");
        let ss = search_sdc_on(&sdc, &nl, 1e-9, false, false).unwrap();
        assert_eq!(ss.input_delays.iter().map(|d| d.port.as_str()).collect::<Vec<_>>(), ["a"]);
        assert_eq!(ss.output_delays.iter().map(|d| d.port.as_str()).collect::<Vec<_>>(), ["y"]);
    }

    /// `[lsearch -inline -all -not -exact [all_inputs] $clk_port]` (every input but the clock's,
    /// the usual flow constraint) reaches the search as the inputs less that port, netlist order.
    #[test]
    fn every_input_but_the_clock_port_reaches_the_search() {
        use crate::netlist::{Netlist, PortDir::*};
        let sdc = vyges_loom::sdc::Sdc::parse(
            "set clk_port [get_ports clk]\ncreate_clock -name clk -period 25 $clk_port\nset non_clock_inputs [lsearch -inline -all -not -exact [all_inputs] $clk_port]\nset_input_delay 5.0 -clock clk $non_clock_inputs\n",
        )
        .unwrap();
        let nl = Netlist { insts: vec![], ports: vec![("a".into(), Input), ("clk".into(), Input), ("b".into(), Inout), ("y".into(), Output)], nets: vec![] };
        let ss = search_sdc_on(&sdc, &nl, 1e-9, false, false).unwrap();
        assert_eq!(ss.input_delays.iter().map(|d| d.port.as_str()).collect::<Vec<_>>(), ["a", "b"]);
    }

    /// Rules (`Sta::makeGeneratedClock`, `Clock::generate`, `Search::clockInsertion`): a
    /// generated clock of an ideal master is a clock at its pin with the derived waveform (no
    /// source latency); its master is the clock on `-source`, or `-master_clock`. A propagated
    /// master (the generated-clock insertion search), or a `-source` no clock is defined on, is
    /// refused.
    #[test]
    fn a_generated_clock_of_an_ideal_master_is_a_clock_at_its_pin() {
        let read = |text: &str| search_sdc(&vyges_loom::sdc::Sdc::parse(text).unwrap(), 1e-9, false, false);
        let master = "create_clock -name clk -period 10 -waveform {1 6} [get_ports clk]\n";
        let sdc = read(&format!("{master}create_generated_clock -name div2 -source [get_ports clk] -divide_by 2 [get_ports a]\n")).unwrap();
        let g = &sdc.clocks[1];
        let p = crate::sdc::user_to_sta(10.0, 1e-9) * 2.0;
        let rise = crate::sdc::user_to_sta(1.0, 1e-9);
        assert_eq!((g.name.as_str(), g.source.as_str(), g.period, g.waveform), ("div2", "a", p, [rise, rise + p / 2.0]));
        assert!(g.insertion.iter().flatten().flatten().all(Option::is_none), "no source latency");
        // `-edges` picks the master's edges (here at 1, 6, 11, 16, 21): {1 3 5} rises at 1, falls at
        // 11, period 20
        let ed = read(&format!("{master}create_generated_clock -name e -source [get_ports clk] -master_clock clk -edges {{1 3 5}} [get_ports a]\n")).unwrap();
        assert_eq!((ed.clocks[1].period, ed.clocks[1].waveform), (p, [rise, crate::sdc::user_to_sta(11.0, 1e-9)]));
        // `-invert` without -divide_by, -multiply_by or -combinational is the reference's Error 389:
        // the clock is never made
        let inv = vyges_loom::sdc::Sdc::parse(&format!("{master}create_generated_clock -name i -source [get_ports clk] -edges {{1 2 3}} -invert [get_ports a]\n")).unwrap();
        assert!(inv.clocks.len() == 1 && inv.rejected.iter().any(|r| r.contains("389")), "{:?}", inv.rejected);
        let e = search_sdc(&vyges_loom::sdc::Sdc::parse(&format!("{master}create_generated_clock -name div2 -source [get_ports clk] -divide_by 2 [get_ports a]\n")).unwrap(), 1e-9, true, false).unwrap_err();
        assert!(e.contains("propagated"), "{e}");
        let e = read(&format!("{master}create_generated_clock -name div2 -source [get_ports b] -divide_by 2 [get_ports a]\n")).unwrap_err();
        assert!(e.contains("-source"), "{e}");
    }

    /// Rules (`Sdc::allOutputs` / `Sdc::allInputs`): any-output = output or bidirect; any-input =
    /// input or bidirect; `-no_clocks` drops clock-source ports only from `all_inputs`, and is not
    /// a flag of `all_outputs`. Netlist order is kept.
    #[test]
    fn port_collections_expand_as_the_reference_does() {
        use crate::netlist::PortDir::*;
        let ports = [("clk".to_string(), Input), ("a".into(), Input), ("io".into(), Inout), ("y".into(), Output)];
        let clk: std::collections::HashSet<&str> = ["clk"].into();
        let none: &[String] = &[];
        assert_eq!(port_collection("all_outputs", none, &ports, &clk).unwrap(), ["io", "y"]);
        assert_eq!(port_collection("all_inputs", none, &ports, &clk).unwrap(), ["clk", "a", "io"]);
        assert_eq!(port_collection("all_inputs", &["-no_clocks".into()], &ports, &clk).unwrap(), ["a", "io"]);
        assert_eq!(port_collection("all_outputs", &["-no_clocks".into()], &ports, &clk), Err("-no_clocks".into()));
        assert_eq!(port_collection("all_inputs", &["-level_sensitive".into()], &ports, &clk), Err("-level_sensitive".into()));
    }
}
