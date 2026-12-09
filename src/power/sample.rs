// SPDX-License-Identifier: Apache-2.0
//! The sample domains of registers (OpenSTA `97072f9b`, the clock gated register sampling of the
//! b6cfa691 pin): which clock and which enables decide the edges a register samples its data at,
//! and the sampling of a two-state data process at those edges. The register output formulas in
//! the parent module read them. Stages in the reference's order:
//! `regClkPeriod`, `stateInNextState`, `stateNextCofactors`, `dataPeriod`, `related`,
//! `netDriver`, `combInputs`, `clockDomain`, `rootDrivers`, `regSampleDomain`,
//! `outputSequential`, `driverSampleDomains`, `dataInSampleDomain`, `sampledChange`.
//!
//! A pin is its FIRST vertex (`pin_key`). The domains read only the netlist, the clock network
//! and the simulation constants, so they are cached for one propagation, as the reference's are
//! (cleared at `ensureActivities`).

use super::{has_port, is_any_input, is_internal_port, state_next_cofactors, Prop};
use crate::bdd::{self, Bdd};
use crate::func_expr::FuncExpr;
use crate::liberty::{Cell, Seq};
use crate::netlist::Conn;

/// `PwrSampleDomain`: the clock pin a register's clock walk ends at (`None`: unresolved) and the
/// root drivers of its enables, sorted and unique (by pin).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SampleDomain {
    pub clock: Option<usize>,
    pub enables: Vec<usize>,
}

impl SampleDomain {
    /// `PwrSampleDomain::related`: two registers sample at related edges when they have the same
    /// (resolved) clock and either share an enable or neither has one.
    pub fn related(&self, other: &SampleDomain) -> bool {
        let mut shared = self.enables.is_empty() && other.enables.is_empty();
        for e in &self.enables {
            shared |= other.enables.contains(e);
        }
        self.clock.is_some() && self.clock == other.clock && shared
    }
}

/// `sampledChange`: the probability that a two-state input (`change` changes per period, duty
/// `duty`) differs between two samples when each period holds a sample with probability `p`, in
/// float. A random input changes `2 duty (1 - duty)` times per sample; `u` is how much more often
/// this one changes, so `change / (p + (1 - p) u)`. A SYNCHRONOUS input changes only at the
/// sampled edges, so every change is seen: `min(change / p, 2 min(duty, 1 - duty))` (0 when
/// `p <= 0`). 0 without changes or with a constant duty.
pub fn sampled_change(change: f32, duty: f32, p: f32, synchronous: bool) -> f32 {
    let random_change = 2.0f32 * duty * (1.0f32 - duty);
    if change > 0.0 && random_change > 0.0 {
        if synchronous {
            if p > 0.0 {
                (change / p).min(2.0f32 * duty.min(1.0f32 - duty))
            } else {
                0.0
            }
        } else {
            let u = change / random_change;
            change / (p + (1.0f32 - p) * u)
        }
    } else {
        0.0
    }
}

/// The ports a function names, each once, in first-appearance order (`FuncExpr::ports`; the
/// reference's set is pointer-ordered — the order only matters to the domain cache on a
/// combinational loop).
pub fn func_ports(expr: &FuncExpr) -> Vec<String> {
    fn walk(e: &FuncExpr, out: &mut Vec<String>) {
        match e {
            FuncExpr::Port(p) => {
                if !out.contains(p) {
                    out.push(p.clone());
                }
            }
            FuncExpr::Not(x) => walk(x, out),
            FuncExpr::And(l, r) | FuncExpr::Or(l, r) | FuncExpr::Xor(l, r) => {
                walk(l, out);
                walk(r, out);
            }
            FuncExpr::One | FuncExpr::Zero => {}
        }
    }
    let mut out = Vec::new();
    walk(expr, &mut out);
    out
}

fn parse(t: &Option<String>) -> Option<FuncExpr> {
    t.as_deref().and_then(|t| FuncExpr::parse(t).ok())
}

/// The port a register's clock function names, under at most one negation.
fn clock_port(seq: &Seq) -> Option<String> {
    match parse(&seq.clock)? {
        FuncExpr::Port(p) => Some(p),
        FuncExpr::Not(x) => match *x {
            FuncExpr::Port(p) => Some(p),
            _ => None,
        },
        _ => None,
    }
}

/// `stateInNextState`: the next state names the register's own state.
pub fn state_in_next_state(seq: &Seq) -> bool {
    let Some(data) = parse(&seq.data) else { return false };
    seq.output.as_deref().is_some_and(|p| has_port(&data, p)) || seq.output_inv.as_deref().is_some_and(|p| has_port(&data, p))
}

/// `outputSequential`: the register of `seq_cell` whose state the output `port`'s function names,
/// else the first.
fn output_sequential<'c>(seq_cell: &'c Cell, port: Option<&str>) -> &'c Seq {
    let func = port.and_then(|p| seq_cell.port(p)).and_then(|p| p.function.as_deref()).and_then(|t| FuncExpr::parse(t).ok());
    if let Some(func) = func {
        for seq in &seq_cell.seqs {
            if seq.output.as_deref().is_some_and(|o| has_port(&func, o)) || seq.output_inv.as_deref().is_some_and(|o| has_port(&func, o)) {
                return seq;
            }
        }
    }
    &seq_cell.seqs[0]
}

/// The most root drivers (enables) one domain collects, and the most domains one driver has.
const MAX_ROOTS: usize = 64;
/// The depth the clock and driver walks are cut off at.
const MAX_DEPTH: usize = 1000;

impl<'x, 'g, 'a> Prop<'x, 'g, 'a> {
    /// A pin of instance `i` on `port` (its first vertex).
    fn inst_pin(&self, i: usize, port: &str) -> Option<usize> {
        self.pin_on(i, port).map(|v| self.pin_key[v])
    }

    /// The port is internal to the instance's cell or its test cell (no pin).
    fn inst_internal(&self, i: usize, port: &str) -> bool {
        self.cell_of_inst(i).is_some_and(|c| is_internal_port(c, port) || c.test_cell.as_deref().is_some_and(|t| is_internal_port(t, port)))
    }

    fn is_top_port(&self, pin: usize) -> bool {
        matches!(self.g.vertices[pin].conn, Conn::Port(_))
    }

    /// `regClkPeriod`: the fastest clock of the clock network at the register's clock pin, 0
    /// without one.
    pub(super) fn reg_clk_period(&self, i: usize, seq: &Seq) -> f32 {
        clock_port(seq).and_then(|p| self.inst_pin(i, &p)).and_then(|pin| self.inp.clk_network_period[pin]).unwrap_or(0.0)
    }

    /// `dataPeriod`: the fastest clock launching the data's input pins (`findClk` at each, cached
    /// per pin), at most `period`.
    pub(super) fn data_period(&mut self, i: usize, data: Option<&FuncExpr>, period: f32) -> f32 {
        let mut data_period = period;
        let Some(data) = data else { return data_period };
        for port in func_ports(data) {
            if self.inst_internal(i, &port) {
                continue;
            }
            let Some(pin) = self.inst_pin(i, &port) else { continue };
            let drvr = self.pin_drvr[pin];
            let clk_period = *self.data_clk_period_cache.entry(pin).or_insert_with(|| self.inp.clk_period[drvr].unwrap_or(0.0));
            if clk_period > 0.0 && clk_period < data_period {
                data_period = clk_period;
            }
        }
        data_period
    }

    /// `netDriver`: the pin itself when it drives, else its net's first driver (least pin).
    fn net_driver(&self, pin: usize) -> Option<usize> {
        if self.is_driver(pin) {
            return Some(pin);
        }
        self.g.in_edges[pin].iter().filter(|&&e| matches!(self.g.edges[e].kind, crate::graph::EdgeKind::Wire)).map(|&e| self.pin_key[self.g.edges[e].from]).min()
    }

    /// `combInputs`: the input pins (any input direction, in pin order) of the driver's cell when
    /// it is combinational — no register, not a macro or a clock gate, no sequential test cell.
    /// `None` otherwise (a top port has no cell).
    fn comb_inputs(&self, drvr: usize) -> Option<Vec<usize>> {
        let i = self.inst_of(drvr)?;
        let cell = self.cell_of_inst(i)?;
        let comb = cell.seqs.is_empty() && !cell.is_macro && !cell.is_clock_gate && cell.test_cell.as_deref().is_none_or(|t| t.seqs.is_empty());
        if !comb {
            return None;
        }
        Some(self.pins_of(i).into_iter().filter(|&v| self.port_of(v, cell).is_some_and(|p| is_any_input(p.direction))).collect())
    }

    /// `clockDomain`: walk back from a register's clock pin through clock gates (the root drivers
    /// of each ENABLE join the domain; a test enable does not) and combinational cells with ONE
    /// clock input (the root drivers of their other inputs join), to the clock: a port, or the
    /// output of the first cell with several (or no) clock inputs — a register (divider), a
    /// macro. Cut off at 1000 steps with the clock unresolved.
    fn clock_domain(&self, clk_pin: usize, domain: &mut SampleDomain) {
        let mut pin = Some(clk_pin);
        let mut done = false;
        let mut depth = 0;
        while let Some(p) = pin {
            if done || depth >= MAX_DEPTH {
                break;
            }
            depth += 1;
            let drvr = self.net_driver(p);
            match drvr {
                None => {
                    domain.clock = None;
                    done = true;
                }
                Some(d) if self.is_top_port(d) => {
                    domain.clock = Some(d);
                    done = true;
                }
                Some(d) => {
                    let i = self.inst_of(d).expect("an instance pin");
                    if self.cell_of_inst(i).is_some_and(|c| c.is_clock_gate) {
                        let [enable, clk, _] = self.clock_gate_pins(i);
                        if let Some(enable) = enable {
                            self.root_drivers(self.pin_key[enable], &mut domain.enables);
                        }
                        pin = clk.map(|c| self.pin_key[c]);
                        done = clk.is_none();
                    } else {
                        let inputs = self.comb_inputs(d).unwrap_or_default();
                        let clk_inputs: Vec<usize> = inputs.iter().copied().filter(|&v| self.inp.is_clock[v]).collect();
                        if clk_inputs.len() == 1 {
                            // a clock gated by a combinational cell (and, or, mux)
                            for &input in &inputs {
                                if input != clk_inputs[0] {
                                    self.root_drivers(input, &mut domain.enables);
                                }
                            }
                            pin = Some(clk_inputs[0]);
                        } else {
                            domain.clock = Some(d);
                            done = true;
                        }
                    }
                }
            }
        }
    }

    /// `rootDrivers`: the drivers of `pin` through combinational logic — ports, register and macro
    /// outputs, clock pins — appended while `roots` holds fewer than 64, LAST QUEUED FIRST. A
    /// constant (simulated, or a cell with no inputs: a tie cell) enables nothing and is left
    /// out, so a shared tie does not relate the registers it reaches.
    fn root_drivers(&self, pin: usize, roots: &mut Vec<usize>) {
        let mut pending = vec![self.net_driver(pin)];
        let mut visited: Vec<usize> = Vec::new();
        while roots.len() < MAX_ROOTS {
            let Some(drvr) = pending.pop() else { break };
            let Some(d) = drvr else { continue };
            if visited.contains(&d) {
                continue;
            }
            visited.push(d);
            let mut inputs = Vec::new();
            let mut comb = false;
            if !self.is_top_port(d) && !self.inp.is_clock[d] {
                if let Some(x) = self.comb_inputs(d) {
                    comb = true;
                    inputs = x;
                }
            }
            let constant = self.inp.constant[d].is_some() || (comb && inputs.is_empty());
            if constant {
                continue;
            }
            if inputs.is_empty() {
                roots.push(d);
            } else {
                for input in inputs {
                    pending.push(self.net_driver(input));
                }
            }
        }
    }

    /// `regSampleDomain`: the register's clock domain, with the root drivers of the inputs that
    /// HOLD its state (the support of `!next(IQ=0) & next(IQ=1)`, pins only) — enables sorted
    /// and unique. Cached per register.
    pub(super) fn reg_sample_domain(&mut self, i: usize, seq: &Seq) -> SampleDomain {
        let key = (i, std::ptr::from_ref(seq) as usize);
        if let Some(d) = self.reg_domain_cache.get(&key) {
            return d.clone();
        }
        let mut domain = SampleDomain::default();
        if let Some(clk_pin) = clock_port(seq).and_then(|p| self.inst_pin(i, &p)) {
            self.clock_domain(clk_pin, &mut domain);
        }
        if state_in_next_state(seq) {
            let data = parse(&seq.data).expect("a next state");
            let (mut b, f) = Bdd::of(&data);
            let [s0, s1] = state_next_cofactors(&mut b, f, seq.output.as_deref(), seq.output_inv.as_deref());
            let hold = b.and(bdd::not(s0), s1);
            let support = b.support(hold);
            for (v, port) in b.vars().iter().enumerate() {
                if support[v] && !self.inst_internal(i, port) {
                    if let Some(pin) = self.inst_pin(i, port) {
                        self.root_drivers(pin, &mut domain.enables);
                    }
                }
            }
        }
        domain.enables.sort_unstable();
        domain.enables.dedup();
        self.reg_domain_cache.insert(key, domain.clone());
        domain
    }

    /// `driverSampleDomains`: the sample domains of the registers launching the driver's net
    /// through combinational logic — a register output (or a scan cell's test-cell register) its
    /// register's, a combinational output the union over its inputs in pin order (unique, at most
    /// 64); a port, a clock pin or a macro none. Cut off at depth 1000 (the cut-off not cached);
    /// a combinational loop ends at the empty entry made on entry.
    pub(super) fn driver_sample_domains(&mut self, drvr: Option<usize>, depth: usize) -> Vec<SampleDomain> {
        if depth >= MAX_DEPTH {
            return Vec::new();
        }
        if let Some(d) = self.drvr_domains_cache.get(&drvr) {
            return d.clone();
        }
        self.drvr_domains_cache.insert(drvr, Vec::new());
        let mut domains = Vec::new();
        if let Some(d) = drvr.filter(|&d| !self.is_top_port(d) && !self.inp.is_clock[d]) {
            let i = self.inst_of(d).expect("an instance pin");
            let cell = self.cell_of_inst(i);
            let seq_cell = match cell {
                Some(c) if !c.seqs.is_empty() => Some(c),
                Some(c) => c.test_cell.as_deref().filter(|t| !t.seqs.is_empty()),
                None => None,
            };
            if let Some(seq_cell) = seq_cell {
                let port = self.g.vertices[d].port().map(str::to_string);
                let seq = output_sequential(seq_cell, port.as_deref());
                domains.push(self.reg_sample_domain(i, seq));
            } else {
                for input in self.comb_inputs(d).unwrap_or_default() {
                    let from = self.net_driver(input);
                    for domain in self.driver_sample_domains(from, depth + 1) {
                        if domains.len() < MAX_ROOTS && !domains.contains(&domain) {
                            domains.push(domain);
                        }
                    }
                }
            }
        }
        self.drvr_domains_cache.insert(drvr, domains.clone());
        domains
    }

    /// `dataInSampleDomain`: a register with a related sample domain launches the data (any of
    /// its pins).
    pub(super) fn data_in_sample_domain(&mut self, i: usize, seq: &Seq) -> bool {
        let Some(data) = parse(&seq.data) else { return false };
        let domain = self.reg_sample_domain(i, seq);
        let mut same = false;
        for port in func_ports(&data) {
            if self.inst_internal(i, &port) {
                continue;
            }
            let Some(pin) = self.inst_pin(i, &port) else { continue };
            let from = self.net_driver(pin);
            for launch in self.driver_sample_domains(from, 0) {
                same |= launch.related(&domain);
            }
        }
        same
    }
}
