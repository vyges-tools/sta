// SPDX-License-Identifier: Apache-2.0
//! Switching activity and instance power, in the reference's order.
//!
//! An activity is a transition density (transitions per second) and a duty (the probability the
//! signal is high), with where it came from.
//!
//! A function's activity, at one instance (each rule pinned by a test below):
//! - a function that is one INTERNAL port (a register's `IQ`) takes that register output's
//!   activity as the register pass left it;
//! - otherwise the function's diagram ([`crate::bdd`]) is walked for the duty: at a node over
//!   variable `x` with duty `p`, `duty = duty(else) * (1 - p) + duty(then) * p`: the first product in
//!   double (`1 - p` is double), the second in FLOAT (float times float), their sum in double,
//!   narrowed; then `1 - duty` when the edge is complemented. A node over an internal port
//!   takes `p` from the register output's activity; a node whose port has no pin on the
//!   instance is 0, with no complement;
//! - the density is the change density ([`eval_bdd_change_density`]); with a clock pin or a
//!   missing pin among the ports, the sum, over the function's ports IN NAME ORDER that have a
//!   pin, of the pin's density times the duty of the function's Boolean difference on the port,
//!   each product and the running sum in float.

use std::collections::{BTreeSet, HashMap};

use crate::bdd::{self, Bdd, Edge};
use crate::func_expr::FuncExpr;
use crate::graph::{EdgeKind, Graph};
use crate::liberty::{Cell, Direction, Role};
use crate::netlist::Conn;

mod sample;
pub use sample::{sampled_change, state_in_next_state, SampleDomain};

/// Where an activity came from, in the reference's order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Origin {
    Global,
    Input,
    User,
    Vcd,
    Saif,
    Propagated,
    Clock,
    Constant,
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Activity {
    pub density: f32,
    pub duty: f32,
    pub origin: Origin,
}

/// Below this magnitude a density made by [`Activity::new`] is 0 (deep chains of probabilities).
pub const MIN_DENSITY: f32 = 1e-10;

impl Activity {
    /// Not set: 0, 0, unknown.
    pub const UNKNOWN: Activity = Activity { density: 0.0, duty: 0.0, origin: Origin::Unknown };

    /// An activity as constructed or `set`: a density under [`MIN_DENSITY`] in magnitude is 0.
    /// (Assigning the density alone does not clip.)
    pub fn new(density: f32, duty: f32, origin: Origin) -> Activity {
        let density = if density.abs() < MIN_DENSITY { 0.0 } else { density };
        Activity { density, duty, origin }
    }

    pub fn is_set(&self) -> bool {
        self.origin != Origin::Unknown
    }
}

/// What evaluating a function at one instance reads.
pub trait InstPins {
    /// The cell's port is internal (a register's `IQ`, `IQN`): it has no pin on the instance.
    fn is_internal(&self, port: &str) -> bool;
    /// The activity of the instance's pin on `port` (`findActivity`), or `None` when the
    /// instance has no pin there (an internal port included).
    fn pin_activity(&self, port: &str) -> Option<Activity>;
    /// The register output's activity as the register pass set it (`findSeqActivity`):
    /// [`Activity::UNKNOWN`] when none.
    fn seq_activity(&self, port: &str) -> Activity;
    /// What the change density reads of the instance's pin on `port`: `None` when the instance
    /// has no pin there; else whether it is a clock pin (`ClkNetwork::isClock`) and its
    /// `launchClkPeriod`.
    fn pin_launch(&self, port: &str) -> Option<(bool, f32)>;
    /// `clockMinPeriod` (0 without clocks), then the time unit.
    fn periods(&self) -> (f32, f32);
    /// `Power::whenBdd`'s `canSubstitute`: the function a power group's `when` reads in place of
    /// the instance's output `port` — `None` unless the port is an output (not tristate, not
    /// bidirect) with a function that names neither itself nor an internal (state) port, and its
    /// pin is not held constant.
    fn substitutable_function(&self, _port: &str) -> Option<FuncExpr> {
        None
    }
    /// `LibertyCell::portBitCount`: bounds the substitution passes.
    fn port_bit_count(&self) -> usize {
        0
    }
}

/// `Power::whenBdd` (OpenSTA `9b2492c` / `618fc25` / `99ef3ac` / `69f3312`, in the b6cfa691 pin):
/// a power group's `when` with each output the instance can substitute
/// ([`InstPins::substitutable_function`]) replaced by its function, pass after pass until nothing
/// changes (a function may name another output), at most `port_bit_count + 1` passes. In a pass
/// the manager's variables are taken in port NAME order, each one the `when` depends on (as the
/// pass began) composed with its function's diagram, made in the same manager (its new ports
/// numbered after the others). A sequential output (`Q = IQ`) keeps its pin's activity.
pub fn when_bdd(b: &mut Bdd, when: &FuncExpr, pins: &impl InstPins) -> Edge {
    let mut f = b.add(when);
    let mut can: HashMap<String, Option<FuncExpr>> = HashMap::new();
    let mut passes = pins.port_bit_count() + 1;
    let mut changed = true;
    while changed && passes > 0 {
        changed = false;
        passes -= 1;
        let mut vars: Vec<(String, u32)> = b.vars().iter().enumerate().map(|(k, p)| (p.clone(), k as u32)).collect();
        vars.sort_by(|x, y| x.0.as_bytes().cmp(y.0.as_bytes()));
        let support = b.support(f);
        for (port, v) in vars {
            if !support[v as usize] {
                continue;
            }
            let Some(func) = can.entry(port.clone()).or_insert_with(|| pins.substitutable_function(&port)).clone() else { continue };
            let g = b.add(&func);
            let composed = b.compose(f, v, g);
            if composed != f {
                changed = true;
            }
            f = composed;
        }
    }
    f
}

/// `Power::whenDuty`: the probability of a `when` with the instance's outputs substituted
/// ([`when_bdd`]), in a manager of its own.
pub fn when_duty(when: &FuncExpr, pins: &impl InstPins) -> f32 {
    let mut b = Bdd::default();
    let f = when_bdd(&mut b, when, pins);
    eval_bdd_duty(&b, f, pins)
}

/// `evalActivity`: the activity a function gives at one instance.
pub fn eval_activity(expr: &FuncExpr, pins: &impl InstPins) -> Activity {
    if let FuncExpr::Port(p) = expr {
        if pins.is_internal(p) {
            return pins.seq_activity(p);
        }
    }
    let (mut b, f) = Bdd::of(expr);
    let duty = eval_bdd_duty(&b, f, pins);
    let density = eval_bdd_activity(&mut b, f, pins);
    Activity::new(density, duty, Origin::Propagated)
}

/// `evalDiffDuty`: the duty of the function's Boolean difference on `port` — the probability the
/// function is sensitive to it — and, with a `when`, while the `when` holds (upstream OpenSTA
/// cc9027d: the difference AND the `when`, its new ports numbered after the function's; the
/// `when` with the instance's outputs substituted, [`when_bdd`]).
pub fn eval_diff_duty(expr: &FuncExpr, port: &str, when: Option<&FuncExpr>, pins: &impl InstPins) -> f32 {
    let (mut b, f) = Bdd::of(expr);
    let Some(v) = b.var_index(port) else {
        // The port is not in the function: the reference asks the diagram for a variable it
        // never made. Not reached by a function that names the port.
        return 0.0;
    };
    let mut diff = b.boolean_diff(f, v);
    if let Some(when) = when {
        let w = when_bdd(&mut b, when, pins);
        diff = b.and(diff, w);
    }
    eval_bdd_duty(&b, diff, pins)
}

/// `evalBddDuty`: the probability the diagram's function is 1.
pub fn eval_bdd_duty(b: &Bdd, e: Edge, pins: &impl InstPins) -> f32 {
    if b.is_constant(e) {
        return if e == bdd::ONE { 1.0 } else { 0.0 };
    }
    let duty0 = eval_bdd_duty(b, b.else_child(e), pins);
    let duty1 = eval_bdd_duty(b, b.then_child(e), pins);
    let port = &b.vars()[b.var(e) as usize];
    // an internal port's node is expanded like any other (upstream OpenSTA cc9027d: it was its
    // duty alone, cofactors and complement ignored)
    let var_duty = if pins.is_internal(port) {
        pins.seq_activity(port).duty
    } else {
        match pins.pin_activity(port) {
            Some(a) => a.duty,
            None => return 0.0,
        }
    };
    let p = f64::from(var_duty);
    let duty = (f64::from(duty0) * (1.0 - p) + f64::from(duty1 * var_duty)) as f32;
    if bdd::is_complement(e) {
        (1.0 - f64::from(duty)) as f32
    } else {
        duty
    }
}

/// `evalBddActivity`: the function's change density ([`eval_bdd_change_density`]); when that does
/// not apply, its transition density summed over its ports in name order.
pub fn eval_bdd_activity(b: &mut Bdd, f: Edge, pins: &impl InstPins) -> f32 {
    if let Some(density) = eval_bdd_change_density(b, f, pins) {
        return density;
    }
    let mut ports: Vec<(String, u32)> = b.vars().iter().enumerate().map(|(i, p)| (p.clone(), i as u32)).collect();
    ports.sort();
    let mut density = 0.0f32;
    for (port, v) in ports {
        let Some(a) = pins.pin_activity(&port) else { continue };
        let diff = b.boolean_diff(f, v);
        let diff_duty = eval_bdd_duty(b, diff, pins);
        density += a.density * diff_duty;
    }
    density
}

/// `evalBddChangeDensity`: the probability that the function's value differs between two
/// consecutive samples, per sample period, each input an independent two-state process. Summing
/// each input's density weighted by its sensitizing probability counts simultaneous input
/// changes as separate output changes; this does not.
///
/// - `None` (the sum applies) when a non-internal port has no pin on the instance or its pin is
///   a clock pin;
/// - the sample period is the least positive `launchClkPeriod` of the non-internal ports' pins,
///   else the fastest clock's period, else the time unit;
/// - each variable's transition probabilities, in float: duty `p` clamped to [0, 1], half the
///   change `h = min(density * period, 2 * min(p, 1 - p)) / 2`, so `P(0->0) = 1 - p - h`,
///   `P(0->1) = P(1->0) = h`, `P(1->1) = p - h`;
/// - the change probability of a (previous, current) diagram pair: two constants are 0 when
///   equal, else 1; otherwise on the topmost variable of the two, the sum over previous then
///   current value (0 then 1) of the probability times the pair's cofactors' change probability,
///   in float; a variable without probabilities is 0;
/// - the density is the function against itself, over the period, in float.
pub fn eval_bdd_change_density(b: &Bdd, f: Edge, pins: &impl InstPins) -> Option<f32> {
    let (probs, period) = eval_bdd_change_probs(b, &[(f, f)], 0.0, pins)?;
    Some(probs[0] / period)
}

/// `evalBddChangeProbs` (OpenSTA `97072f9b`): per `(from, to)` pair, the probability that `from`
/// in the previous period and `to` in the current one differ, with the variables' transition
/// probabilities over one sampling period — `sample_period` when positive, else the period
/// [`eval_bdd_change_density`] takes — and that period. `None` as there.
pub fn eval_bdd_change_probs(b: &Bdd, pairs: &[(Edge, Edge)], sample_period: f32, pins: &impl InstPins) -> Option<(Vec<f32>, f32)> {
    let mut period = f32::INFINITY;
    let mut var_activities = Vec::new();
    for (v, port) in b.vars().iter().enumerate() {
        let activity = if pins.is_internal(port) {
            pins.seq_activity(port)
        } else {
            let (is_clock, pin_period) = pins.pin_launch(port)?;
            if is_clock {
                return None;
            }
            if pin_period > 0.0 && pin_period < period {
                period = pin_period;
            }
            pins.pin_activity(port)?
        };
        var_activities.push((v as u32, activity));
    }
    let (min_period, time_unit) = pins.periods();
    if sample_period > 0.0 {
        period = sample_period;
    }
    if period == f32::INFINITY {
        period = min_period;
    }
    if period == 0.0 {
        period = time_unit;
    }
    let mut probs: HashMap<u32, [[f32; 2]; 2]> = HashMap::new();
    for (v, a) in var_activities {
        let duty = a.duty.clamp(0.0, 1.0);
        let (x, y) = (a.density * period, 2.0 * duty.min(1.0 - duty));
        let half = (if y < x { y } else { x }) / 2.0;
        probs.insert(v, [[1.0 - duty - half, half], [half, duty - half]]);
    }
    let mut cache = HashMap::new();
    Some((pairs.iter().map(|&(from, to)| change_prob(b, from, to, &probs, &mut cache)).collect(), period))
}

/// The cofactor of `e` on `v` when `v` is its top variable (the edge's complement carried to the
/// child), else `e`.
fn top_cofactor(b: &Bdd, e: Edge, v: u32, value: bool) -> Edge {
    if b.is_constant(e) || b.var(e) != v {
        return e;
    }
    let child = if value { b.then_child(e) } else { b.else_child(e) };
    if bdd::is_complement(e) {
        bdd::not(child)
    } else {
        child
    }
}

fn change_prob(b: &Bdd, from: Edge, to: Edge, probs: &HashMap<u32, [[f32; 2]; 2]>, cache: &mut HashMap<(Edge, Edge), f32>) -> f32 {
    if b.is_constant(from) && b.is_constant(to) {
        return if from == to { 0.0 } else { 1.0 };
    }
    if let Some(&p) = cache.get(&(from, to)) {
        return p;
    }
    // the variable is its level; the constant's is the largest
    let v = if b.var(from) <= b.var(to) { b.var(from) } else { b.var(to) };
    let Some(pr) = probs.get(&v) else { return 0.0 };
    let mut prob = 0.0f32;
    for prev in [false, true] {
        for curr in [false, true] {
            prob += pr[usize::from(prev)][usize::from(curr)] * change_prob(b, top_cofactor(b, from, v, prev), top_cofactor(b, to, v, curr), probs, cache);
        }
    }
    cache.insert((from, to), prob);
    prob
}

/// `evalRegOutputActivity`'s density (OpenSTA `97072f9b`, the clock gated register sampling of
/// the b6cfa691 pin): the data is a two-state process at its own period `data_period`, sampled at
/// the register's active edges (`clk_density / 2`), each data period holding one with probability
/// `p = active_edges × data_period`. Its changes per data period are
/// `min(in_density × data_period, 2 min(duty, 1 - duty))`, the duty clamped to [0, 1], and the
/// output changes `active_edges × sampled_change(change, duty, p, same_domain)` times — every
/// change seen when a register of a related sample domain launches the data, else a pair of
/// changes between two samples unseen. All in float. (Before: `min(in_density,
/// min(duty, 1 - duty) × clk_density)`.)
pub fn reg_output_density(in_density: f32, in_duty: f32, clk_density: f32, data_period: f32, same_domain: bool) -> f32 {
    let duty = in_duty.clamp(0.0, 1.0);
    let active_edges = clk_density / 2.0f32;
    let change = (in_density * data_period).min(2.0f32 * duty.min(1.0f32 - duty));
    let p = active_edges * data_period;
    active_edges * sampled_change(change, duty, p, same_domain)
}

/// `evalRegOutputActivity`'s period: the register's clock-network period; when it is unknown, or
/// the active edges (`clk_density / 2`) come faster than it allows (a gated clock cannot), one
/// over the active edges (0 without any).
pub fn reg_sample_period(reg_clk_period: f32, clk_density: f32) -> f32 {
    let active_edges = clk_density / 2.0f32;
    if reg_clk_period <= 0.0 || active_edges * reg_clk_period > 1.0 {
        if active_edges > 0.0 {
            1.0f32 / active_edges
        } else {
            0.0
        }
    } else {
        reg_clk_period
    }
}

/// `stateNextCofactors`: the next state's diagram with the state 0 then 1 (`IQ = value`,
/// `IQN = !value`, each port the diagram has a variable for).
fn state_next_cofactors(b: &mut Bdd, f: Edge, iq: Option<&str>, iqn: Option<&str>) -> [Edge; 2] {
    let mut out = [f; 2];
    for value in [false, true] {
        let mut node = f;
        for (port, port_value) in [(iq, value), (iqn, !value)] {
            if let Some(v) = port.and_then(|p| b.var_index(p)) {
                node = b.restrict(node, v, port_value);
            }
        }
        out[usize::from(value)] = node;
    }
    out
}

/// What a register's hold solution samples with (`evalRegHoldActivity`'s arguments): the clock's
/// density, the register's sampling period, the data's period, and whether the data is launched
/// in a related sample domain.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct RegSampling {
    pub clk_density: f32,
    pub period: f32,
    pub data_period: f32,
    pub same_domain: bool,
}

/// `evalRegHoldActivity`: a register whose next state names its own state (`IQ`, `IQN`) — an
/// enable flop, `(D&DE) | (IQ&!DE)` — as a two-state process (upstream OpenSTA cc9027d). Each
/// active edge sets the state with `u = P(next | IQ=0, IQN=1)` and clears it with
/// `v = 1 - P(next | IQ=1, IQN=0)` (each the duty of the next state's diagram with the state
/// variables it names restricted, in float). The duty is `u / (u + v)`. The density is the
/// sampled load density ([`eval_reg_load_density`], OpenSTA `97072f9b`) when it can be
/// evaluated, else lowered, never raised, to `u v / (u + v) × clock density`; with `u + v = 0`
/// the state never changes: duty 1/2, density 0. `None` when the next state does not name the
/// state.
pub fn eval_reg_hold_activity(data: &FuncExpr, iq: Option<&str>, iqn: Option<&str>, s: &RegSampling, density: f32, pins: &impl InstPins) -> Option<(f32, f32)> {
    if !(iq.is_some_and(|p| has_port(data, p)) || iqn.is_some_and(|p| has_port(data, p))) {
        return None;
    }
    let (mut b, f) = Bdd::of(data);
    let state_next = state_next_cofactors(&mut b, f, iq, iqn);
    let mut state_duty = [0.0f32; 2];
    for value in [false, true] {
        state_duty[usize::from(value)] = eval_bdd_duty(&b, state_next[usize::from(value)], pins);
    }
    let set = state_duty[0];
    let clear = (1.0 - f64::from(state_duty[1])) as f32;
    let sampled_density = eval_reg_load_density(&mut b, state_next, s, pins);
    if set + clear > 0.0 {
        let density = if sampled_density >= 0.0 {
            sampled_density
        } else {
            let hold = set * clear / (set + clear) * s.clk_density;
            if hold < density {
                hold
            } else {
                density
            }
        };
        Some((density, set / (set + clear)))
    } else {
        Some((0.0, 0.5))
    }
}

/// `evalRegLoadDensity` (OpenSTA `97072f9b`): the next state TOGGLES the state
/// (`next(0) & !next(1)`), LOADS data (`next(0) == next(1)`, the data `next(0) & next(1)`) or
/// holds it. The loaded data is a two-state input sampled at the load edges: from the change
/// probabilities of the pairs (data, data), (data, load), (load, data), (load, load) over the
/// data's period, its changes between two periods that both load are
/// `P(data changes) - the periods loading only one with data 1`, per period loading both
/// (`p_load - P(load changes) / 2`) — clamped to `2 min(duty, 1 - duty)`, or `2 duty (1 - duty)`
/// when consecutive loads are rarer than 1e-3 of the loads — at the duty `p_data / p_load`;
/// sampled ([`sampled_change`]) with `p = min(active_edges × data_period × p_load, 1)`. A load
/// changes the state when the data differs, or when it does not and the state toggled an odd
/// number of times since (`p_toggle / (p_load + 2 p_toggle)`). The density is
/// `active_edges × (p_toggle + p_load × load_change)`, in float. -1 when the register has no
/// sampling period or the change probabilities cannot be evaluated (a clock or missing pin).
pub fn eval_reg_load_density(b: &mut Bdd, state_next: [Edge; 2], s: &RegSampling, pins: &impl InstPins) -> f32 {
    let toggle = b.and(state_next[0], bdd::not(state_next[1]));
    let load_xor = b.xor(state_next[0], state_next[1]);
    let load = bdd::not(load_xor);
    let load_data = b.and(state_next[0], state_next[1]);
    let p_toggle = eval_bdd_duty(b, toggle, pins);
    let p_load = eval_bdd_duty(b, load, pins);
    let p_data = eval_bdd_duty(b, load_data, pins);
    if s.period <= 0.0 {
        return -1.0;
    }
    let Some((probs, _)) = eval_bdd_change_probs(b, &[(load_data, load_data), (load_data, load), (load, load_data), (load, load)], s.data_period, pins) else {
        return -1.0;
    };
    let data_only_prev = (p_data - p_load + probs[1]) / 2.0f32;
    let data_only_curr = (p_data - p_load + probs[2]) / 2.0f32;
    let data_change = probs[0] - data_only_prev - data_only_curr;
    let load_both = p_load - probs[3] / 2.0f32;
    let data_duty = if p_load > 0.0 { (p_data / p_load).clamp(0.0, 1.0) } else { 0.0 };
    let max_change = 2.0f32 * data_duty.min(1.0f32 - data_duty);
    let change = if load_both > 1e-3f32 * p_load { (data_change / load_both).clamp(0.0, max_change) } else { 2.0f32 * data_duty * (1.0f32 - data_duty) };
    let active_edges = s.clk_density / 2.0f32;
    let p = (active_edges * s.data_period * p_load).min(1.0f32);
    let sampled = sampled_change(change, data_duty, p, s.same_domain);
    let odd_toggles = if p_load + p_toggle > 0.0 { p_toggle / (p_load + 2.0f32 * p_toggle) } else { 0.0 };
    let load_change = (1.0f32 - odd_toggles) * sampled + odd_toggles * (1.0f32 - sampled);
    active_edges * (p_toggle + p_load * load_change)
}

/// A register output pin is queued after its state is set when its function names the state
/// (`IQ` or `IQN`) anywhere, as `!IQ` does (upstream OpenSTA cc9027d `hasPort`; before, only a
/// function that is the state port alone).
fn reads_state(func: &FuncExpr, seq: &crate::liberty::Seq) -> bool {
    seq.output.as_deref().is_some_and(|o| has_port(func, o)) || seq.output_inv.as_deref().is_some_and(|o| has_port(func, o))
}

/// A pin the simulation holds constant does not switch: density 0, duty its value, origin
/// constant (upstream OpenSTA cc9027d, before any activity set on it or its clock's).
pub fn constant_activity(value: Option<bool>) -> Option<Activity> {
    value.map(|one| Activity::new(0.0, if one { 1.0 } else { 0.0 }, Origin::Constant))
}

/// A clock gate's gated clock: the clock's density times the probability the gate is on — the
/// enable is latched, so only clock edges make gated clock edges (upstream OpenSTA cc9027d) — at
/// the product of the clock's duty and that probability. The gate is on when the enable OR a test
/// enable is 1, taken as independent: `1 - (1 - p_enable)(1 - p_test)`, the enable's duty clamped
/// to [0, 1] (OpenSTA `58b6e7a` / `3c86125`, in the b6cfa691 pin), in float; `p_test` from
/// [`clock_gate_test_duty`].
pub fn gated_clock_activity(clk: Activity, enable: Activity, p_test: f32) -> Activity {
    let p_enable = 1.0f32 - (1.0f32 - enable.duty.clamp(0.0, 1.0)) * (1.0f32 - p_test);
    Activity::new(clk.density * p_enable, clk.duty * p_enable, Origin::Propagated)
}

/// `Power::clockGateTestDuty`: the probability that any of a clock gate's test enables is 1, the
/// enables independent — `1 - Π(1 - duty)` over the test pins (duties clamped to [0, 1]) in pin
/// order, `duties[k]` `None` for a test pin that does not count (no driver on its net and no
/// simulation value: left floating, as `Sim::clockGateOutValue` ignores it). 0 with none.
pub fn clock_gate_test_duty(duties: &[Option<f32>]) -> f32 {
    let mut p_off = 1.0f32;
    for d in duties.iter().flatten() {
        p_off *= 1.0f32 - d.clamp(0.0, 1.0);
    }
    1.0f32 - p_off
}

/// `maxPropagatedDensity`: a propagated activity on a driver pin is at most one transition per
/// launching clock period, two on a clock pin (float). Loads copy their driver's. With no
/// launching clock the period is ONE TIME UNIT (`time_unit`, the library's, in seconds: the
/// sampling period of the change density and of the default input activity) — OpenSTA `4a7cdc0`
/// in the b6cfa691 pin; before it, no bound.
pub fn max_propagated_density(launch_period: f32, is_clock: bool, time_unit: f32) -> f32 {
    let period = if launch_period <= 0.0 { time_unit } else { launch_period };
    let transitions_per_period: f32 = if is_clock { 2.0 } else { 1.0 };
    transitions_per_period / period
}

/// `Power::getAvgRfSlew` for one pin: the mean of its rise and fall slews at the power scene's MAX
/// (`getSlew`: an ideal clock pin's ideal clock slew instead, `ideal_clock_slew` `[rise, fall]`),
/// the sum in float, halved in double, narrowed.
pub fn avg_rf_slew(slew: &[[f32; 2]; 2], ideal_clock_slew: Option<[f32; 2]>) -> f32 {
    use crate::liberty::{FALL, MAX, RISE};
    let [rise, fall] = ideal_clock_slew.unwrap_or([slew[RISE][MAX], slew[FALL][MAX]]);
    (f64::from(rise + fall) / 2.0) as f32
}

/// The warning the reference logs once (per power object) when the propagation limited some
/// driver's activity to 1/slew, naming the LAST pin limited (OpenSTA `9940386`, STA-2403).
pub fn slew_limit_warning(pin: &str) -> String {
    format!("[WARNING STA-2403] propagated activity limited to 1/slew on some pins, e.g. {pin}.")
}

/// A clock's activity (`findActivity` on a clock pin): two transitions per period, at the duty
/// of its waveform's first edges, `(fall - rise) / period`, in float.
pub fn clock_activity(period: f32, rise: f32, fall: f32) -> Activity {
    Activity::new((2.0 / f64::from(period)) as f32, (fall - rise) / period, Origin::Clock)
}

/// The default input activity: a tenth of a transition per fastest clock period (`0.1 /
/// min_period`, in double, narrowed), duty 0.5; with no clock, the period is the time unit.
pub fn input_activity(min_period: f32, time_unit: f32) -> Activity {
    let min_period = if min_period == 0.0 { time_unit } else { min_period };
    Activity::new((0.1 / f64::from(min_period)) as f32, 0.5, Origin::Input)
}

/// `percentChange`: |value - prev| / prev in float; from 0, 0 to 0 is no change and anything
/// else is all change.
pub fn percent_change(value: f32, prev: f32) -> f32 {
    if prev == 0.0 {
        if value == 0.0 {
            0.0
        } else {
            1.0
        }
    } else {
        (value - prev).abs() / prev
    }
}

/// The propagation stops revisiting a pin whose density and duty moved by at most this (and
/// whose origin did not change).
pub const CHANGE_TOLERANCE: f32 = 0.01;
/// The register passes after the first propagation.
pub const MAX_ACTIVITY_PASSES: usize = 50;

/// The warning when the register passes do not settle (upstream OpenSTA cc9027d), as the
/// reference logs it.
pub const NOT_CONVERGED: &str = "[WARNING STA-2402] power activity propagation through registers did not converge after 50 passes.";

/// What the propagation reads besides the graph, per vertex.
pub struct ActivityInputs<'x> {
    /// `Levelize` levels (any order-equivalent numbering).
    pub level: &'x [i32],
    /// A clock is defined at the pin (`isLeafPinClock`): not seeded.
    pub clock_source: &'x [bool],
    /// `ClkNetwork::isClock`.
    pub is_clock: &'x [bool],
    /// The activity of the fastest clock among the pin's arrivals (`findClk`), for a clock pin.
    pub clock: &'x [Option<Activity>],
    /// `getAvgRfSlew` of the vertex's pin in the power scene ([`avg_rf_slew`]): the 1/slew bound
    /// on a propagated driver's density.
    pub avg_rf_slew: &'x [f32],
    /// The period of the fastest clock among the vertex's arrivals (`findClk`), any pin; `None`
    /// without one.
    pub clk_period: &'x [Option<f32>],
    /// The period of the fastest clock whose NETWORK holds the vertex (`ClkNetwork::clocks`, see
    /// [`crate::search::clock_network_periods`]); `None` off every clock network. A register's
    /// sampling period reads it at its clock pin (`regClkPeriod`).
    pub clk_network_period: &'x [Option<f32>],
    /// Per vertex, the value the logic simulation holds it at (`Sim::simValue`), if constant.
    pub constant: &'x [Option<bool>],
    /// The SDC's fastest clock period (0 without clocks) and the time unit.
    pub min_period: f32,
    pub time_unit: f32,
}

/// The activities the propagation settled on, and its trace.
#[derive(Debug, Default, Clone)]
pub struct Activities {
    /// Per vertex, the activity set on it (`None`: never set).
    pub pin: Vec<Option<Activity>>,
    /// Per (instance, register output port), as the register passes set it.
    pub seq: HashMap<(usize, String), Activity>,
    /// The register passes run after the first propagation.
    pub passes: usize,
    /// Registers still changed after the last pass allowed ([`MAX_ACTIVITY_PASSES`]): the
    /// reference warns once (`STA-2402`, [`NOT_CONVERGED`]).
    pub not_converged: bool,
    /// The last driver whose propagated density was limited to 1/slew: the reference warns once
    /// naming it ([`slew_limit_warning`]).
    pub slew_limited_pin: Option<usize>,
    pub trace: Vec<String>,
}

/// A vertex name as the reference's path names print it: each escaping backslash dropped
/// (`a\/b\[1\]` prints `a/b[1]`; an escaped backslash prints one backslash). Constraints name
/// pins this way (`get_pins {a.b[0]/IN}` is the pin `a\.b\[0\]/IN`).
pub fn path_name(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    let mut it = name.chars();
    while let Some(c) = it.next() {
        match c {
            '\\' => out.extend(it.next()),
            c => out.push(c),
        }
    }
    out
}

fn bits(v: f32) -> String {
    format!("{:08x}", v.to_bits())
}

/// The level-ordered queue the propagation visits through (`BfsFwdIterator`): one stack per
/// level, so a level's vertices are visited LAST ENQUEUED FIRST; levels in increasing order.
struct Bfs {
    queue: Vec<Vec<usize>>,
    in_queue: Vec<bool>,
    first: i64,
    last: i64,
}

impl Bfs {
    fn new(n: usize, max_level: i32) -> Bfs {
        Bfs { queue: vec![Vec::new(); max_level as usize + 1], in_queue: vec![false; n], first: i64::from(max_level), last: 0 }
    }

    fn enqueue(&mut self, v: usize, level: i32) {
        if !self.in_queue[v] {
            self.in_queue[v] = true;
            self.queue[level as usize].push(v);
            let level = i64::from(level);
            if self.last < level {
                self.last = level;
            }
            if level < self.first {
                self.first = level;
            }
        }
    }
}

struct Prop<'x, 'g, 'a> {
    g: &'g Graph<'a>,
    inp: &'x ActivityInputs<'x>,
    /// Per instance, its pins' vertices in pin order.
    inst_pins: Vec<Vec<usize>>,
    /// Per vertex, its pin's first vertex: an activity is the PIN's (`activity_map_` is keyed by
    /// pin), so a bidirect pin's load and driver vertices share the first's.
    pin_key: Vec<usize>,
    /// Per vertex, its pin's driver vertex (`pinDrvrVertex`: a bidirect pin's second).
    pin_drvr: Vec<usize>,
    /// Whether the vertex is one of a bidirect pin's two.
    bidir: Vec<bool>,
    funcs: HashMap<String, Option<FuncExpr>>,
    act: Activities,
    bfs: Bfs,
    visited_regs: BTreeSet<usize>,
    max_change: f32,
    max_change_pin: Option<usize>,
    /// `reg_domain_cache_`, `drvr_domains_cache_`, `data_clk_period_cache_`: the sample domains
    /// ([`sample`]) for one propagation.
    reg_domain_cache: HashMap<(usize, usize), SampleDomain>,
    drvr_domains_cache: HashMap<Option<usize>, Vec<SampleDomain>>,
    data_clk_period_cache: HashMap<usize, f32>,
}

/// `ensureActivities`: seed the roots, propagate through the combinational logic, then pass
/// through the registers until none of their inputs changes (at most [`MAX_ACTIVITY_PASSES`]).
pub fn ensure_activities(g: &Graph<'_>, inp: &ActivityInputs<'_>) -> Result<Activities, String> {
    let mut p = Prop::new(g, inp)?;
    let input = input_activity(inp.min_period, inp.time_unit);
    p.act.trace.push(format!("VYG-INPUT dens {}", bits(input.density)));
    p.seed_activities(input);
    p.seed_func_less_output_activities(input);
    p.visit_all();
    let mut regs = std::mem::take(&mut p.visited_regs);
    let mut pass = 1;
    while !regs.is_empty() && pass <= MAX_ACTIVITY_PASSES {
        p.max_change = 0.0;
        p.max_change_pin = None;
        for &reg in &regs {
            p.seed_reg_output_activities(reg);
        }
        p.visit_all();
        regs = std::mem::take(&mut p.visited_regs);
        p.act.trace.push(format!("Pass {pass} change {}", bits(p.max_change)));
        pass += 1;
    }
    p.act.passes = pass - 1;
    p.act.not_converged = !regs.is_empty();
    // a bidirect pin's driver vertex reads the pin's activity
    for v in 0..p.act.pin.len() {
        p.act.pin[v] = p.act.pin[p.pin_key[v]];
    }
    Ok(p.act)
}

impl<'x, 'g, 'a> Prop<'x, 'g, 'a> {
    fn new(g: &'g Graph<'a>, inp: &'x ActivityInputs<'x>) -> Result<Prop<'x, 'g, 'a>, String> {
        let n = g.vertices.len();
        let mut inst_pins = vec![Vec::new(); g.netlist.insts.len()];
        for (v, vx) in g.vertices.iter().enumerate() {
            if let Conn::Inst(i, _) = vx.conn {
                inst_pins[i].push(v);
            }
        }
        let (mut pin_key, mut pin_drvr, mut bidir): (Vec<usize>, Vec<usize>, Vec<bool>) = ((0..n).collect(), (0..n).collect(), vec![false; n]);
        for v in 1..n {
            let (a, b) = (&g.vertices[v - 1], &g.vertices[v]);
            if a.conn == b.conn {
                pin_key[v] = v - 1;
                pin_drvr[v - 1] = v;
                bidir[v - 1] = true;
                bidir[v] = true;
            }
        }
        let max_level = inp.level.iter().copied().max().unwrap_or(0);
        Ok(Prop {
            g,
            inp,
            inst_pins,
            pin_key,
            pin_drvr,
            bidir,
            funcs: HashMap::new(),
            act: Activities { pin: vec![None; n], ..Activities::default() },
            bfs: Bfs::new(n, max_level),
            visited_regs: BTreeSet::new(),
            max_change: 0.0,
            max_change_pin: None,
            reg_domain_cache: HashMap::new(),
            drvr_domains_cache: HashMap::new(),
            data_clk_period_cache: HashMap::new(),
        })
    }

    fn cell_of_inst(&self, i: usize) -> Option<&'a Cell> {
        let cell = &self.g.netlist.insts[i].1;
        self.g.libs.iter().find_map(|l| l.cells.get(cell))
    }

    fn inst_of(&self, v: usize) -> Option<usize> {
        match self.g.vertices[v].conn {
            Conn::Inst(i, _) => Some(i),
            Conn::Port(_) => None,
        }
    }

    /// `Network::isLoad`: an instance input, or a top OUTPUT port — or a bidirect pin or port,
    /// whichever of its vertices (the PIN's direction decides).
    fn is_load(&self, v: usize) -> bool {
        !self.g.vertices[v].is_driver || self.bidir[v]
    }

    /// `Network::isDriver`: an instance output, or a top INPUT port, or a bidirect pin or port.
    fn is_driver(&self, v: usize) -> bool {
        self.g.vertices[v].is_driver || self.bidir[v]
    }

    /// `Vertex::to_string`: the pin's path name, and for a bidirect pin's vertex ` load` or
    /// ` driver`.
    fn label(&self, v: usize) -> String {
        let name = path_name(&self.g.vname(v));
        match (self.bidir[v], self.g.vertices[v].is_driver) {
            (true, true) => format!("{name} driver"),
            (true, false) => format!("{name} load"),
            _ => name,
        }
    }

    /// The liberty function of a port of `cell` (parsed once per cell and port).
    fn func(&mut self, cell: &Cell, port: &str) -> Option<FuncExpr> {
        let key = format!("{}\u{0}{port}", cell.name);
        if let Some(f) = self.funcs.get(&key) {
            return f.clone();
        }
        let f = cell.ports.iter().find(|p| p.name == port).and_then(|p| p.function.as_deref()).and_then(|t| FuncExpr::parse(t).ok());
        self.funcs.insert(key, f.clone());
        f
    }

    /// `ActivitySrchPred::searchThru`: every edge but timing checks, clock-to-Q and latch D->Q.
    fn search_thru(&self, e: usize) -> bool {
        match self.g.edges[e].kind {
            EdgeKind::Wire => true,
            EdgeKind::Free => false,
            EdgeKind::Gate { set } => !self.g.is_check(e) && !matches!(self.g.arc_set(e, set).role, Role::RegClkToQ | Role::LatchDtoQ) && !self.g.bidirect_inst_paths.contains(&e),
        }
    }

    /// `enqueueAdjacentVertices`: the vertex's fanout through searched edges, NEWEST edge first.
    fn enqueue_adjacent(&mut self, v: usize) {
        for &e in self.g.out_edges[v].iter().rev() {
            if self.search_thru(e) {
                let to = self.g.edges[e].to;
                self.bfs.enqueue(to, self.inp.level[to]);
            }
        }
    }

    /// `seedActivities`: each root in vertex order that is not a clock's pin gets the input
    /// activity, and its fanout is queued.
    fn seed_activities(&mut self, input: Activity) {
        for v in 0..self.g.vertices.len() {
            if !self.is_root(v) || self.inp.clock_source[v] {
                continue;
            }
            self.act.trace.push(format!("seed {}", self.label(v)));
            self.act.pin[self.pin_key[v]] = Some(input);
            // the fanout of the pin's DRIVER vertex
            self.enqueue_adjacent(self.pin_drvr[v]);
        }
    }

    /// `seedFuncLessOutputActivities` (upstream OpenSTA cc9027d): the propagation never sets an
    /// output with no function on a cell with no register, test cell or clock gate (a memory, a
    /// macro), so each such output that is not a clock pin is seeded like a root, in instance
    /// then pin order, and its fanout is queued.
    fn seed_func_less_output_activities(&mut self, input: Activity) {
        for i in 0..self.g.netlist.insts.len() {
            let Some(cell) = self.cell_of_inst(i) else { continue };
            if !cell.seqs.is_empty() || cell.test_cell.is_some() || cell.is_clock_gate {
                continue;
            }
            for v in self.inst_pins[i].clone() {
                // a bidirect pin's driver vertex is the same pin
                if self.pin_key[v] != v {
                    continue;
                }
                let Some(port) = self.g.vertices[v].port() else { continue };
                let Some(p) = cell.ports.iter().find(|p| p.name == port) else { continue };
                if is_any_output(p.direction) && p.function.is_none() && !self.inp.is_clock[v] {
                    self.act.pin[v] = Some(input);
                    self.enqueue_adjacent(self.pin_drvr[v]);
                }
            }
        }
    }

    /// `Levelize::isRoot`: no in-edge it levels through (timing checks, latch D->Q, the disabled
    /// set/clear arcs and the bidirect instance and port paths do not count).
    fn is_root(&self, v: usize) -> bool {
        !self.g.in_edges[v].iter().any(|&e| match self.g.edges[e].kind {
            EdgeKind::Wire => !self.g.bidirect_port_paths.contains(&e),
            EdgeKind::Free => false,
            EdgeKind::Gate { set } => !self.g.is_check(e) && !matches!(self.g.arc_set(e, set).role, Role::RegSetClr | Role::LatchDtoQ) && !self.g.bidirect_inst_paths.contains(&e) && !self.g.is_disabled_loop(e),
        })
    }

    /// `BfsIterator::visit` to the last level.
    fn visit_all(&mut self) {
        while self.bfs.first <= self.bfs.last && (self.bfs.first as usize) < self.bfs.queue.len() {
            let level = self.bfs.first as usize;
            self.bfs.first += 1;
            while let Some(v) = self.bfs.queue[level].pop() {
                self.bfs.in_queue[v] = false;
                self.visit(v);
            }
        }
    }

    /// `PropActivityVisitor::visit`.
    fn visit(&mut self, v: usize) {
        self.act.trace.push(format!("visit {}", self.label(v)));
        let mut changed = false;
        if self.is_load(v) {
            if let Some(&e) = self.g.in_edges[v].last() {
                if matches!(self.g.edges[e].kind, EdgeKind::Wire) {
                    let from = self.act.pin[self.pin_key[self.g.edges[e].from]].unwrap_or(Activity::UNKNOWN);
                    changed = self.set_activity_check(v, Activity::new(from.density, from.duty, Origin::Propagated));
                }
            }
        }
        let inst = self.inst_of(v);
        if self.is_driver(v) {
            if let (Some(i), Some(port)) = (inst, self.g.vertices[v].port().map(str::to_string)) {
                if let Some(cell) = self.cell_of_inst(i) {
                    let mut func = self.func(cell, &port);
                    if func.is_none() {
                        if let Some(test) = cell.test_cell.as_deref() {
                            func = self.func(test, &port);
                        }
                    }
                    if let Some(func) = func {
                        let a = eval_activity(&func, &InstView { p: self, inst: i });
                        changed = self.set_activity_check(v, a);
                    }
                    if cell.ports.iter().any(|p| p.name == port && p.is_clock_gate_out) {
                        let [enable, clk, gclk] = self.clock_gate_pins(i);
                        if let (Some(enable), Some(clk), Some(gclk)) = (enable, clk, gclk) {
                            let a = gated_clock_activity(self.find_activity(clk), self.find_activity(enable), self.clock_gate_test_duty(i));
                            changed = self.set_activity_check(gclk, a);
                        }
                    }
                }
            }
        }
        if changed {
            if let Some(i) = inst {
                if let Some(cell) = self.cell_of_inst(i) {
                    if self.is_load(v) {
                        let test_seq = cell.test_cell.as_deref().is_some_and(Cell::is_sequential);
                        if cell.is_sequential() || test_seq {
                            self.visited_regs.insert(i);
                        }
                        if cell.is_clock_gate && self.clock_gate_pins(i)[2].is_some() {
                            self.visited_regs.insert(i);
                        }
                    }
                    self.enqueue_adjacent(v);
                }
            }
        }
    }

    /// `Power::clockGateTestDuty` for instance `i`: its `clock_gate_test_pin` pins in pin order,
    /// each counted when its net has a driver (a wire into its load vertex) or the simulation
    /// holds it ([`clock_gate_test_duty`]).
    fn clock_gate_test_duty(&self, i: usize) -> f32 {
        let Some(cell) = self.cell_of_inst(i) else { return 0.0 };
        let mut duties = Vec::new();
        for &v in &self.inst_pins[i] {
            // a pin once: a bidirect pin's driver vertex is the same pin
            if self.pin_key[v] != v {
                continue;
            }
            let Some(port) = self.g.vertices[v].port() else { continue };
            if !cell.ports.iter().any(|p| p.name == port && p.is_clock_gate_test) {
                continue;
            }
            let driven = self.g.in_edges[v].iter().any(|&e| matches!(self.g.edges[e].kind, EdgeKind::Wire));
            duties.push((driven || self.inp.constant[v].is_some()).then(|| self.find_activity(v).duty));
        }
        clock_gate_test_duty(&duties)
    }

    /// `clockGatePins`: the instance's enable, clock and gated clock pins (the last of each).
    fn clock_gate_pins(&self, i: usize) -> [Option<usize>; 3] {
        let mut out = [None; 3];
        let Some(cell) = self.cell_of_inst(i) else { return out };
        for &v in &self.inst_pins[i] {
            let Some(port) = self.g.vertices[v].port() else { continue };
            let Some(p) = cell.ports.iter().find(|p| p.name == port) else { continue };
            for (k, on) in [p.is_clock_gate_enable, p.is_clock_gate_clock, p.is_clock_gate_out].into_iter().enumerate() {
                if on {
                    out[k] = Some(v);
                }
            }
        }
        out
    }

    /// `setActivityCheck`: clamp the density to one transition per (least) slew, set it, and
    /// say whether it moved by more than the tolerance or changed origin.
    fn set_activity_check(&mut self, v: usize, mut a: Activity) -> bool {
        let is_driver = self.is_driver(v);
        // the pin's: `getAvgRfSlew` reads its load (first) vertex
        let v = self.pin_key[v];
        let slew = self.inp.avg_rf_slew[v];
        // Only a PROPAGATED activity on a DRIVER is bounded (an annotated or seeded one is not, a
        // load copies its driver's): first by its launching period, then by 1/slew, a slew of
        // 0 or infinity not bounding (OpenSTA `604820b` / `55d8e4c` / `9514037`; before them every
        // pin took 1/its least slew, ahead of the period bound). The 1/slew test is in double.
        if a.origin == Origin::Propagated && is_driver {
            let max_prop_density = max_propagated_density(self.launch_clk_period(v), self.inp.is_clock[v], self.inp.time_unit);
            if a.density > max_prop_density {
                a.density = max_prop_density;
            }
            let inf = crate::fuzzy::equal(slew, 1e30) || crate::fuzzy::equal(slew, -1e30);
            if slew > 0.0 && !inf && f64::from(a.density) > 1.0 / f64::from(slew) {
                a.density = (1.0 / f64::from(slew)) as f32;
                self.act.slew_limited_pin = Some(v);
            }
        }
        let prev = self.act.pin[v].unwrap_or(Activity::UNKNOWN);
        let density_delta = percent_change(a.density, prev.density);
        let duty_delta = percent_change(a.duty, prev.duty);
        if density_delta > self.max_change {
            self.max_change = density_delta;
            self.max_change_pin = Some(v);
        }
        if duty_delta > self.max_change {
            self.max_change = duty_delta;
            self.max_change_pin = Some(v);
        }
        let changed = density_delta > CHANGE_TOLERANCE || duty_delta > CHANGE_TOLERANCE || a.origin != prev.origin;
        self.act.trace.push(format!(
            "VYG-SET {} slew {} dens {} duty {} origin {} changed {}",
            path_name(&self.g.vname(v)),
            bits(slew),
            bits(a.density),
            bits(a.duty),
            a.origin as u8,
            u8::from(changed)
        ));
        self.act.pin[v] = Some(a);
        changed
    }

    /// `launchClkPeriod`: the period of the fastest clock launching paths through the pin (its
    /// driver vertex's arrivals), else the fastest clock's; 0 without clocks.
    fn launch_clk_period(&self, v: usize) -> f32 {
        let period = self.inp.clk_period[self.pin_drvr[v]].unwrap_or(0.0);
        if period <= 0.0 {
            self.inp.min_period
        } else {
            period
        }
    }

    /// `findActivity`: a clock pin's own activity if one was set, else its clock's; any other
    /// pin's activity if set, else unknown.
    fn find_activity(&self, v: usize) -> Activity {
        let v = self.pin_key[v];
        if let Some(a) = constant_activity(self.inp.constant[v]) {
            return a;
        }
        if self.inp.is_clock[v] {
            if let Some(a) = self.act.pin[v].filter(Activity::is_set) {
                return a;
            }
            return self.inp.clock[v].unwrap_or(Activity::UNKNOWN);
        }
        self.act.pin[v].filter(Activity::is_set).unwrap_or(Activity::UNKNOWN)
    }

    /// `seedRegOutputActivities` (one instance): the cell's registers, else its test cell's,
    /// else a clock gate's output is queued.
    fn seed_reg_output_activities(&mut self, i: usize) {
        let Some(cell) = self.cell_of_inst(i) else { return };
        if !cell.seqs.is_empty() {
            self.seed_reg_seqs(i, cell, None);
        } else if let Some(test) = cell.test_cell.as_deref() {
            self.seed_reg_seqs(i, test, Some(test));
        } else if cell.is_clock_gate {
            for v in self.inst_pins[i].clone() {
                let port = self.g.vertices[v].port().unwrap_or("");
                if cell.ports.iter().any(|p| p.name == port && p.is_clock_gate_out) {
                    self.bfs.enqueue(v, self.inp.level[v]);
                }
            }
        }
    }

    /// Each register of `seq_cell`: its outputs' activities, then every pin whose function names
    /// one of them is queued (ports read from the test cell when there is one).
    fn seed_reg_seqs(&mut self, i: usize, seq_cell: &'a Cell, test_cell: Option<&'a Cell>) {
        for seq in &seq_cell.seqs {
            self.seed_reg_output(i, seq, seq.output.as_deref(), false);
            self.seed_reg_output(i, seq, seq.output_inv.as_deref(), true);
            for v in self.inst_pins[i].clone() {
                let Some(port) = self.g.vertices[v].port().map(str::to_string) else { continue };
                let cell = match test_cell {
                    Some(t) => t,
                    None => match self.cell_of_inst(i) {
                        Some(c) => c,
                        None => continue,
                    },
                };
                if !cell.ports.iter().any(|p| p.name == port) {
                    continue;
                }
                if let Some(func) = self.func(cell, &port) {
                    if reads_state(&func, seq) {
                        self.act.trace.push(format!("enqueue reg output {}", path_name(&self.g.vname(v))));
                        self.bfs.enqueue(v, self.inp.level[v]);
                    }
                }
            }
        }
    }

    /// One register output: the data's activity through the register — a register's output is
    /// [`Prop::eval_reg_output_activity`]; a
    /// latch passes the data while open when the data toggles faster than half the clock.
    /// A missing output (an `ff` naming one) is still evaluated and kept under no port.
    fn seed_reg_output(&mut self, i: usize, seq: &crate::liberty::Seq, output: Option<&str>, invert: bool) {
        let view = InstView { p: self, inst: i };
        let parse = |t: &Option<String>| t.as_deref().and_then(|t| FuncExpr::parse(t).ok());
        let data = parse(&seq.data);
        let in_a = data.as_ref().map_or(Activity::UNKNOWN, |f| eval_activity(f, &view));
        let clk_func = parse(&seq.clock);
        let clk = clk_func.as_ref().map_or(Activity::UNKNOWN, |f| eval_activity(f, &view));
        let (in_density, in_duty) = (in_a.density, in_a.duty);
        let mut out_density = in_density;
        let mut out_duty = in_duty;
        let clk_density = clk.density;
        if seq.is_register {
            (out_density, out_duty) = self.eval_reg_output_activity(i, seq, data.as_ref(), in_density, in_duty, clk_density);
        } else if in_density > clk_density / 2.0 {
            let clk_invert = matches!(&clk_func, Some(FuncExpr::Not(x)) if matches!(**x, FuncExpr::Port(_)));
            out_density = if clk_invert { in_density * (1.0 - clk.duty) } else { in_density * clk.duty };
        }
        if invert {
            out_duty = (1.0 - f64::from(out_duty)) as f32;
        }
        let out = Activity::new(out_density, out_duty, Origin::Propagated);
        self.act.trace.push(format!(
            "VYG-SEQ {} {} in {} {} clk {} out {} {}",
            path_name(&self.g.netlist.insts[i].0),
            output.unwrap_or("-"),
            bits(in_density),
            bits(in_duty),
            bits(clk_density),
            bits(out_density),
            bits(out_duty)
        ));
        if let Some(output) = output {
            self.act.seq.insert((i, output.to_string()), out);
        }
    }
}

impl<'x, 'g, 'a> Prop<'x, 'g, 'a> {
    /// `evalRegOutputActivity` (OpenSTA `97072f9b`): the register's sampling period
    /// ([`reg_sample_period`] of `regClkPeriod`), the data's period (`dataPeriod`, at most it),
    /// whether the data is launched in a related sample domain (`dataInSampleDomain`), the
    /// output density ([`reg_output_density`]) at the data's duty — then, when the next state
    /// names the state, the hold solved instead ([`eval_reg_hold_activity`]).
    fn eval_reg_output_activity(&mut self, i: usize, seq: &crate::liberty::Seq, data: Option<&FuncExpr>, in_density: f32, in_duty: f32, clk_density: f32) -> (f32, f32) {
        let period = reg_sample_period(self.reg_clk_period(i, seq), clk_density);
        let data_period = self.data_period(i, data, period);
        let same_domain = self.data_in_sample_domain(i, seq);
        let mut out_density = reg_output_density(in_density, in_duty, clk_density, data_period, same_domain);
        let mut out_duty = in_duty;
        if let Some(data) = data {
            let view = InstView { p: self, inst: i };
            let sampling = RegSampling { clk_density, period, data_period, same_domain };
            if let Some((density, duty)) = eval_reg_hold_activity(data, seq.output.as_deref(), seq.output_inv.as_deref(), &sampling, out_density, &view) {
                (out_density, out_duty) = (density, duty);
            }
        }
        (out_density, out_duty)
    }
}

/// An INTERNAL port of the cell: one declared `direction : internal`, or a register's state
/// variable (`ff (IQ, IQN)`) the cell declares no pin for — the reader makes those internal.
pub fn is_internal_port(cell: &Cell, port: &str) -> bool {
    match cell.ports.iter().find(|p| p.name == port) {
        Some(p) => p.direction == Direction::Internal,
        None => cell.seqs.iter().any(|s| s.output.as_deref() == Some(port) || s.output_inv.as_deref() == Some(port)),
    }
}

/// One instance's power (`PowerResult`): each term summed in float as its pins are visited.
#[derive(Debug, Clone, Copy, Default, PartialEq)]
pub struct InstPower {
    pub internal: f32,
    pub switching: f32,
    pub leakage: f32,
}

impl InstPower {
    /// `PowerResult::total`: internal + switching + leakage, in float.
    pub fn total(&self) -> f32 {
        self.internal + self.switching + self.leakage
    }
}

/// What the instance powers read besides the activities, for the analyzed scene (its graph is
/// the one passed: its libraries are the scene's cells, its slews and loads the scene's).
pub struct PowerInputs<'x> {
    /// `Sim` constants by pin name: what a leakage `when` is evaluated under.
    pub constants: &'x HashMap<String, bool>,
    /// Per vertex: in an ideal clock's network, the clock slew per `[rise, fall]`
    /// (`idealClkSlew`, the clocks' `set_clock_transition`, 0 without).
    pub ideal_clock_slew: &'x [Option<[f32; 2]>],
    /// Per vertex: `loadCap(pin, scene, max)` of a driver.
    pub load_cap: &'x [f32],
    /// The libraries in read order: an instance's LINK cell is the first one's of its name. The
    /// network's ports (directions, functions, related power pins) and the cell leakage are the
    /// link cell's; the power groups, the arcs' senses and the supply voltages the scene's.
    pub link_libs: &'x [crate::liberty::Library],
}

/// `Power::findInstPowers`: per instance (`None` without a liberty cell), in instance order,
/// `findInternalPower`, `findSwitchingPower`, then `findLeakagePower`, over the activities
/// `ensure_activities` found on the same graph.
pub fn inst_powers(g: &Graph<'_>, inp: &ActivityInputs<'_>, act: &Activities, pw: &PowerInputs<'_>) -> Result<Vec<Option<InstPower>>, String> {
    let mut p = Prop::new(g, inp)?;
    p.act = act.clone();
    let mut out = Vec::with_capacity(g.netlist.insts.len());
    for i in 0..g.netlist.insts.len() {
        let Some(cell) = p.cell_of_inst(i) else {
            out.push(None);
            continue;
        };
        let link = pw.link_libs.iter().find_map(|l| l.cells.get(&cell.name)).unwrap_or(cell);
        let mut r = InstPower::default();
        p.find_internal_power(i, cell, link, pw, &mut r);
        p.find_switching_power(i, link, pw, &mut r);
        p.find_leakage_power(i, cell, link, pw, &mut r);
        out.push(Some(r));
    }
    Ok(out)
}

fn is_any_output(d: Direction) -> bool {
    matches!(d, Direction::Output | Direction::Tristate | Direction::Bidirect)
}

fn is_any_input(d: Direction) -> bool {
    matches!(d, Direction::Input | Direction::Bidirect)
}

/// `findExprOutPort`: the first port the expression names (left before right) that is an output.
/// The weight of an input pin's internal power group: the probability of its `when`
/// ([`when_duty`]: the instance's outputs substituted), 1 without one.
pub fn input_group_duty(when: Option<&FuncExpr>, pins: &impl InstPins) -> f32 {
    when.map_or(1.0, |w| when_duty(w, pins))
}

/// Whether any port the expression names satisfies `pred` (`funcHasInternalPort` with an
/// internal-port test).
fn any_port(expr: &FuncExpr, pred: &dyn Fn(&str) -> bool) -> bool {
    match expr {
        FuncExpr::Port(p) => pred(p),
        FuncExpr::Not(e) => any_port(e, pred),
        FuncExpr::And(l, r) | FuncExpr::Or(l, r) | FuncExpr::Xor(l, r) => any_port(l, pred) || any_port(r, pred),
        FuncExpr::One | FuncExpr::Zero => false,
    }
}

fn has_port(expr: &FuncExpr, port: &str) -> bool {
    match expr {
        FuncExpr::Port(p) => p == port,
        FuncExpr::Not(e) => has_port(e, port),
        FuncExpr::And(l, r) | FuncExpr::Or(l, r) | FuncExpr::Xor(l, r) => has_port(l, port) || has_port(r, port),
        FuncExpr::One | FuncExpr::Zero => false,
    }
}

/// `InternalPowerModel::power`: the table at the axes it names (input transition, output load).
pub fn internal_energy(model: Option<&crate::table::Table>, slew: f32, load_cap: f32) -> f32 {
    let Some(t) = model else { return 0.0 };
    let pick = |a: usize| match t.axes.get(a).map(|x| x.var) {
        Some(crate::table::AxisVar::InputTransitionTime) => slew,
        Some(crate::table::AxisVar::TotalOutputNetCapacitance) => load_cap,
        _ => 0.0,
    };
    t.find_value(pick(0), pick(1), pick(2))
}

impl<'x, 'g, 'a> Prop<'x, 'g, 'a> {
    /// The instance's pins in network order, one vertex each (a bidirect pin's first).
    fn pins_of(&self, i: usize) -> Vec<usize> {
        self.inst_pins[i].iter().copied().filter(|&v| self.pin_key[v] == v).collect()
    }

    fn port_of(&self, v: usize, cell: &'a Cell) -> Option<&'a crate::liberty::Port> {
        self.g.vertices[v].port().and_then(|p| cell.port(p))
    }

    fn pin_on(&self, i: usize, port: &str) -> Option<usize> {
        self.inst_pins[i].iter().copied().find(|&v| self.g.vertices[v].port() == Some(port))
    }

    /// `getSlew(vertex, rf, scene)`: an ideal clock pin's clock slew, else the max slew.
    fn get_slew(&self, v: usize, rf: usize, pw: &PowerInputs<'_>) -> f32 {
        match pw.ideal_clock_slew[v] {
            Some(s) => s[rf],
            None => self.g.slew[v][rf][crate::liberty::MAX],
        }
    }

    /// `findInternalPower`: per pin with a (link) liberty port, an output's then an input's.
    fn find_internal_power(&mut self, i: usize, cell: &'a Cell, link: &'a Cell, pw: &PowerInputs<'_>, r: &mut InstPower) {
        for v in self.pins_of(i) {
            let Some(port) = self.port_of(v, link) else { continue };
            let out = is_any_output(port.direction);
            let load_cap = if out { pw.load_cap[v] } else { 0.0 };
            let activity = self.find_activity(v);
            if out {
                self.find_output_internal_power(i, cell, port, activity, load_cap, pw, r);
            }
            if is_any_input(port.direction) {
                self.find_input_internal_power(i, v, cell, port, activity, load_cap, pw, r);
            }
        }
    }

    /// `findInputInternalPower`: each group on the port, its energy averaged over the
    /// transitions × the probability of its `when` (1 without one) × the pin's density. Upstream
    /// OpenSTA cc9027d weighs every group by P(when); before, a `when` naming an output whose
    /// function names the port took that function's Boolean difference on the port instead.
    #[allow(clippy::too_many_arguments)]
    fn find_input_internal_power(&mut self, i: usize, v: usize, cell: &'a Cell, port: &crate::liberty::Port, activity: Activity, load_cap: f32, pw: &PowerInputs<'_>, r: &mut InstPower) {
        let pwrs: Vec<&crate::liberty::InternalPower> = cell.internal_powers.iter().filter(|ip| ip.port == port.name).collect();
        if pwrs.is_empty() {
            return;
        }
        let mut internal = 0.0f32;
        for pwr in pwrs {
            let mut energy = 0.0f32;
            let mut rf_count = 0;
            for rf in [crate::liberty::RISE, crate::liberty::FALL] {
                let slew = self.get_slew(v, rf, pw);
                if slew < 1e30 {
                    energy += internal_energy(pwr.models[rf].as_ref(), slew, load_cap);
                    rf_count += 1;
                }
            }
            if rf_count > 0 {
                energy /= rf_count as f32;
            }
            let duty = input_group_duty(pwr.when.as_deref().and_then(|w| FuncExpr::parse(w).ok()).as_ref(), &InstView { p: self, inst: i });
            internal += energy * duty * activity.density;
        }
        r.internal += internal;
    }

    /// `findInputDuty`: the related pin's Boolean-difference duty through the output's function
    /// when it names the pin, else the `when` duty, else 0.5; 0 without a related pin.
    fn find_input_duty(&self, i: usize, func: Option<&FuncExpr>, pwr: &crate::liberty::InternalPower) -> f32 {
        let Some(from) = pwr.related.as_deref() else { return 0.0 };
        if self.pin_on(i, from).is_none() {
            return 0.0;
        }
        if let Some(f) = func.filter(|f| has_port(f, from)) {
            let when = pwr.when.as_deref().and_then(|w| FuncExpr::parse(w).ok());
            return eval_diff_duty(f, from, when.as_ref(), &InstView { p: self, inst: i });
        }
        match pwr.when.as_deref().and_then(|w| FuncExpr::parse(w).ok()) {
            Some(when) => when_duty(&when, &InstView { p: self, inst: i }),
            None => 0.5,
        }
    }

    /// `findOutputInternalPower`: each group's energy (the related pin's slew on the transition
    /// its unateness gives) weighted by its share of the related pins' density × duty for its pg
    /// pin, × the output's density.
    #[allow(clippy::too_many_arguments)]
    fn find_output_internal_power(&mut self, i: usize, cell: &'a Cell, to_port: &crate::liberty::Port, to_activity: Activity, load_cap: f32, pw: &PowerInputs<'_>, r: &mut InstPower) {
        let func = to_port.function.as_deref().and_then(|f| FuncExpr::parse(f).ok());
        let pwrs: Vec<&crate::liberty::InternalPower> = cell.internal_powers.iter().filter(|ip| ip.port == to_port.name).collect();
        // per related pg pin (none is a key of its own)
        let mut pg_duty_sum: Vec<(Option<&str>, f32)> = Vec::new();
        for pwr in &pwrs {
            let Some(from) = pwr.related.as_deref() else { continue };
            let from_density = self.pin_on(i, from).map_or(0.0, |fv| self.find_activity(fv).density);
            let duty = self.find_input_duty(i, func.as_ref(), pwr);
            let key = pwr.related_pg_pin.as_deref();
            match pg_duty_sum.iter_mut().find(|(k, _)| *k == key) {
                Some((_, s)) => *s += from_density * duty,
                None => pg_duty_sum.push((key, from_density * duty)),
            }
        }
        let mut internal = 0.0f32;
        for pwr in &pwrs {
            let duty = self.find_input_duty(i, func.as_ref(), pwr);
            let from_pin = pwr.related.as_deref().and_then(|f| self.pin_on(i, f));
            let positive_unate = pwr.related.is_none() || pwr.positive_unate;
            let mut energy = 0.0f32;
            let mut rf_count = 0;
            for to_rf in [crate::liberty::RISE, crate::liberty::FALL] {
                let from_rf = if positive_unate { to_rf } else { 1 - to_rf };
                let slew = from_pin.map_or(0.0, |fv| self.get_slew(self.pin_key[fv], from_rf, pw));
                if slew < 1e30 {
                    energy += internal_energy(pwr.models[to_rf].as_ref(), slew, load_cap);
                    rf_count += 1;
                }
            }
            if rf_count > 0 {
                energy /= rf_count as f32;
            }
            let mut weight = 0.0f32;
            if let Some(&(_, duty_sum)) = pg_duty_sum.iter().find(|(k, _)| *k == pwr.related_pg_pin.as_deref()) {
                if duty_sum != 0.0 {
                    if let Some(fv) = from_pin {
                        let from_density = self.find_activity(fv).density;
                        weight = from_density * duty / duty_sum;
                    }
                }
            }
            internal += weight * energy * to_activity.density;
        }
        r.internal += internal;
    }

    /// `findSwitchingPower`: each output pin's `0.5 × load × volt² × density`, in double.
    fn find_switching_power(&mut self, i: usize, link: &'a Cell, pw: &PowerInputs<'_>, r: &mut InstPower) {
        for v in self.pins_of(i) {
            let Some(port) = self.port_of(v, link) else { continue };
            if !is_any_output(port.direction) {
                continue;
            }
            let load_cap = pw.load_cap[v];
            let activity = self.find_activity(v);
            let volt = self.port_voltage(link, port);
            let switching = 0.5 * f64::from(load_cap) * f64::from(volt) * f64::from(volt) * f64::from(activity.density);
            r.switching += switching as f32;
        }
    }

    /// `portVoltage` / `pgPortVoltage`: the (link) port's related power pin's voltage name, in the
    /// scene cell's library's `voltage_map`; else that library's default operating conditions'
    /// voltage; else 0.
    fn port_voltage(&self, link: &Cell, port: &crate::liberty::Port) -> f32 {
        let lib = self.g.libs.iter().find(|l| l.cells.contains_key(&link.name));
        if let (Some(lib), Some(pg)) = (lib, port.related_power_pin.as_deref()) {
            if link.pg_pins.iter().any(|(n, _)| n == pg) {
                if let Some(v) = link.pg_voltage_names.get(pg).and_then(|name| lib.supply_voltages.get(name)) {
                    return *v;
                }
            }
        }
        lib.and_then(|l| l.default_op_voltage).unwrap_or(0.0)
    }

    /// `Sim::evalExpr(when, inst) == one`: the expression's diagram with the instance's constant
    /// pins substituted is the constant one.
    fn sim_is_one(&self, expr: &FuncExpr, i: usize, pw: &PowerInputs<'_>) -> bool {
        let (mut b, mut f) = Bdd::of(expr);
        for &v in &self.inst_pins[i] {
            let Some(port) = self.g.vertices[v].port() else { continue };
            let Some(var) = b.var_index(port) else { continue };
            if let Some(&value) = pw.constants.get(&self.g.vname(v)) {
                f = b.restrict(f, var, value);
            }
        }
        f == bdd::ONE
    }

    /// `findLeakagePower`: per related primary power pin (none first, then pg pin order), a
    /// `when` true under the constants gives its leakage; otherwise the `when` groups weighted by
    /// duty ([`when_duty`]) plus, over the rest of the duty, the group without a `when`, else the
    /// cell leakage; a group without a `when` alone without conditional ones. No group at all:
    /// the cell leakage.
    fn find_leakage_power(&mut self, i: usize, cell: &'a Cell, link: &Cell, pw: &PowerInputs<'_>, r: &mut InstPower) {
        #[derive(Default)]
        struct Sum {
            cond_exists: bool,
            cond_leakage: f32,
            cond_duty_sum: f32,
            cond_true_exists: bool,
            cond_true_leakage: f32,
            uncond_exists: bool,
            uncond_leakage: f32,
        }
        // keyed by the pg port: none, then the cell's pg pins in order
        let rank = |pg: Option<&str>| pg.map_or(0, |n| 1 + cell.pg_pins.iter().position(|(p, _)| p == n).unwrap_or(usize::MAX - 1));
        let mut sums: Vec<(usize, Sum)> = Vec::new();
        for lp in &cell.leakage_groups {
            let pg = lp.related_pg_pin.as_deref().filter(|n| cell.pg_pins.iter().any(|(p, _)| p == n));
            if let Some(n) = pg {
                if cell.pg_pins.iter().find(|(p, _)| p == n).is_none_or(|(_, t)| t != "primary_power") {
                    continue;
                }
            }
            let key = rank(pg);
            let k = match sums.iter().position(|(r, _)| *r == key) {
                Some(k) => k,
                None => {
                    sums.push((key, Sum::default()));
                    sums.len() - 1
                }
            };
            let leakage = lp.power;
            match lp.when.as_deref().and_then(|w| FuncExpr::parse(w).ok()) {
                Some(when) => {
                    if self.sim_is_one(&when, i, pw) {
                        sums[k].1.cond_true_leakage = leakage;
                        sums[k].1.cond_true_exists = true;
                    } else {
                        let cond_duty = when_duty(&when, &InstView { p: self, inst: i });
                        let sum = &mut sums[k].1;
                        sum.cond_leakage += leakage * cond_duty;
                        // a state of zero leakage is covered too (OpenSTA `9b2492c`)
                        sum.cond_duty_sum += cond_duty;
                        sum.cond_exists = true;
                    }
                }
                None => {
                    sums[k].1.uncond_leakage = leakage;
                    sums[k].1.uncond_exists = true;
                }
            }
        }
        // `cell->leakagePower`: the LINK cell's, not the scene's (a corner read from another
        // library keeps the link library's cell leakage)
        let (cell_leakage, cell_leakage_exists) = (link.leakage_power.unwrap_or(0.0), link.leakage_power.is_some());
        if sums.is_empty() {
            r.leakage += cell_leakage;
            return;
        }
        sums.sort_by_key(|(k, _)| *k);
        for (_, sum) in &sums {
            let mut leakage = 0.0f32;
            if sum.cond_true_exists {
                leakage = sum.cond_true_leakage;
            } else if sum.cond_exists {
                leakage = sum.cond_leakage;
                // The states no `when` covers take the group without a `when`, else the cell
                // leakage (OpenSTA `9b2492c`; before, only the cell leakage, the group without a
                // `when` ignored), over a duty floored at 0.
                let duty = (1.0f32 - sum.cond_duty_sum).max(0.0);
                if sum.uncond_exists {
                    leakage += sum.uncond_leakage * duty;
                } else if cell_leakage_exists {
                    leakage += cell_leakage * duty;
                }
            } else if sum.uncond_exists {
                leakage = sum.uncond_leakage;
            }
            r.leakage += leakage;
        }
    }
}

/// One instance's pins as a function's evaluation reads them.
struct InstView<'p, 'x, 'g, 'a> {
    p: &'p Prop<'x, 'g, 'a>,
    inst: usize,
}

impl InstView<'_, '_, '_, '_> {
    fn pin(&self, port: &str) -> Option<usize> {
        self.p.inst_pins[self.inst].iter().copied().find(|&v| self.p.g.vertices[v].port() == Some(port))
    }
}

impl InstPins for InstView<'_, '_, '_, '_> {
    fn is_internal(&self, port: &str) -> bool {
        let Some(cell) = self.p.cell_of_inst(self.inst) else { return false };
        is_internal_port(cell, port) || cell.test_cell.as_deref().is_some_and(|t| is_internal_port(t, port))
    }
    fn pin_activity(&self, port: &str) -> Option<Activity> {
        self.pin(port).map(|v| self.p.find_activity(v))
    }
    fn seq_activity(&self, port: &str) -> Activity {
        self.p.act.seq.get(&(self.inst, port.to_string())).copied().unwrap_or(Activity::UNKNOWN)
    }
    fn pin_launch(&self, port: &str) -> Option<(bool, f32)> {
        self.pin(port).map(|v| (self.p.inp.is_clock[self.p.pin_key[v]], self.p.launch_clk_period(v)))
    }
    fn periods(&self) -> (f32, f32) {
        (self.p.inp.min_period, self.p.inp.time_unit)
    }
    fn substitutable_function(&self, port: &str) -> Option<FuncExpr> {
        let cell = self.p.cell_of_inst(self.inst)?;
        let q = cell.port(port)?;
        if q.direction != Direction::Output || q.three_state.as_deref().is_some_and(|t| !t.trim().is_empty()) {
            return None;
        }
        let func = FuncExpr::parse(q.function.as_deref()?).ok()?;
        if has_port(&func, port) || any_port(&func, &|p| self.is_internal(p)) {
            return None;
        }
        // an output the simulation holds keeps its constant
        if self.pin(port).is_some_and(|v| self.p.inp.constant[v].is_some()) {
            return None;
        }
        Some(func)
    }
    fn port_bit_count(&self) -> usize {
        self.p.cell_of_inst(self.inst).map_or(0, |c| c.ports.len())
    }
}

#[cfg(test)]
mod tests {
    // The reference's trace prints network path names: the database's escapes are dropped, an
    // escaped backslash keeps one.
    #[test]
    fn trace_names_drop_the_database_escapes() {
        assert_eq!(super::path_name(r"ctrl\/state\/out\[1\]$_DFF_P__2/Y"), "ctrl/state/out[1]$_DFF_P__2/Y");
        assert_eq!(super::path_name(r"a\\b/Y"), r"a\b/Y");
        assert_eq!(super::path_name("_896_/QN"), "_896_/QN");
    }

    use super::*;
    use std::collections::HashMap;

    struct Pins {
        act: HashMap<&'static str, Activity>,
        internal: HashMap<&'static str, Activity>,
        /// Every pin a clock pin (the change density does not apply: the sum), or not.
        clock: bool,
        /// Per port, its pin's `launchClkPeriod` (default 1).
        launch: HashMap<&'static str, f32>,
        periods: (f32, f32),
    }

    impl InstPins for Pins {
        fn is_internal(&self, port: &str) -> bool {
            self.internal.contains_key(port)
        }
        fn pin_activity(&self, port: &str) -> Option<Activity> {
            self.act.get(port).copied()
        }
        fn seq_activity(&self, port: &str) -> Activity {
            self.internal.get(port).copied().unwrap_or(Activity::UNKNOWN)
        }
        fn pin_launch(&self, port: &str) -> Option<(bool, f32)> {
            self.act.get(port).map(|_| (self.clock, self.launch.get(port).copied().unwrap_or(1.0)))
        }
        fn periods(&self) -> (f32, f32) {
            self.periods
        }
    }

    /// Pins that are clock pins: a function's density is the sum over its ports.
    fn pins(act: &[(&'static str, f32, f32)]) -> Pins {
        Pins { clock: true, ..sampled(act) }
    }

    /// Pins that are not clock pins, each launched at period 1: the change density.
    fn sampled(act: &[(&'static str, f32, f32)]) -> Pins {
        Pins {
            act: act.iter().map(|&(p, d, u)| (p, Activity::new(d, u, Origin::Input))).collect(),
            internal: HashMap::new(),
            clock: false,
            launch: HashMap::new(),
            periods: (1.0, 1e-9),
        }
    }

    // The change density (upstream OpenSTA cc9027d, `evalBddChangeDensity`): the probability the
    // value differs between consecutive samples. A & B with each input at duty 1/2 changing half
    // the time (density 0.5 at period 1: P(0->1) = P(1->0) = 1/4): the output is high a quarter
    // of the time in each sample, independently, so it differs with 2 * 1/4 * 3/4 = 0.375 —
    // where the sum of densities times sensitizing duties gives 0.5.
    #[test]
    fn the_change_density_is_the_probability_consecutive_samples_differ() {
        let p = sampled(&[("A", 0.5, 0.5), ("B", 0.5, 0.5)]);
        assert_eq!(eval_activity(&f("A & B"), &p).density, 0.375);
        assert_eq!(eval_activity(&f("A ^ B"), &p).density, 0.5);
        assert_eq!(eval_activity(&f("A & B"), &pins(&[("A", 0.5, 0.5), ("B", 0.5, 0.5)])).density, 0.5);
    }

    // The sample period is the least positive launching period of the inputs' pins; else the
    // fastest clock's; else the time unit. The density is per that period.
    #[test]
    fn the_change_density_samples_at_the_fastest_launching_period() {
        let mut p = sampled(&[("A", 0.5, 0.5), ("B", 0.5, 0.5)]);
        p.launch.insert("A", 2.0);
        p.launch.insert("B", 1.0);
        assert_eq!(eval_activity(&f("A & B"), &p).density, 0.375);
        // no launching period: the fastest clock's (here 2: h = min(1, 1) / 2 = 1/2, so each
        // input alternates; A & B then differs with P(11 then not) + P(not then 11) = 1/4 + 1/4)
        p.launch.insert("A", 0.0);
        p.launch.insert("B", 0.0);
        p.periods = (2.0, 1e-9);
        assert_eq!(eval_activity(&f("A & B"), &p).density, 0.5 / 2.0);
        // no clock at all: the time unit
        p.periods = (0.0, 0.5);
        assert_eq!(eval_activity(&f("A"), &p).density, (0.5f32 * 0.5).min(1.0) / 0.5);
    }

    // A variable changes at most 2 * min(p, 1 - p) per sample: a fast input at duty 1/4 makes a
    // buffer change half the samples.
    #[test]
    fn the_change_per_sample_is_bounded_by_the_duty() {
        let p = sampled(&[("A", 1e9, 0.25)]);
        assert_eq!(eval_activity(&f("A"), &p).density, 0.5);
        assert_eq!(eval_activity(&f("!A"), &p).density, 0.5);
    }

    // A clock pin among the inputs, or a port with no pin, leaves the sum.
    #[test]
    fn a_clock_input_or_a_missing_pin_keeps_the_sum() {
        let mut p = sampled(&[("A", 0.5, 0.5), ("B", 0.5, 0.5)]);
        p.clock = true;
        assert_eq!(eval_activity(&f("A & B"), &p).density, 0.5);
        let p = sampled(&[("A", 0.5, 0.5)]);
        assert_eq!(eval_activity(&f("A & C"), &p).density, 0.0);
    }

    fn f(s: &str) -> FuncExpr {
        FuncExpr::parse(s).unwrap()
    }

    // AND: duty pA*pB; density dA*pB + dB*pA (each port weighted by the other being sensitizing).
    #[test]
    fn an_and_gate() {
        let p = pins(&[("A", 1e7, 0.5), ("B", 2e7, 0.25)]);
        let a = eval_activity(&f("A & B"), &p);
        assert_eq!((a.duty, a.density, a.origin), (0.125, 1e7 * 0.25 + 2e7 * 0.5, Origin::Propagated));
    }

    // An inverter's diagram is the complemented variable: duty 1 - p, computed in double.
    #[test]
    fn an_inverter_complements_in_double() {
        let p = pins(&[("A", 1e7, 0.3)]);
        let a = eval_activity(&f("!A"), &p);
        let inner = (0.0f64 * (1.0 - f64::from(0.3f32)) + 1.0 * f64::from(0.3f32)) as f32;
        assert_eq!(a.duty, (1.0 - f64::from(inner)) as f32);
        assert_eq!(a.density, 1e7);
    }

    // The density's terms are summed in NAME order, not variable order: B's term first here, and
    // the float sum is order sensitive.
    #[test]
    fn density_terms_sum_in_name_order() {
        // A, B then C: 1 + 1 + 2^24 = 2^24 + 2; in variable order C first, each 1 is lost.
        let p = pins(&[("C", 16_777_216.0, 0.5), ("A", 1.0, 0.5), ("B", 1.0, 0.5)]);
        let a = eval_activity(&f("C ^ A ^ B"), &p);
        assert_eq!(a.density, 16_777_218.0);
    }

    // The duty step: else-duty × (1 − p) in double, then-duty × p in FLOAT, summed in double.
    // Witnessed (gcd, an XOR2's output, register pass 1): these duties give 0x3f002a51; the step
    // all in double gives 0x3f002a52, and all in float differs again.
    #[test]
    fn the_duty_step_mixes_double_and_float() {
        let (pa, pb) = (f32::from_bits(0x3efc_fa30), f32::from_bits(0x3f0e_0000));
        let p = pins(&[("A", 1e7, pa), ("B", 1e7, pb)]);
        assert_eq!(eval_activity(&f("A ^ B"), &p).duty.to_bits(), 0x3f00_2a51);
    }

    // The mixed step against the all-double one on an OR: A | B is A ? 1 : B.
    #[test]
    fn the_then_product_is_float() {
        let (pa, pb) = (f32::from_bits(0x3efd_a9ab), f32::from_bits(0x3ee6_23b1));
        let p = pins(&[("A", 1e7, pa), ("B", 1e7, pb)]);
        let want = (f64::from(pb) * (1.0 - f64::from(pa)) + f64::from(1.0f32 * pa)) as f32;
        assert_eq!(eval_activity(&f("A | B"), &p).duty, want);
    }

    // A port with no pin on the instance contributes no density, and its node's duty is 0.
    #[test]
    fn a_port_without_a_pin_is_zero() {
        let p = pins(&[("A", 1e7, 0.5)]);
        let a = eval_activity(&f("A | B"), &p);
        assert_eq!(a.density, 0.0 + 1e7 * 0.0);
        // The diagram: A ? 1 : B. B's node is 0 (no pin), so duty = 0 * 0.5 + 1 * 0.5.
        assert_eq!(a.duty, 0.5);
    }

    // A function that is one internal port is the register pass's activity, origin and all.
    #[test]
    fn an_internal_port_is_the_register_activity() {
        let mut p = pins(&[]);
        let iq = Activity::new(3e6, 0.4, Origin::Propagated);
        p.internal.insert("IQ", iq);
        assert_eq!(eval_activity(&f("IQ"), &p), iq);
        // In a diagram, its node is expanded like a pin's (upstream OpenSTA cc9027d): !IQ is
        // 1 - 0.4, and IQ & A weighs A's duty by it.
        assert_eq!(eval_activity(&f("!IQ"), &p).duty, (1.0 - f64::from(0.4f32)) as f32);
        p.act.insert("A", Activity::new(1e7, 0.5, Origin::Input));
        assert_eq!(eval_activity(&f("IQ & A"), &p).duty, 0.2);
    }

    // A density under 1e-10 is clipped to 0 when the activity is made.
    // A register's state variables (`ff (IQ, IQN)`) are internal ports though no pin declares
    // them; a declared pin is internal only by its direction.
    #[test]
    fn state_variables_are_internal_ports() {
        let lib = crate::liberty::Library::read(
            &crate::liberty_parse::parse(
                "library (l) { cell (dff) { ff (IQ, IQN) { next_state : \"D\"; clocked_on : \"CK\"; }
                 pin (D) { direction : input; } pin (CK) { direction : input; clock : true; }
                 pin (Q) { direction : output; function : \"IQ\"; } pin (QN) { direction : output; function : \"IQN\"; } } }",
            )
            .unwrap(),
        )
        .unwrap();
        let c = &lib.cells["dff"];
        assert!(is_internal_port(c, "IQ") && is_internal_port(c, "IQN"));
        assert!(!is_internal_port(c, "Q") && !is_internal_port(c, "D") && !is_internal_port(c, "X"));
    }

    #[test]
    fn tiny_densities_clip() {
        assert_eq!(Activity::new(9e-11, 0.5, Origin::Input).density, 0.0);
        assert_eq!(Activity::new(-9e-11, 0.5, Origin::Input).density, 0.0);
        assert_eq!(Activity::new(1e-10, 0.5, Origin::Input).density, 1e-10);
    }

    // An input pin's internal power group is weighed by the probability of its `when` (upstream
    // OpenSTA cc9027d), even when the `when` names an output whose function names the pin (the
    // Boolean difference on the pin, before); 1 without a `when`.
    #[test]
    fn an_input_group_is_weighed_by_its_when() {
        let p = pins(&[("A", 1e7, 0.5), ("B", 2e7, 0.25), ("Z", 1e7, 0.125)]);
        assert_eq!(input_group_duty(Some(&f("!Z & B")), &p), 0.875 * 0.25);
        assert_eq!(input_group_duty(Some(&f("A")), &p), 0.5);
        assert_eq!(input_group_duty(None, &p), 1.0);
    }

    // Rule (`sampledChange`, OpenSTA 97072f9b): a two-state input with `change` changes per period
    // sampled in a period with probability p differs between two samples
    // change / (p + (1 - p) u), u = change / (2 duty (1 - duty)) — or, launched in a related
    // domain (synchronous), min(change / p, 2 min(duty, 1 - duty)), 0 with p = 0. A constant duty
    // or no change: 0.
    #[test]
    fn a_sampled_input_differs_between_samples() {
        assert_eq!(sampled_change(0.1, 0.5, 0.25, false), 0.1 / (0.25 + 0.75 * 0.2));
        assert_eq!(sampled_change(0.1, 0.5, 1.0, false), 0.1, "every period sampled: the change itself");
        assert_eq!(sampled_change(0.1, 0.5, 0.5, true), 0.2);
        assert_eq!(sampled_change(0.5, 0.1, 0.25, true), 0.2, "bounded by 2 min(duty, 1 - duty)");
        assert_eq!(sampled_change(0.5, 0.5, 0.0, true), 0.0);
        assert_eq!(sampled_change(0.0, 0.5, 0.5, false), 0.0);
        assert_eq!(sampled_change(0.5, 1.0, 0.5, false), 0.0);
    }

    // Rule (`evalRegOutputActivity`, OpenSTA 97072f9b): the output changes
    // active_edges × sampledChange(min(in × data_period, 2 min(d, 1 - d)), d, active_edges ×
    // data_period, same) — a 4 ns register sampling 1 ns random data at 0.1 per ns sees a quarter of
    // its periods: 2.5e8 × 0.1 / 0.4. The sampling period is the clock network's unless the active
    // edges come faster (then 1 / active edges).
    #[test]
    fn a_register_samples_its_data_at_its_active_edges() {
        assert_eq!(reg_output_density(1e8, 0.5, 5e8, 1e-9, false), 2.5e8 * (0.1 / 0.4));
        // every period sampled: the change per period itself, in float
        assert_eq!(reg_output_density(1e8, 0.5, 2e9, 1e-9, false), 1e9 * (1e8f32 * 1e-9f32));
        assert_eq!(reg_output_density(1e8, 1.5, 2e9, 1e-9, false), 0.0, "the duty clamped to 1: constant");
        assert_eq!(reg_sample_period(1e-9, 1e9), 1e-9);
        assert_eq!(reg_sample_period(0.0, 1e9), 2e-9);
        assert_eq!(reg_sample_period(1e-9, 4e9), 5e-10);
        assert_eq!(reg_sample_period(0.0, 0.0), 0.0);
    }

    // Rule (`PwrSampleDomain::related`): the same resolved clock and a shared enable, or no
    // enables on either.
    #[test]
    fn sample_domains_relate_on_one_clock_and_a_shared_enable() {
        let d = |clock: Option<usize>, enables: &[usize]| SampleDomain { clock, enables: enables.to_vec() };
        assert!(d(Some(1), &[]).related(&d(Some(1), &[])));
        assert!(d(Some(1), &[4, 7]).related(&d(Some(1), &[7])));
        assert!(!d(Some(1), &[4]).related(&d(Some(1), &[7])));
        assert!(!d(Some(1), &[4]).related(&d(Some(1), &[])));
        assert!(!d(Some(1), &[]).related(&d(Some(2), &[])));
        assert!(!d(None, &[]).related(&d(None, &[])), "an unresolved clock relates to nothing");
    }

    /// The pins with the register state `IQ` an internal port (no activity yet).
    fn with_state(mut p: Pins) -> Pins {
        p.internal.insert("IQ", Activity::UNKNOWN);
        p
    }

    fn sampling(clk_density: f32) -> RegSampling {
        RegSampling { clk_density, period: 1.0, data_period: 1.0, same_domain: false }
    }

    // An enable flop's next state (D & DE) | (IQ & !DE): set with u = P(D) P(DE), cleared with
    // v = P(!D) P(DE); duty u / (u + v) = P(D). With a clock among the inputs (no change
    // probabilities) the density is at most u v / (u + v) × clock.
    #[test]
    fn an_enable_flop_holds_its_state() {
        let p = pins(&[("D", 1e7, 0.5), ("DE", 1e7, 0.25)]);
        let (density, duty) = eval_reg_hold_activity(&f("(D & DE) | (IQ & !DE)"), Some("IQ"), Some("IQN"), &sampling(2e8), 1e9, &p).unwrap();
        assert_eq!(duty, 0.5);
        assert_eq!(density, 0.125 * 0.125 / 0.25 * 2e8);
        // never raised
        assert_eq!(eval_reg_hold_activity(&f("(D & DE) | (IQ & !DE)"), Some("IQ"), Some("IQN"), &sampling(2e8), 1e6, &p).unwrap().0, 1e6);
        // a state that never changes: IQ alone
        assert_eq!(eval_reg_hold_activity(&f("IQ"), Some("IQ"), Some("IQN"), &sampling(2e8), 1e6, &p), Some((0.0, 0.5)));
        // a plain flop: not a hold
        assert_eq!(eval_reg_hold_activity(&f("D"), Some("IQ"), Some("IQN"), &sampling(2e8), 1e6, &p), None);
    }

    // Rule (`evalRegLoadDensity`, OpenSTA 97072f9b): an enable flop LOADS D when DE is 1. D and DE
    // at duty 1/2 changing 0.1 per period: the loaded data changes between consecutive loads
    // 0.1 of the time (P(D & DE changes) 0.095, less the periods loading once with D at 1,
    // 0.025 each way, over the periods loading in both, 0.45), sampled in half the periods:
    // 0.1 / (0.5 + 0.5 × 0.2) per load, so one active edge per period gives 0.5 × 1/6 — where the
    // hold bound gives 0.25 × 0.25 / 0.5 × 2 = 0.25. Without a sampling period: the bound.
    #[test]
    fn an_enable_flop_samples_its_data_at_the_loads() {
        let p = with_state(sampled(&[("D", 0.1, 0.5), ("DE", 0.1, 0.5)]));
        let (density, duty) = eval_reg_hold_activity(&f("(D & DE) | (IQ & !DE)"), Some("IQ"), Some("IQN"), &sampling(2.0), 1.0, &p).unwrap();
        assert_eq!(duty, 0.5);
        assert!((density - 0.5 / 6.0).abs() < 1e-6, "{density}");
        let none = RegSampling { period: 0.0, ..sampling(2.0) };
        assert_eq!(eval_reg_hold_activity(&f("(D & DE) | (IQ & !DE)"), Some("IQ"), Some("IQN"), &none, 1.0, &p).unwrap().0, 0.25);
    }

    // Rule (`evalRegLoadDensity`): a toggle flop (IQ ^ T) changes at every active edge with T at
    // 1 — the density can be RAISED above the value on entry (0.3 per active edge, not 0.01).
    #[test]
    fn a_toggle_flop_changes_at_every_toggle() {
        let p = with_state(sampled(&[("T", 0.1, 0.3)]));
        let (density, _) = eval_reg_hold_activity(&f("IQ ^ T"), Some("IQ"), Some("IQN"), &sampling(2.0), 0.01, &p).unwrap();
        assert!((density - 0.3).abs() < 1e-6, "{density}");
    }

    const MACRO_LIB: &str = r#"library (t) {
      time_unit : "1ns"; capacitive_load_unit (1, pf);
      cell (mem) {
        pin (A) { direction : input; capacitance : 0.001; }
        pin (Q) { direction : output;
          timing () { related_pin : "A"; timing_sense : non_unate;
            cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.1"); }
            cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.1"); } }
        }
      }
      cell (inv) {
        pin (A) { direction : input; capacitance : 0.001; }
        pin (Y) { direction : output; function : "!A";
          timing () { related_pin : "A"; timing_sense : negative_unate;
            cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.1"); }
            cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.1"); } }
        }
      }
    }"#;

    /// Port a into a macro `m` (an arc A -> Q, no function), its Q into an inverter `u`.
    fn macro_chain() -> crate::netlist::Netlist {
        use crate::netlist::{Net, Netlist, PortDir};
        let pin = |i: usize, p: &str| Conn::Inst(i, p.into());
        Netlist {
            insts: vec![crate::netlist::inst("m", "mem"), crate::netlist::inst("u", "inv")],
            ports: vec![("a".into(), PortDir::Input), ("y".into(), PortDir::Output)],
            nets: vec![
                Net { name: "a".into(), pins: vec![pin(0, "A"), Conn::Port(0)] }.into(),
                Net { name: "q".into(), pins: vec![pin(0, "Q"), pin(1, "A")] }.into(),
                Net { name: "y".into(), pins: vec![pin(1, "Y"), Conn::Port(1)] }.into(),
            ],
        }
    }

    fn propagate(g: &Graph<'_>, min_period: f32, clk_period: Option<f32>) -> Activities {
        let n = g.vertices.len();
        let level = g.levels().unwrap();
        let (f, none, zero) = (vec![false; n], vec![None; n], vec![0.0; n]);
        let clk = vec![clk_period; n];
        let inp = ActivityInputs { level: &level, clock_source: &f, is_clock: &f, clock: &none, avg_rf_slew: &zero, clk_period: &clk, clk_network_period: &vec![None; n], constant: &vec![None; n], min_period, time_unit: 1e-9 };
        ensure_activities(g, &inp).unwrap()
    }

    // A macro's output with no function is seeded like a root (upstream OpenSTA cc9027d), so
    // its fanout sees the input activity, not nothing.
    #[test]
    fn a_func_less_output_is_seeded_like_an_input() {
        let libs = [crate::liberty::Library::read(&crate::liberty_parse::parse(MACRO_LIB).unwrap()).unwrap()];
        let nl = macro_chain();
        let g = Graph::build(&libs, &nl).unwrap();
        let act = propagate(&g, 1e-8, None);
        let at = |n: &str| act.pin[(0..g.vertices.len()).position(|v| g.vname(v) == n).unwrap()];
        let input = input_activity(1e-8, 1e-9);
        assert_eq!(at("m/Q"), Some(input));
        assert_eq!(at("u/Y").map(|a| (a.density, a.duty)), Some((input.density, 0.5)));
    }

    // The bound applies where the propagation sets a driver: one transition per launching
    // period. A change density never exceeds it, so the inverter reads a clock pin here (the sum:
    // its input's density, 1e8 / s) and is launched at 2e-8 s: bounded to 5e7; the seeded macro
    // output is not bounded.
    #[test]
    fn a_propagated_driver_is_bounded_by_its_launching_period() {
        let libs = [crate::liberty::Library::read(&crate::liberty_parse::parse(MACRO_LIB).unwrap()).unwrap()];
        let nl = macro_chain();
        let g = Graph::build(&libs, &nl).unwrap();
        let n = g.vertices.len();
        let at = |n: &str| (0..g.vertices.len()).position(|v| g.vname(v) == n).unwrap();
        let level = g.levels().unwrap();
        let (f, none, zero) = (vec![false; n], vec![None; n], vec![0.0; n]);
        let mut is_clock = f.clone();
        is_clock[at("u/A")] = true;
        let clk = vec![Some(2e-8); n];
        let inp = ActivityInputs { level: &level, clock_source: &f, is_clock: &is_clock, clock: &none, avg_rf_slew: &zero, clk_period: &clk, clk_network_period: &vec![None; n], constant: &none.iter().map(|_| None).collect::<Vec<_>>(), min_period: 0.0, time_unit: 1e-9 };
        let act = ensure_activities(&g, &inp).unwrap();
        let d = |v: &str| act.pin[at(v)].unwrap().density;
        assert_eq!((d("m/Q"), d("u/A")), (1e8, 1e8), "seeded, then a load: not bounded");
        assert_eq!(d("u/Y"), 1.0 / 2e-8);
    }

    // The propagation through registers settles: none is left after the passes.
    #[test]
    fn a_settled_propagation_does_not_warn() {
        let libs = [crate::liberty::Library::read(&crate::liberty_parse::parse(MACRO_LIB).unwrap()).unwrap()];
        let nl = macro_chain();
        let g = Graph::build(&libs, &nl).unwrap();
        assert!(!propagate(&g, 1e-8, None).not_converged);
        assert!(NOT_CONVERGED.ends_with(&format!("after {MAX_ACTIVITY_PASSES} passes.")));
    }

    // A register output whose function is any function of the state is queued with it.
    #[test]
    fn a_function_of_the_state_reads_the_state() {
        let lib = crate::liberty::Library::read(
            &crate::liberty_parse::parse(
                "library (l) { cell (dff) { ff (IQ, IQN) { next_state : \"D\"; clocked_on : \"CK\"; }
                 pin (D) { direction : input; } pin (CK) { direction : input; clock : true; } } }",
            )
            .unwrap(),
        )
        .unwrap();
        let seq = &lib.cells["dff"].seqs[0];
        assert!(reads_state(&f("IQ"), seq) && reads_state(&f("!IQ"), seq) && reads_state(&f("IQN & D"), seq));
        assert!(!reads_state(&f("D"), seq));
    }

    // A constant pin's activity is its value, with no density.
    #[test]
    fn a_constant_pin_does_not_switch() {
        assert_eq!(constant_activity(Some(true)), Some(Activity { density: 0.0, duty: 1.0, origin: Origin::Constant }));
        assert_eq!(constant_activity(Some(false)), Some(Activity { density: 0.0, duty: 0.0, origin: Origin::Constant }));
        assert_eq!(constant_activity(None), None);
    }

    // A gated clock changes only on clock edges: the enable's own changes add nothing.
    #[test]
    fn a_gated_clock_changes_only_on_clock_edges() {
        let a = gated_clock_activity(Activity::new(2e8, 0.5, Origin::Clock), Activity::new(1e7, 0.25, Origin::Propagated), 0.0);
        assert_eq!((a.density, a.duty, a.origin), (2e8 * 0.25, 0.125, Origin::Propagated));
    }

    // Rule (`Power::clockGateTestDuty` and the gated clock at the b6cfa691 pin, OpenSTA `58b6e7a`,
    // `3c86125`): the gate is on when its enable or any counted test enable is 1, independent:
    // enable 0.25 and one test enable at 0.5 give 1 - 0.75 * 0.5 = 0.625; a test enable that does
    // not count (floating) adds nothing; an enable duty past 1 is clamped.
    #[test]
    fn a_test_enable_keeps_the_gated_clock_running() {
        let clk = Activity::new(2e8, 0.5, Origin::Clock);
        let en = Activity::new(1e7, 0.25, Origin::Propagated);
        assert_eq!(clock_gate_test_duty(&[Some(0.5), None]), 0.5);
        assert_eq!(clock_gate_test_duty(&[Some(0.5), Some(0.5)]), 0.75);
        assert_eq!(clock_gate_test_duty(&[None]), 0.0);
        let a = gated_clock_activity(clk, en, clock_gate_test_duty(&[Some(0.5)]));
        assert_eq!((a.density, a.duty), (2e8 * 0.625, 0.5 * 0.625));
        let over = gated_clock_activity(clk, Activity::new(1e7, 1.5, Origin::Propagated), 0.0);
        assert_eq!(over.duty, 0.5, "the enable's duty clamped to 1");
    }

    /// Cells whose power groups' `when` name their OUTPUT pins (own values, the rules of OpenSTA
    /// `9b2492c` / `618fc25` / `99ef3ac` / `69f3312`).
    const WHEN_LIB: &str = r#"library (w) {
      time_unit : "1ns"; capacitive_load_unit (1, pf); leakage_power_unit : "1nW";
      cell (inv_ow) {
        leakage_power () { when : "!A & Y"; value : 2.0; }
        leakage_power () { when : "A & !Y"; value : 6.0; }
        leakage_power () { value : 20.0; }
        pin (A) { direction : input; capacitance : 0.001; }
        pin (Y) { direction : output; function : "!A"; } }
      cell (and_part) {
        leakage_power () { when : "A & B"; value : 8.0; }
        leakage_power () { value : 4.0; }
        pin (A) { direction : input; capacitance : 0.001; }
        pin (B) { direction : input; capacitance : 0.001; }
        pin (Y) { direction : output; function : "A & B"; } }
      cell (buf_zero) {
        cell_leakage_power : 9.0;
        leakage_power () { when : "!A"; value : 0.0; }
        leakage_power () { when : "A"; value : 3.0; }
        pin (A) { direction : input; capacitance : 0.001; }
        pin (Y) { direction : output; function : "A"; } }
      cell (chain2) {
        leakage_power () { when : "A & Y2"; value : 5.0; }
        leakage_power () { when : "!A & Y2"; value : 3.0; }
        leakage_power () { value : 0.0; }
        pin (A) { direction : input; capacitance : 0.001; }
        pin (Y1) { direction : output; function : "A"; }
        pin (Y2) { direction : output; function : "!Y1"; } }
      cell (buf_held) {
        leakage_power () { when : "Y"; value : 7.0; }
        leakage_power () { value : 1.5; }
        pin (A) { direction : input; capacitance : 0.001; }
        pin (Y) { direction : output; function : "A"; } }
      cell (inv_int) {
        pin (A) { direction : input; capacitance : 0.001;
          internal_power () { when : "A & Y"; rise_power (scalar) { values ("50.0"); } fall_power (scalar) { values ("50.0"); } } }
        pin (Y) { direction : output; function : "!A"; } }
    }"#;

    // Rules (`Power::whenBdd` and `findLeakagePower` at the b6cfa691 pin): a `when` naming an
    // output reads the output's function (iterated: Y2 = !Y1 = !A), not the output pin's activity
    // as an independent signal; an output the simulation holds keeps its constant; a state of zero
    // leakage counts as covered; the states no `when` covers take the group without a `when`, else
    // the cell leakage. Inputs at duty 0.5 (nW): inv_ow 0.5*2 + 0.5*6 = 4; and_part 0.25*8 +
    // 0.75*4 = 5; buf_zero 0.5*3 = 1.5 (no cell leakage added); chain2 0.5*3 = 1.5; buf_held, Y
    // held at 0: 1.5. An input group whose `when` is never true (A & !A) has no internal power.
    #[test]
    fn a_when_naming_an_output_reads_the_outputs_function() {
        use crate::netlist::{Net, Netlist, PortDir};
        let libs = [crate::liberty::Library::read(&crate::liberty_parse::parse(WHEN_LIB).unwrap()).unwrap()];
        let cells = [("u_inv", "inv_ow"), ("u_and", "and_part"), ("u_buf", "buf_zero"), ("u_chain", "chain2"), ("u_held", "buf_held"), ("u_int", "inv_int")];
        let pin = |i: usize, p: &str| Conn::Inst(i, p.into());
        let mut nets: Vec<std::sync::Arc<Net>> = vec![
            Net { name: "a".into(), pins: vec![Conn::Port(0), pin(0, "A"), pin(1, "A"), pin(2, "A"), pin(3, "A"), pin(4, "A"), pin(5, "A")] }.into(),
            Net { name: "b".into(), pins: vec![Conn::Port(1), pin(1, "B")] }.into(),
        ];
        for (i, out) in [(0, "Y"), (1, "Y"), (2, "Y"), (3, "Y1"), (3, "Y2"), (4, "Y"), (5, "Y")] {
            nets.push(Net { name: format!("n{i}{out}"), pins: vec![pin(i, out)] }.into());
        }
        let nl = Netlist { insts: cells.iter().map(|(n, c)| crate::netlist::inst(*n, *c)).collect(), ports: vec![("a".into(), PortDir::Input), ("b".into(), PortDir::Input)], nets };
        let g = Graph::build(&libs, &nl).unwrap();
        let n = g.vertices.len();
        let at = |name: &str| (0..n).position(|v| g.vname(v) == name).unwrap();
        let level = g.levels().unwrap();
        let (f, none) = (vec![false; n], vec![None; n]);
        let mut constant = vec![None; n];
        constant[at("u_held/Y")] = Some(false);
        let inp = ActivityInputs { level: &level, clock_source: &f, is_clock: &f, clock: &none, avg_rf_slew: &vec![0.0; n], clk_period: &vec![None; n], clk_network_period: &vec![None; n], constant: &constant, min_period: 1e-8, time_unit: 1e-9 };
        let act = ensure_activities(&g, &inp).unwrap();
        let constants = HashMap::from([("u_held/Y".to_string(), false)]);
        let pw = PowerInputs { constants: &constants, ideal_clock_slew: &vec![None; n], load_cap: &vec![0.0; n], link_libs: &libs };
        let powers = inst_powers(&g, &inp, &act, &pw).unwrap();
        let nw = |i: usize| f64::from(powers[i].unwrap().leakage) * 1e9;
        for (i, want) in [(0, 4.0), (1, 5.0), (2, 1.5), (3, 1.5), (4, 1.5)] {
            assert!((nw(i) - want).abs() < 1e-6, "{}: {} nW, want {want}", cells[i].0, nw(i));
        }
        assert_eq!(powers[5].unwrap().internal, 0.0, "the when A & Y never holds on an inverter");
    }

    // A propagated driver's density is at most one transition per launching period, two on a
    // clock pin. Rule (`maxPropagatedDensity` at the b6cfa691 pin, OpenSTA `4a7cdc0`): with no
    // launching clock the period is one time unit (here 1 ns: 1e9 per second), not unbounded.
    #[test]
    fn propagated_density_is_bounded_by_the_launching_period() {
        assert_eq!(max_propagated_density(1e-8, false, 1e-9), 1e8);
        assert_eq!(max_propagated_density(1e-8, true, 1e-9), 2e8);
        assert_eq!(max_propagated_density(4.0, false, 1e-9), 0.25);
        assert_eq!(max_propagated_density(0.0, false, 1e-9), 1e9);
        assert_eq!(max_propagated_density(0.0, true, 1e-12), 2e12);
    }

    // Rule (`setActivityCheck` at the b6cfa691 pin, OpenSTA `604820b` / `55d8e4c` / `9514037`):
    // the 1/slew bound applies to a PROPAGATED activity on a DRIVER only, after the period bound,
    // at the pin's mean rise/fall slew; the last pin it limits is kept for warning STA-2403. Every
    // pin at slew 1 us (1/slew 1e6) and input density 1e7: the seeded macro output and the
    // inverter's input (a load) keep 1e7, the inverter's output is limited to 1e6. (Before: every
    // pin was bounded by its own least slew, so the seeded output was 1e6 too.)
    #[test]
    fn only_a_propagated_driver_is_bounded_by_its_slew() {
        let libs = [crate::liberty::Library::read(&crate::liberty_parse::parse(MACRO_LIB).unwrap()).unwrap()];
        let nl = macro_chain();
        let g = Graph::build(&libs, &nl).unwrap();
        let n = g.vertices.len();
        let at = |n: &str| (0..g.vertices.len()).position(|v| g.vname(v) == n).unwrap();
        let level = g.levels().unwrap();
        let (f, none, slew) = (vec![false; n], vec![None; n], vec![1e-6f32; n]);
        let inp = ActivityInputs { level: &level, clock_source: &f, is_clock: &f, clock: &none, avg_rf_slew: &slew, clk_period: &vec![None; n], clk_network_period: &vec![None; n], constant: &vec![None; n], min_period: 1e-8, time_unit: 1e-9 };
        let act = ensure_activities(&g, &inp).unwrap();
        let d = |v: &str| act.pin[at(v)].unwrap().density;
        assert_eq!((d("m/Q"), d("u/A")), (1e7, 1e7), "seeded, then a load: not bounded by the slew");
        assert_eq!(d("u/Y"), 1e6);
        assert_eq!(act.slew_limited_pin, Some(at("u/Y")));
        assert_eq!(slew_limit_warning("u/Y"), "[WARNING STA-2403] propagated activity limited to 1/slew on some pins, e.g. u/Y.");
        // the mean of the max slews, an ideal clock's slew instead
        assert_eq!(avg_rf_slew(&[[1.0, 2.0], [3.0, 5.0]], None), 3.5);
        assert_eq!(avg_rf_slew(&[[1.0, 2.0], [3.0, 5.0]], Some([0.5, 1.5])), 1.0);
    }

    // The sensitizing duty of A in A&B is B's duty.
    #[test]
    fn the_diff_duty_is_the_sensitizing_probability() {
        let p = pins(&[("A", 1e7, 0.5), ("B", 2e7, 0.25)]);
        assert_eq!(eval_diff_duty(&f("A & B"), "A", None, &p), 0.25);
    }

    // With a `when`, the sensitizing duty while it holds (upstream OpenSTA cc9027d): an XOR is
    // always sensitive to A, so A's groups `when : B` and `when : !B` split it by B's duty.
    #[test]
    fn the_diff_duty_is_weighed_by_the_when() {
        let p = pins(&[("A", 1e7, 0.5), ("B", 2e7, 0.25)]);
        assert_eq!(eval_diff_duty(&f("A ^ B"), "A", None, &p), 1.0);
        assert_eq!(eval_diff_duty(&f("A ^ B"), "A", Some(&f("B")), &p), 0.25);
        assert_eq!(eval_diff_duty(&f("A ^ B"), "A", Some(&f("!B")), &p), 0.75);
        // a `when` over a port the function does not name
        let p = pins(&[("A", 1e7, 0.5), ("B", 2e7, 0.25), ("C", 1e7, 0.5)]);
        assert_eq!(eval_diff_duty(&f("A & B"), "A", Some(&f("C")), &p), 0.125);
    }

    /// Registers, enable flops, clock gates (one with a test enable), xor, and, a tie cell — the
    /// cells of the reference's clock gated register tests, with scalar timing.
    const SAMPLE_LIB: &str = r#"library (p6) {
  delay_model : table_lookup;
  time_unit : "1ns"; voltage_unit : "1V"; current_unit : "1mA"; capacitive_load_unit (1, pf);
  leakage_power_unit : "1nW"; pulling_resistance_unit : "1kohm";
  nom_voltage : 1.8; nom_temperature : 25; nom_process : 1;
  default_inout_pin_cap : 0.001; default_input_pin_cap : 0.001; default_output_pin_cap : 0;
  input_threshold_pct_rise : 50; input_threshold_pct_fall : 50; output_threshold_pct_rise : 50; output_threshold_pct_fall : 50;
  slew_lower_threshold_pct_rise : 20; slew_lower_threshold_pct_fall : 20; slew_upper_threshold_pct_rise : 80; slew_upper_threshold_pct_fall : 80;
  cell (dfxtp) { area : 4;
    ff (IQ, IQN) { clocked_on : "CLK"; next_state : "D"; }
    pin (CLK) { direction : input; clock : true; capacitance : 0.001; }
    pin (D) { direction : input; capacitance : 0.001;
      timing () { related_pin : "CLK"; timing_type : setup_rising; rise_constraint (scalar) { values ("0.05"); } fall_constraint (scalar) { values ("0.05"); } }
      timing () { related_pin : "CLK"; timing_type : hold_rising; rise_constraint (scalar) { values ("0.01"); } fall_constraint (scalar) { values ("0.01"); } } }
    pin (Q) { direction : output; function : "IQ";
      timing () { related_pin : "CLK"; timing_type : rising_edge; timing_sense : non_unate;
        cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
        cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } } } }
  cell (dfxbp) { area : 5;
    ff (IQ, IQN) { clocked_on : "CLK"; next_state : "D"; }
    pin (CLK) { direction : input; clock : true; capacitance : 0.001; }
    pin (D) { direction : input; capacitance : 0.001;
      timing () { related_pin : "CLK"; timing_type : setup_rising; rise_constraint (scalar) { values ("0.05"); } fall_constraint (scalar) { values ("0.05"); } } }
    pin (Q) { direction : output; function : "IQ";
      timing () { related_pin : "CLK"; timing_type : rising_edge; timing_sense : non_unate;
        cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
        cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } } }
    pin (Q_N) { direction : output; function : "IQN";
      timing () { related_pin : "CLK"; timing_type : rising_edge; timing_sense : non_unate;
        cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
        cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } } } }
  cell (edfxtp) { area : 6;
    ff (IQ, IQN) { clocked_on : "CLK"; next_state : "(D&DE) | (IQ&!DE)"; }
    pin (CLK) { direction : input; clock : true; capacitance : 0.001; }
    pin (D) { direction : input; capacitance : 0.001;
      timing () { related_pin : "CLK"; timing_type : setup_rising; rise_constraint (scalar) { values ("0.05"); } fall_constraint (scalar) { values ("0.05"); } } }
    pin (DE) { direction : input; capacitance : 0.001;
      timing () { related_pin : "CLK"; timing_type : setup_rising; rise_constraint (scalar) { values ("0.05"); } fall_constraint (scalar) { values ("0.05"); } } }
    pin (Q) { direction : output; function : "IQ";
      timing () { related_pin : "CLK"; timing_type : rising_edge; timing_sense : non_unate;
        cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
        cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } } } }
  cell (jkff) { area : 6;
    ff (IQ, IQN) { clocked_on : "CLK"; next_state : "(J&!IQ) | (!K&IQ)"; }
    pin (CLK) { direction : input; clock : true; capacitance : 0.001; }
    pin (J) { direction : input; capacitance : 0.001;
      timing () { related_pin : "CLK"; timing_type : setup_rising; rise_constraint (scalar) { values ("0.05"); } fall_constraint (scalar) { values ("0.05"); } } }
    pin (K) { direction : input; capacitance : 0.001;
      timing () { related_pin : "CLK"; timing_type : setup_rising; rise_constraint (scalar) { values ("0.05"); } fall_constraint (scalar) { values ("0.05"); } } }
    pin (Q) { direction : output; function : "IQ";
      timing () { related_pin : "CLK"; timing_type : rising_edge; timing_sense : non_unate;
        cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
        cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } } } }
  cell (dlclkp) { area : 8; clock_gating_integrated_cell : "latch_posedge";
    pin (CLK) { direction : input; clock : true; clock_gate_clock_pin : true; capacitance : 0.001; }
    pin (GATE) { direction : input; clock_gate_enable_pin : true; capacitance : 0.001;
      timing () { related_pin : "CLK"; timing_type : setup_rising; rise_constraint (scalar) { values ("0.05"); } fall_constraint (scalar) { values ("0.05"); } } }
    pin (GCLK) { direction : output; clock_gate_out_pin : true;
      timing () { related_pin : "CLK"; timing_sense : positive_unate;
        cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
        cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } } } }
  cell (sdlclkp) { area : 9; clock_gating_integrated_cell : "latch_posedge_precontrol";
    pin (CLK) { direction : input; clock : true; clock_gate_clock_pin : true; capacitance : 0.001; }
    pin (GATE) { direction : input; clock_gate_enable_pin : true; capacitance : 0.001;
      timing () { related_pin : "CLK"; timing_type : setup_rising; rise_constraint (scalar) { values ("0.05"); } fall_constraint (scalar) { values ("0.05"); } } }
    pin (SCE) { direction : input; clock_gate_test_pin : true; capacitance : 0.001;
      timing () { related_pin : "CLK"; timing_type : setup_rising; rise_constraint (scalar) { values ("0.05"); } fall_constraint (scalar) { values ("0.05"); } } }
    pin (GCLK) { direction : output; clock_gate_out_pin : true;
      timing () { related_pin : "CLK"; timing_sense : positive_unate;
        cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
        cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } } } }
  cell (xor2) { area : 2;
    pin (A) { direction : input; capacitance : 0.001; } pin (B) { direction : input; capacitance : 0.001; }
    pin (X) { direction : output; function : "A^B";
      timing () { related_pin : "A"; timing_sense : non_unate;
        cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
        cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } }
      timing () { related_pin : "B"; timing_sense : non_unate;
        cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
        cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } } } }
  cell (and2) { area : 2;
    pin (A) { direction : input; capacitance : 0.001; } pin (B) { direction : input; capacitance : 0.001; }
    pin (X) { direction : output; function : "A&B";
      timing () { related_pin : "A"; timing_sense : positive_unate;
        cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
        cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } }
      timing () { related_pin : "B"; timing_sense : positive_unate;
        cell_rise (scalar) { values ("0.1"); } rise_transition (scalar) { values ("0.05"); }
        cell_fall (scalar) { values ("0.1"); } fall_transition (scalar) { values ("0.05"); } } } }
  cell (conb) { area : 1;
    pin (HI) { direction : output; function : "1"; }
    pin (LO) { direction : output; function : "0"; } }
}"#;

    /// A netlist of `(instance, cell, [(port, net)])`, each port a net of its name.
    /// `(instance, cell, [(port, net)])`.
    type InstSpec<'s> = (&'s str, &'s str, &'s [(&'s str, &'s str)]);

    fn sample_design(ports: &[(&str, crate::netlist::PortDir)], insts: &[InstSpec<'_>]) -> crate::netlist::Netlist {
        use crate::netlist::{Net, Netlist};
        let mut nets: Vec<Net> = Vec::new();
        let at = |nets: &mut Vec<Net>, name: &str| match nets.iter().position(|n| n.name == name) {
            Some(k) => k,
            None => {
                nets.push(Net { name: name.into(), pins: Vec::new() });
                nets.len() - 1
            }
        };
        for (k, (_, _, conns)) in insts.iter().enumerate() {
            for (port, net) in conns.iter() {
                let n = at(&mut nets, net);
                nets[n].pins.push(Conn::Inst(k, (*port).into()));
            }
        }
        for (k, (port, _)) in ports.iter().enumerate() {
            let n = at(&mut nets, port);
            nets[n].pins.push(Conn::Port(k));
        }
        Netlist {
            insts: insts.iter().map(|(n, c, _)| crate::netlist::inst(*n, *c)).collect(),
            ports: ports.iter().map(|(p, d)| ((*p).into(), *d)).collect(),
            nets: nets.into_iter().map(Into::into).collect(),
        }
    }

    /// The propagation with the timer's inputs: arrivals for `findClk`, the clock network, the
    /// simulation's constants, ideal clocks of the given `(port, period)`s, no slew bound.
    fn sample_activities(nl: &crate::netlist::Netlist, clocks: &[(&str, f32)]) -> HashMap<String, Activity> {
        use crate::sdc::{Clock, Sdc};
        let libs = [crate::liberty::Library::read(&crate::liberty_parse::parse(SAMPLE_LIB).unwrap()).unwrap()];
        let mut g = Graph::build(&libs, nl).unwrap();
        g.find_delays(&HashMap::new(), None).unwrap();
        let sdc = Sdc { clocks: clocks.iter().map(|(p, t)| Clock::new(p, *t, p, false)).collect(), input_delays: vec![], output_delays: vec![], path_delays: vec![] };
        let mut s = crate::search::Search::in_graph_order(&g, &sdc);
        s.find_arrivals().unwrap();
        let n = g.vertices.len();
        let level = g.levels().unwrap();
        let clock_source: Vec<bool> = (0..n).map(|v| clocks.iter().any(|(p, _)| g.vname(v) == *p)).collect();
        let is_clock: Vec<bool> = (0..n).map(|v| s.is_clock(v)).collect();
        let clock: Vec<Option<Activity>> = (0..n).map(|v| if is_clock[v] { s.find_clk(v).map(|c| clock_activity(c.period, c.waveform[0], c.waveform[1])) } else { None }).collect();
        let clk_period: Vec<Option<f32>> = (0..n).map(|v| s.find_clk(v).map(|c| c.period)).collect();
        let clk_network_period = crate::search::clock_network_periods(&g, &sdc);
        let (consts, _) = crate::sim::constants(&libs, nl, &[], &HashMap::new(), &HashMap::new()).unwrap();
        let constant: Vec<Option<bool>> = (0..n).map(|v| consts.get(&g.vname(v)).copied()).collect();
        let min_period = clocks.iter().map(|c| c.1).fold(f32::INFINITY, f32::min);
        let inp = ActivityInputs { level: &level, clock_source: &clock_source, is_clock: &is_clock, clock: &clock, avg_rf_slew: &vec![0.0; n], clk_period: &clk_period, clk_network_period: &clk_network_period, constant: &constant, min_period, time_unit: 1e-9 };
        let act = ensure_activities(&g, &inp).unwrap();
        (0..n).filter_map(|v| act.pin[v].map(|a| (g.vname(v), a))).collect()
    }

    /// Each `(pin, density, duty)` as the reference prints it (`get_property activity`: the
    /// density to six digits): within that rounding.
    fn assert_activities(act: &HashMap<String, Activity>, want: &[(&str, f32, f32)]) {
        for &(pin, density, duty) in want {
            let a = act.get(pin).unwrap_or_else(|| panic!("{pin} has no activity"));
            assert!((a.density - density).abs() <= 1e-5 * density.max(1.0), "{pin}: density {} want {density}", a.density);
            assert!((a.duty - duty).abs() <= 1e-6, "{pin}: duty {} want {duty}", a.duty);
        }
    }

    use crate::netlist::PortDir::{Input as In, Output as Out};

    // Rule (OpenSTA 97072f9b, the reference's power_gated_reg_pipeline cases, values from the
    // b6cfa691 reference on this library with the default input activity, 0.1 per 1 ns): behind
    // a clock gate on `en` (gated clock 1e9 / s) a register samples random port data in half the
    // periods (8.33e7); the registers after it on the same gate see every change (8.33e7 again,
    // not fewer); through an xor with a port the data is taken as synchronous (1.67e8, 2.33e8).
    #[test]
    fn registers_behind_one_clock_gate_see_every_change_of_each_other() {
        let nl = sample_design(
            &[("clk", In), ("x", In), ("en", In), ("s", In), ("g", Out), ("h", Out)],
            &[
                ("icg", "dlclkp", &[("CLK", "clk"), ("GATE", "en"), ("GCLK", "gclk")]),
                ("g0", "dfxtp", &[("CLK", "gclk"), ("D", "x"), ("Q", "r1")]),
                ("g1", "dfxtp", &[("CLK", "gclk"), ("D", "r1"), ("Q", "r2")]),
                ("g2", "dfxtp", &[("CLK", "gclk"), ("D", "r2"), ("Q", "g")]),
                ("c0", "dfxtp", &[("CLK", "gclk"), ("D", "x"), ("Q", "c1")]),
                ("x0", "xor2", &[("A", "c1"), ("B", "s"), ("X", "cx0")]),
                ("cc1", "dfxtp", &[("CLK", "gclk"), ("D", "cx0"), ("Q", "c2")]),
                ("x1", "xor2", &[("A", "c2"), ("B", "s"), ("X", "cx1")]),
                ("cc2", "dfxtp", &[("CLK", "gclk"), ("D", "cx1"), ("Q", "h")]),
            ],
        );
        let act = sample_activities(&nl, &[("clk", 1e-9)]);
        assert_activities(
            &act,
            &[("icg/GCLK", 1e9, 0.25), ("g0/Q", 8.33333e7, 0.5), ("g1/Q", 8.33333e7, 0.5), ("g2/Q", 8.33333e7, 0.5), ("c0/Q", 8.33333e7, 0.5), ("x0/X", 1.66667e8, 0.5), ("cc1/Q", 1.66667e8, 0.5), ("x1/X", 2.33333e8, 0.5), ("cc2/Q", 2.33333e8, 0.5)],
        );
    }

    // Rule (`clockDomain`, `related`): nested clock gates on en then m give the inner registers
    // the enables {en, m}, the outer ones {en}: they share en, so each samples the other's data
    // as synchronous — g1 (en) sees all of g2's (en & m) changes (6.25e7), g2b all of g1b's.
    #[test]
    fn nested_clock_gates_share_their_outer_enable() {
        let nl = sample_design(
            &[("clk", In), ("x", In), ("en", In), ("m", In), ("q3", Out), ("q4", Out)],
            &[
                ("icg1", "dlclkp", &[("CLK", "clk"), ("GATE", "en"), ("GCLK", "gclk1")]),
                ("icg2", "dlclkp", &[("CLK", "gclk1"), ("GATE", "m"), ("GCLK", "gclk2")]),
                ("g2", "dfxtp", &[("CLK", "gclk2"), ("D", "x"), ("Q", "b3")]),
                ("g1", "dfxtp", &[("CLK", "gclk1"), ("D", "b3"), ("Q", "q3")]),
                ("g1b", "dfxtp", &[("CLK", "gclk1"), ("D", "x"), ("Q", "b4")]),
                ("g2b", "dfxtp", &[("CLK", "gclk2"), ("D", "b4"), ("Q", "q4")]),
            ],
        );
        let act = sample_activities(&nl, &[("clk", 1e-9)]);
        assert_activities(&act, &[("icg1/GCLK", 1e9, 0.25), ("icg2/GCLK", 5e8, 0.125), ("g2/Q", 6.25e7, 0.5), ("g1/Q", 6.25e7, 0.5), ("g1b/Q", 8.33333e7, 0.5), ("g2b/Q", 8.33333e7, 0.5)]);
    }

    // Rule (`clockDomain` ends at a port; `dataPeriod`): a 4 ns register fed by a 1 ns one is in
    // another domain and samples it as random data at the 1 ns period (6.25e7).
    #[test]
    fn a_register_on_a_slower_clock_samples_random_data() {
        let nl = sample_design(
            &[("clka", In), ("clkb", In), ("x", In), ("qb", Out)],
            &[("pa", "dfxtp", &[("CLK", "clka"), ("D", "x"), ("Q", "qa")]), ("pb", "dfxtp", &[("CLK", "clkb"), ("D", "qa"), ("Q", "qb")])],
        );
        let act = sample_activities(&nl, &[("clka", 1e-9), ("clkb", 4e-9)]);
        assert_activities(&act, &[("pa/Q", 1e8, 0.5), ("pb/Q", 6.25e7, 0.5)]);
    }

    // Rule (`clockDomain`, `rootDrivers`): a clock gate's TEST enable is left out of the domain,
    // and a constant (the tie cell) is no root driver, so gates sharing only a scan enable port or
    // a tie relate nothing: s2 and t2 sample s1's and t1's data as random (8.82e7, 7.14e7), not
    // as synchronous; nor do u5 and u6, whose enables are each ANDed with one tie-high (7.14e7).
    // The scan enable still opens the gate (1.5e9).
    #[test]
    fn a_shared_test_enable_or_tie_relates_no_registers() {
        let nl = sample_design(
            &[("clk", In), ("x", In), ("en1", In), ("en2", In), ("se", In), ("q1", Out), ("q2", Out), ("qn", Out), ("q3", Out)],
            &[
                ("icg1", "sdlclkp", &[("CLK", "clk"), ("GATE", "en1"), ("SCE", "se"), ("GCLK", "gclk1")]),
                ("icg2", "sdlclkp", &[("CLK", "clk"), ("GATE", "en2"), ("SCE", "se"), ("GCLK", "gclk2")]),
                ("s1", "dfxtp", &[("CLK", "gclk1"), ("D", "x"), ("Q", "b1")]),
                ("s2", "dfxtp", &[("CLK", "gclk2"), ("D", "b1"), ("Q", "q1")]),
                ("tie", "conb", &[("LO", "lo")]),
                ("icg3", "sdlclkp", &[("CLK", "clk"), ("GATE", "en1"), ("SCE", "lo"), ("GCLK", "gclk3")]),
                ("icg4", "sdlclkp", &[("CLK", "clk"), ("GATE", "en2"), ("SCE", "lo"), ("GCLK", "gclk4")]),
                ("t1", "dfxtp", &[("CLK", "gclk3"), ("D", "x"), ("Q", "b2")]),
                ("t2", "dfxbp", &[("CLK", "gclk4"), ("D", "b2"), ("Q", "q2"), ("Q_N", "qn")]),
                ("tieh", "conb", &[("HI", "hi")]),
                ("ga5", "and2", &[("A", "en1"), ("B", "hi"), ("X", "a5")]),
                ("ga6", "and2", &[("A", "en2"), ("B", "hi"), ("X", "a6")]),
                ("icg5", "dlclkp", &[("CLK", "clk"), ("GATE", "a5"), ("GCLK", "gclk5")]),
                ("icg6", "dlclkp", &[("CLK", "clk"), ("GATE", "a6"), ("GCLK", "gclk6")]),
                ("u5", "dfxtp", &[("CLK", "gclk5"), ("D", "x"), ("Q", "b5")]),
                ("u6", "dfxtp", &[("CLK", "gclk6"), ("D", "b5"), ("Q", "q3")]),
            ],
        );
        let act = sample_activities(&nl, &[("clk", 1e-9)]);
        assert_activities(
            &act,
            &[("icg1/GCLK", 1.5e9, 0.375), ("s1/Q", 9.375e7, 0.5), ("s2/Q", 8.82353e7, 0.5), ("icg3/GCLK", 1e9, 0.25), ("t1/Q", 8.33333e7, 0.5), ("t2/Q", 7.14286e7, 0.5), ("t2/Q_N", 7.14286e7, 0.5), ("ga5/X", 1e8, 0.5), ("icg5/GCLK", 1e9, 0.25), ("u5/Q", 8.33333e7, 0.5), ("u6/Q", 7.14286e7, 0.5)],
        );
    }


    // Rule (`evalRegLoadDensity` with the sample domains, values from the b6cfa691 reference): a
    // chain of enable flops on one enable samples random port data at half the loads, and each
    // later stage (same clock, same enable root) sees every change of the one before (8.33e7).
    #[test]
    fn enable_flops_on_one_enable_see_every_change_of_each_other() {
        let nl = sample_design(
            &[("clk", In), ("x", In), ("en", In), ("q", Out)],
            &[
                ("e0", "edfxtp", &[("CLK", "clk"), ("D", "x"), ("DE", "en"), ("Q", "p1")]),
                ("e1", "edfxtp", &[("CLK", "clk"), ("D", "p1"), ("DE", "en"), ("Q", "p2")]),
                ("e2", "edfxtp", &[("CLK", "clk"), ("D", "p2"), ("DE", "en"), ("Q", "p3")]),
                ("e3", "edfxtp", &[("CLK", "clk"), ("D", "p3"), ("DE", "en"), ("Q", "q")]),
            ],
        );
        let act = sample_activities(&nl, &[("clk", 1e-9)]);
        assert_activities(&act, &[("e0/Q", 8.33334e7, 0.5), ("e1/Q", 8.33334e7, 0.5), ("e2/Q", 8.33334e7, 0.5), ("e3/Q", 8.33335e7, 0.5)]);
    }

    // Rule (`regSampleDomain`: the root drivers of the inputs that HOLD the state are enables):
    // rb loads on en & m, ra on en — they share the root en, so ra samples rb's data as
    // synchronous (6.25e7) and rb2 ra2's (8.33e7).
    #[test]
    fn enable_flops_sharing_an_enable_root_are_related() {
        let nl = sample_design(
            &[("clk", In), ("x", In), ("en", In), ("m", In), ("q1", Out), ("q2", Out)],
            &[
                ("ea", "and2", &[("A", "en"), ("B", "m"), ("X", "en_m")]),
                ("rb", "edfxtp", &[("CLK", "clk"), ("D", "x"), ("DE", "en_m"), ("Q", "b1")]),
                ("ra", "edfxtp", &[("CLK", "clk"), ("D", "b1"), ("DE", "en"), ("Q", "q1")]),
                ("ra2", "edfxtp", &[("CLK", "clk"), ("D", "x"), ("DE", "en"), ("Q", "b2")]),
                ("rb2", "edfxtp", &[("CLK", "clk"), ("D", "b2"), ("DE", "en_m"), ("Q", "q2")]),
            ],
        );
        let act = sample_activities(&nl, &[("clk", 1e-9)]);
        assert_activities(&act, &[("ea/X", 9.5e7, 0.25), ("rb/Q", 6.25e7, 0.5), ("ra/Q", 6.25e7, 0.5), ("ra2/Q", 8.33334e7, 0.5), ("rb2/Q", 8.33334e7, 0.5)]);
    }


    // Rule (`evalBddChangeProbs` over the DATA's period; `regSampleDomain`): s0 on a 4 ns clock
    // loads port data whose changes are counted per 4 ns (its own period), not per the fastest
    // clock's 1 ns (5.56e7); f2 loads on en2 the data f1 loaded on en1 — independent enable
    // roots, not related: random data (7.14e7).
    #[test]
    fn enable_flops_sample_over_their_data_period_and_own_enables() {
        let nl = sample_design(
            &[("clka", In), ("clkb", In), ("x", In), ("en", In), ("en1", In), ("en2", In), ("qa", Out), ("qs", Out), ("q2", Out)],
            &[
                ("pa", "dfxtp", &[("CLK", "clka"), ("D", "x"), ("Q", "qa")]),
                ("s0", "edfxtp", &[("CLK", "clkb"), ("D", "x"), ("DE", "en"), ("Q", "qs")]),
                ("f1", "edfxtp", &[("CLK", "clka"), ("D", "x"), ("DE", "en1"), ("Q", "b1")]),
                ("f2", "edfxtp", &[("CLK", "clka"), ("D", "b1"), ("DE", "en2"), ("Q", "q2")]),
            ],
        );
        let act = sample_activities(&nl, &[("clka", 1e-9), ("clkb", 4e-9)]);
        assert_activities(&act, &[("pa/Q", 1e8, 0.5), ("s0/Q", 5.55556e7, 0.5), ("f1/Q", 8.33334e7, 0.5), ("f2/Q", 7.14286e7, 0.5)]);
    }


    // Rule (`evalRegLoadDensity`: a load after an odd number of toggles changes the state when
    // the data does NOT differ): a JK flop toggles on J & K (1/4), loads J on J != K (1/2) and
    // holds otherwise; the reference's density is 3.81e8 per 1e9 active edges.
    #[test]
    fn a_jk_flop_mixes_toggles_and_loads() {
        let nl = sample_design(&[("clk", In), ("j", In), ("k", In), ("q", Out)], &[("r", "jkff", &[("CLK", "clk"), ("J", "j"), ("K", "k"), ("Q", "q")])]);
        let act = sample_activities(&nl, &[("clk", 1e-9)]);
        assert_activities(&act, &[("r/Q", 3.80952e8, 0.5)]);
    }

}
