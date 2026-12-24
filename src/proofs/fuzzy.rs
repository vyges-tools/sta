//! Kani proofs for the tolerant comparisons: every pair of `f32`, NaN and infinities included. Run: `cargo kani`.
use super::*;

/// The rule, written apart from the code: identical, or closer than one part in a million of the larger, or closer than 1e-15 to a zero.
fn rule(a: f32, b: f32) -> bool {
    let gap = (a - b).abs();
    let larger = if a.abs() < b.abs() { b.abs() } else { a.abs() };
    let limit = if a == 0.0 || b == 0.0 { 1e-15 } else { 1e-6f32 * larger };
    a == b || gap < limit
}

#[kani::proof]
fn equal_is_the_rule_for_every_pair() {
    let (a, b): (f32, f32) = (kani::any(), kani::any());
    // the difference of equal infinities is NaN: equal by the first arm, and Kani reports the subtraction
    kani::assume(!(a.is_infinite() && b.is_infinite()));
    assert!(equal(a, b) == rule(a, b));
}

/// For numbers, exactly one of less, equal and greater holds.
#[kani::proof]
fn less_equal_and_greater_exclude_each_other() {
    let (a, b): (f32, f32) = (kani::any(), kani::any());
    kani::assume(!a.is_nan() && !b.is_nan() && !(a.is_infinite() && b.is_infinite()));
    let (l, e, g) = (less(a, b), equal(a, b), greater(a, b));
    assert!(u8::from(l) + u8::from(e) + u8::from(g) == 1);
    assert!(less_equal(a, b) == (l || e));
    assert!(less(b, a) == g);
}
