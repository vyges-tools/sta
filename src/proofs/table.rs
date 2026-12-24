//! Kani proofs for the search on a table axis: axes of up to five points that do not fall.
use super::*;

const N: usize = 5;

fn any_axis() -> Vec<f32> {
    let n: usize = kani::any();
    kani::assume(n <= N);
    let mut v: Vec<f32> = Vec::with_capacity(N);
    for i in 0..N {
        if i < n {
            let p: f32 = kani::any();
            kani::assume(!p.is_nan() && v.last().is_none_or(|&last| p >= last));
            v.push(p);
        }
    }
    v
}

/// The interval the value falls in, found one point after the other: the first below the axis, the last above it.
#[kani::proof]
#[kani::unwind(7)]
fn the_index_is_the_interval_the_value_falls_in() {
    let axis = any_axis();
    let value: f32 = kani::any();
    kani::assume(!value.is_nan());
    let n = axis.len();
    let want = if n <= 1 || value <= axis[0] {
        0
    } else if value >= axis[n - 1] {
        n - 2
    } else {
        let mut last = 0;
        for (i, &p) in axis.iter().enumerate() {
            if p <= value {
                last = i;
            }
        }
        last
    };
    assert!(find_axis_index(value, &axis) == want);
}
