import HairyCairoSpec.Source.SignedCast

/-! # The exact `i128_ops` source and the meaning of its closed caller

The two open entries are the full-width signed comparison and arithmetic
(`SignedOps.Pair.score`) and the checked conversion from felt252
(`SignedOps.conversion .full`). The closed caller applies them to the source
literals below, in source order. No code, hint or compiler output is an input.
-/

namespace HairyCairoSpec.Source.SignedPrograms

open HairyCairoSpec.Source.SignedOps HairyCairoSpec.Math.Signed

/-- Entire admitted file, including comments and the final newline. -/
def i128Text : ByteArray := r#"// i128: comparisons (`i128_diff`), equality and conversion from felt252 at both edges.
use core::num::traits::{OverflowingAdd, OverflowingSub};

#[inline(never)]
fn cmp(a: i128, b: i128) -> felt252 {
    let lt: felt252 = if a < b { 1 } else { 0 };
    let le: felt252 = if a <= b { 10 } else { 0 };
    let eq: felt252 = if a == b { 100 } else { 0 };
    let ne: felt252 = if a != b { 1000 } else { 0 };
    let (s, o1) = a.overflowing_add(b);
    let (d, o2) = a.overflowing_sub(b);
    let o: felt252 = if o1 { 10000 } else { 0 } + if o2 { 20000 } else { 0 };
    lt + le + eq + ne + o + s.into() + d.into()
}

#[inline(never)]
fn conv(x: felt252) -> felt252 {
    let v: Option<i128> = x.try_into();
    match v {
        Some(v) => v.into(),
        None => 77,
    }
}

fn main() -> (felt252, felt252, felt252, felt252, felt252, felt252, felt252) {
    (
        cmp(-170141183460469231731687303715884105728, 170141183460469231731687303715884105727),
        cmp(5, 5),
        cmp(-1, -2),
        conv(170141183460469231731687303715884105727),
        conv(170141183460469231731687303715884105728),
        conv(-170141183460469231731687303715884105728),
        conv(-170141183460469231731687303715884105729),
    )
}
"#.toUTF8

/-- The three comparison calls of `main`, in source order. -/
def comparisons : List (Pair .i128) :=
  [⟨-170141183460469231731687303715884105728, 170141183460469231731687303715884105727,
      by unfold InRange; decide, by unfold InRange; decide⟩,
   ⟨5, 5, by unfold InRange; decide, by unfold InRange; decide⟩,
   ⟨-1, -2, by unfold InRange; decide, by unfold InRange; decide⟩]

/-- The four conversion operands of `main`, in source order. -/
def conversions : List Felt :=
  [Felt.ofInt 170141183460469231731687303715884105727, Felt.ofInt 170141183460469231731687303715884105728,
   Felt.ofInt (-170141183460469231731687303715884105728),
   Felt.ofInt (-170141183460469231731687303715884105729)]

/-- The seven tuple components returned by `main`. -/
def values : List Felt := comparisons.map Pair.score ++ conversions.map (conversion .full)

/-- Range cells consumed by `main`: every call in order. -/
def used : Nat := (comparisons.map Pair.used).sum + (conversions.map (consumed .full)).sum

end HairyCairoSpec.Source.SignedPrograms
