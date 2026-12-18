// cairo-compiler-challenge workloads/division.cairo: one u32 reduced mod 12289 with the
// bounded-int `div_rem` helper (the challenge's `reduce`), the input a run-time argument.
#[feature("bounded-int-utils")]
use core::internal::bounded_int::{BoundedInt, DivRemHelper, UnitInt, div_rem, upcast};

impl DivideByQ of DivRemHelper<u32, UnitInt<12289>> {
    type DivT = BoundedInt<0, 349496>;
    type RemT = BoundedInt<0, 12288>;
}

#[inline(never)]
pub fn reduce(x: u32) -> (u32, u16) {
    let (quotient, remainder) = div_rem::<u32, UnitInt<12289>>(x, 12289);
    (upcast(quotient), upcast(remainder))
}

fn main(x: u32) -> (u32, u16) {
    reduce(x)
}
