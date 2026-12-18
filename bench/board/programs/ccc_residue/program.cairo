// cairo-compiler-challenge workloads/division.cairo, test `residue_chain`: x <- (65537 x + 23)
// mod 12289 through the challenge's bounded-int `reduce`, n times from x0 (both run-time inputs).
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

fn main(x0: u32, n: u32) -> u32 {
    let mut x = x0;
    for _ in 0..n {
        let (_, r) = reduce(x * 65537 + 23);
        x = r.into();
    }
    x
}
