// BoundedInt zero test, and u128 split into four u32 guarantees, each verified. The guarantee type
// and its two libfuncs are declared here: corelib keeps them crate-private.
#[feature("bounded-int-utils")]
use core::internal::bounded_int::{BoundedInt, is_zero, upcast};
use core::zeroable::IsZeroResult;

#[allow(extern_outside_corelib)]
extern type BoundedIntGuarantee<const MIN: felt252, const MAX: felt252>;
type U32Guarantee = BoundedIntGuarantee<0, 0xffffffff>;
#[allow(extern_outside_corelib)]
extern fn u128_to_u32_guarantees(
    value: u128,
) -> (U32Guarantee, U32Guarantee, U32Guarantee, U32Guarantee) nopanic;
#[allow(extern_outside_corelib)]
extern fn bounded_int_guarantee_verify<const MIN: felt252, const MAX: felt252>(
    guarantee: BoundedIntGuarantee<MIN, MAX>,
) implicits(RangeCheck) nopanic;

#[inline(never)]
fn zero_test(x: BoundedInt<-5, 5>) -> felt252 {
    match is_zero(x) {
        IsZeroResult::Zero => 1000,
        IsZeroResult::NonZero(v) => upcast::<BoundedInt<-5, 5>, felt252>(v.into()),
    }
}

#[inline(never)]
fn split(x: u128) {
    let (a, b, c, d) = u128_to_u32_guarantees(x);
    bounded_int_guarantee_verify(a);
    bounded_int_guarantee_verify(b);
    bounded_int_guarantee_verify(c);
    bounded_int_guarantee_verify(d);
}

fn main() -> (felt252, felt252, felt252) {
    split(0x0123456789abcdef0011223344556677);
    split(0);
    (zero_test(0), zero_test(-3), zero_test(4))
}
