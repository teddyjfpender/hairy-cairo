#[feature("bounded-int-utils")]
use core::internal::bounded_int::{BoundedInt, upcast};

#[allow(extern_outside_corelib)]
extern fn bounded_int_wrap_non_zero<T>(a: T) -> NonZero<T> nopanic;

#[inline(never)]
fn known(x: BoundedInt<1, 42>) -> felt252 {
    let y: NonZero<BoundedInt<1, 42>> = bounded_int_wrap_non_zero(x);
    upcast::<BoundedInt<1, 42>, felt252>(y.into())
}

fn main() -> felt252 {
    known(17)
}
