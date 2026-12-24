use core::ec::{EcPoint, EcPointTrait, EcStateTrait};

#[allow(extern_outside_corelib)]
extern fn ec_neg_nz(p: NonZero<EcPoint>) -> NonZero<EcPoint> nopanic;

#[inline(never)]
fn combine(x: felt252) -> felt252 {
    let p = EcPointTrait::new_nz_from_x(x).unwrap();
    let q: EcPoint = p.into();
    let mut state = EcStateTrait::init();
    state.add(ec_neg_nz(p));
    let a = state.finalize();
    let b = a + (-q);
    match b.try_into() {
        Some(nonzero) => nonzero.x(),
        None => 0,
    }
}

fn main() -> felt252 {
    combine(1)
}
