// Elliptic-curve operations on the STARK curve (ec_op builtin).
use core::ec::{EcPointTrait, EcStateTrait, stark_curve};

#[inline(never)]
fn combine(k1: felt252, k2: felt252) -> felt252 {
    let g = EcPointTrait::new_nz(stark_curve::GEN_X, stark_curve::GEN_Y).unwrap();
    let mut state = EcStateTrait::init();
    state.add_mul(k1, g);
    state.add_mul(k2, g);
    let (x, _) = state.finalize_nz().unwrap().coordinates();
    x
}

fn main() -> felt252 {
    combine(12345, 67890)
}
