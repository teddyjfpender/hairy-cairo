// 20 scalar multiplications on the STARK curve (ec_op builtin).
use core::ec::{EcPointTrait, EcStateTrait, stark_curve};

#[inline(never)]
fn chain(n: u32) -> felt252 {
    let g = EcPointTrait::new_nz(stark_curve::GEN_X, stark_curve::GEN_Y).unwrap();
    let mut state = EcStateTrait::init();
    let mut k: felt252 = 0x1234567;
    let mut i = 0;
    while i != n {
        state.add_mul(k, g);
        k = k * 0x10001 + 3;
        i += 1;
    }
    let (x, _) = state.finalize_nz().unwrap().coordinates();
    x
}

fn main() -> felt252 {
    chain(20)
}
