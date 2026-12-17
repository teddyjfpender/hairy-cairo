// u8 wrapping add, sub and mul, division and remainder.
use core::num::traits::{WrappingAdd, WrappingMul, WrappingSub};

#[inline(never)]
fn mix(a: u8, b: u8) -> (u8, u8, u8, u8) {
    (a.wrapping_add(b), a.wrapping_sub(b), a.wrapping_mul(b), a / 3 + b % 7)
}

fn main() -> u8 {
    let (w, x, y, z) = mix(200, 77);
    w ^ x ^ y ^ z
}
