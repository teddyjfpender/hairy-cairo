// Wide multiplications: u64 x u64 -> u128 and u128 x u128 -> u256.
use core::num::traits::WideMul;

#[inline(never)]
fn mix(a: u64, b: u64, c: u128, d: u128) -> u256 {
    let x: u128 = a.wide_mul(b);
    let y: u256 = c.wide_mul(d);
    y + x.into()
}

fn main() -> u256 {
    mix(0xffffffffffffffff, 0xfedcba9876543210, 0xffffffffffffffffffffffffffffffff, 0x1234567890abcdef)
}
