// Integer square roots of u64, u128 and u256 values.
use core::num::traits::Sqrt;

#[inline(never)]
fn roots(a: u64, b: u128, c: u256) -> u128 {
    let x: u32 = a.sqrt();
    let y: u64 = b.sqrt();
    let z: u128 = c.sqrt();
    x.into() + y.into() + z
}

fn main() -> u128 {
    roots(0xffffffffff, 0xfedcba9876543210fedcba98, 0x1234567890abcdef1234567890abcdef1234567890)
}
