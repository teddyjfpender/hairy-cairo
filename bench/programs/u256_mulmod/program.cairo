// 200 modular u256 multiplications: range-check heavy wide arithmetic.
use core::math::u256_mul_mod_n;

#[inline(never)]
fn power(base: u256, n: u32, modulus: NonZero<u256>) -> u256 {
    let mut acc: u256 = 1;
    let mut i: u32 = 0;
    while i != n {
        acc = u256_mul_mod_n(acc, base, modulus);
        i += 1;
    }
    acc
}

fn main() -> u256 {
    let p: u256 = 0x800000000000011000000000000000000000000000000000000000000000001;
    power(0x123456789abcdef0123456789abcdef, 200, p.try_into().unwrap())
}
