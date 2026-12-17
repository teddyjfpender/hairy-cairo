// 40 rounds of u256 x u256 -> u512 followed by u512 / u256 (u512_safe_divmod_by_u256 hints).
use core::integer::u512_safe_div_rem_by_u256;
use core::num::traits::WideMul;

#[inline(never)]
fn chain(seed: u256, n: u32, modulus: NonZero<u256>) -> u256 {
    let mut x = seed;
    let mut i = 0;
    while i != n {
        let (_, r) = u512_safe_div_rem_by_u256(x.wide_mul(x + 3), modulus);
        x = r;
        i += 1;
    }
    x
}

fn main() -> u256 {
    let p: u256 = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f;
    chain(0x123456789abcdef, 40, p.try_into().unwrap())
}
