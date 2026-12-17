// Wide multiplication to u512 and division of the u512 by a u256.
use core::integer::u512_safe_div_rem_by_u256;
use core::num::traits::WideMul;

#[inline(never)]
fn mulmod(a: u256, b: u256, n: NonZero<u256>) -> u256 {
    let wide = a.wide_mul(b);
    let (_, r) = u512_safe_div_rem_by_u256(wide, n);
    r
}

fn main() -> u256 {
    let n: u256 = 0xfffffffffffffffffffffffffffffffeffffffffffffffff;
    mulmod(
        0x123456789abcdef0123456789abcdef0123, 0xfedcba9876543210fedcba98765432, n.try_into().unwrap(),
    )
}
