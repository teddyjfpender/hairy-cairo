// Fixed-point u256 mul_div with a 512-bit intermediate (the price / share
// math of vaults and AMMs), rounding down and up.
use core::num::traits::WideMul;
use core::integer::u512_safe_div_rem_by_u256;

#[inline(never)]
fn mul_div(a: u256, b: u256, c: NonZero<u256>, round_up: bool) -> Option<u256> {
    let product = a.wide_mul(b);
    let (q, r) = u512_safe_div_rem_by_u256(product, c);
    if q.limb2 != 0 || q.limb3 != 0 {
        return Option::None;
    }
    let mut result = u256 { low: q.limb0, high: q.limb1 };
    if round_up && r != 0 {
        result += 1;
    }
    Option::Some(result)
}

fn main() -> (u256, u256, bool) {
    let wad: NonZero<u256> = 1_000_000_000_000_000_000_u256.try_into().unwrap();
    let assets = 123_456_789_000_000_000_000_000_u256;
    let shares_supply = 0xffffffffffffffffffffffffffff_u256;
    let down = mul_div(assets, shares_supply, wad, false).unwrap();
    let up = mul_div(assets, 3, 7_u256.try_into().unwrap(), true).unwrap();
    let max = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff_u256;
    let overflow = mul_div(max, max, 3_u256.try_into().unwrap(), false).is_none();
    (down, up, overflow)
}
