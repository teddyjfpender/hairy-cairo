// u256 modular inverse (`u256_guarantee_inv_mod_n`: both the inverse and the no-inverse
// branches, including n == 1) and u256 zero tests.
use core::math::{u256_inv_mod, u256_div_mod_n};

#[inline(never)]
fn inv(a: u256, n: u256) -> u256 {
    match u256_inv_mod(a, n.try_into().unwrap()) {
        Some(v) => v.into(),
        None => 0xdead,
    }
}

#[inline(never)]
fn is_zero(a: u256) -> felt252 {
    if a == 0 { 1 } else { 2 }
}

fn main() -> (u256, u256, u256, u256, u256, felt252, felt252) {
    let big_n: u256 = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141;
    (
        inv(3, 17),
        inv(6, 9),
        inv(5, 1),
        inv(0x1234567890abcdef1234567890abcdef1234, big_n),
        u256_div_mod_n(10, 3, 17_u256.try_into().unwrap()).unwrap_or(0),
        is_zero(0),
        is_zero(0x100000000000000000000000000000000),
    )
}
