// Places for the rules in `samples.rules`. The test compiles this file with the pinned compiler.

#[feature("corelib-internal-use")]
#[inline(never)]
fn undo(a: u128, b: u128) -> u128 {
    match core::integer::u128_overflowing_add(a, b) {
        Ok(sum) => match core::integer::u128_overflowing_sub(sum, b) {
            Ok(x) => x,
            Err(x) => x ^ 1,
        },
        Err(wrapped) => wrapped,
    }
}

#[inline(never)]
fn less(a: u32, b: u32) -> bool {
    a < b
}

#[inline(never)]
fn unless(a: u32, b: u32) -> felt252 {
    if !less(a, b) && a != 7 { 5 } else { 7 }
}

#[feature("corelib-internal-use")]
#[inline(never)]
fn below(a: u8, b: u8) -> u8 {
    match core::integer::u8_overflowing_sub(a, b) {
        Ok(x) => x,
        Err(x) => x / 2,
    }
}

#[inline(never)]
fn twice(a: felt252) -> felt252 {
    a * 2
}

#[inline(never)]
fn split(a: u32) -> (u32, u32) {
    let (q, r) = core::traits::DivRem::div_rem(a, 10);
    let (p, s) = core::traits::DivRem::div_rem(a, 10);
    (q + s, r + p)
}

// The conversion of 0 has one outcome. The second one runs where paths join.
#[inline(never)]
fn above(a: felt252, b: u256) -> u256 {
    let zero: u256 = 0_felt252.into();
    if a == 3 && b == zero {
        return b;
    }
    let none: u256 = 0_felt252.into();
    if a == 4 {
        none
    } else {
        zero
    }
}

fn main(a: u32, b: u32, c: u128, d: u128, e: u8, f: u8, g: felt252) -> (u128, felt252, u8, felt252, (u32, u32), u256) {
    (undo(c, d), unless(a, b), below(e, f), twice(g), split(a), above(g, c.into()))
}
