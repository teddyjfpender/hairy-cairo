// Two widths, another literal fallback, `if let`, and a tuple with word results.
use core::num::traits::{WideMul, OverflowingSub, OverflowingAdd};

#[inline(never)]
fn small(x: i8, y: i8) -> felt252 {
    let (sum, high) = x.overflowing_add(y);
    let (diff, low) = x.overflowing_sub(y);
    let less: felt252 = if x < y { 1 } else { 0 };
    let same: felt252 = if x == y { 1 } else { 0 };
    let flags: felt252 = if high { 1 } else { 0 } + if low { 2 } else { 0 };
    sum.into() + diff.into() + less + same + flags
}

#[inline(never)]
fn cast(value: felt252) -> felt252 {
    let word: Option<i128> = value.try_into();
    if let Some(w) = word { w.into() } else { 5150 }
}

#[inline(never)]
fn wide(a: i32, b: i32) -> felt252 {
    let (s, o1) = a.overflowing_add(b);
    let (d, o2) = a.overflowing_sub(b);
    let lt: felt252 = if a < b { 1 } else { 0 };
    let eq: felt252 = if a == b { 1 } else { 0 };
    let w: i64 = a.wide_mul(b);
    let o: felt252 = if o1 { 1 } else { 0 } + if o2 { 2 } else { 0 };
    s.into() + d.into() + lt + eq + w.into() + o
}

fn main() -> (felt252, felt252, felt252, felt252, u8) {
    (small(-128, 127), cast(-1), cast(0x100000000000000000000000000000000), wide(-2147483648, 3), 255)
}
