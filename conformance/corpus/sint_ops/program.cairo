// i8, i16, i32 and i64: checked add and sub (both overflow directions), comparisons (`diff`),
// equality, wide multiplication and conversion from felt252 (in range, above, below).
use core::num::traits::{OverflowingAdd, OverflowingSub, WideMul};

#[inline(never)]
fn i8_ops(a: i8, b: i8) -> felt252 {
    let (s, o1) = a.overflowing_add(b);
    let (d, o2) = a.overflowing_sub(b);
    let lt: felt252 = if a < b { 1 } else { 0 };
    let eq: felt252 = if a == b { 1 } else { 0 };
    let o: felt252 = if o1 { 1 } else { 0 } + if o2 { 2 } else { 0 };
    s.into() + d.into() + lt + eq + o
}

#[inline(never)]
fn i16_ops(a: i16, b: i16) -> felt252 {
    let (s, o1) = a.overflowing_add(b);
    let (d, o2) = a.overflowing_sub(b);
    let lt: felt252 = if a < b { 1 } else { 0 };
    let eq: felt252 = if a == b { 1 } else { 0 };
    let w: i32 = a.wide_mul(b);
    let o: felt252 = if o1 { 1 } else { 0 } + if o2 { 2 } else { 0 };
    s.into() + d.into() + lt + eq + w.into() + o
}

#[inline(never)]
fn i32_ops(a: i32, b: i32) -> felt252 {
    let (s, o1) = a.overflowing_add(b);
    let (d, o2) = a.overflowing_sub(b);
    let lt: felt252 = if a < b { 1 } else { 0 };
    let eq: felt252 = if a == b { 1 } else { 0 };
    let w: i64 = a.wide_mul(b);
    let o: felt252 = if o1 { 1 } else { 0 } + if o2 { 2 } else { 0 };
    s.into() + d.into() + lt + eq + w.into() + o
}

#[inline(never)]
fn i64_ops(a: i64, b: i64) -> felt252 {
    let (s, o1) = a.overflowing_add(b);
    let (d, o2) = a.overflowing_sub(b);
    let lt: felt252 = if a < b { 1 } else { 0 };
    let eq: felt252 = if a == b { 1 } else { 0 };
    let w: i128 = a.wide_mul(b);
    let o: felt252 = if o1 { 1 } else { 0 } + if o2 { 2 } else { 0 };
    s.into() + d.into() + lt + eq + w.into() + o
}

#[inline(never)]
fn conv(x: felt252) -> felt252 {
    let a: Option<i8> = x.try_into();
    let b: Option<i16> = x.try_into();
    let c: Option<i32> = x.try_into();
    let d: Option<i64> = x.try_into();
    let mut r: felt252 = 0;
    if let Some(v) = a { r += v.into(); } else { r += 1; }
    if let Some(v) = b { r += v.into(); } else { r += 10; }
    if let Some(v) = c { r += v.into(); } else { r += 100; }
    if let Some(v) = d { r += v.into(); } else { r += 1000; }
    r
}

fn main() -> (
    felt252, felt252, felt252, felt252, felt252, felt252, felt252, felt252, felt252, felt252, felt252,
    felt252, felt252, felt252,
) {
    (
        i8_ops(100, 100), i8_ops(-100, 100),
        i16_ops(30000, -30000), i16_ops(-5, -5),
        i32_ops(2147483647, 1), i32_ops(-2147483648, 3),
        i64_ops(-9223372036854775807, 9), i64_ops(7, 7),
        conv(127), conv(-129), conv(32768), conv(-2147483648), conv(0x8000000000000000),
        conv(-0x8000000000000001),
    )
}
