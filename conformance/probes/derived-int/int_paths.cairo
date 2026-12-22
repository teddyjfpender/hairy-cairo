// Bodies that share no arrangement with the corpus: each one composes the same operations
// differently, with other literals, nested branches, mixed parameters and word results.
use core::num::traits::{OverflowingAdd, OverflowingSub, WideMul};

#[inline(never)]
fn less(a: i32, b: i32) -> felt252 {
    if a < b { 1 } else { 0 }
}

#[inline(never)]
fn score(a: i64, b: i64) -> felt252 {
    let le: felt252 = if a <= b { 11 } else { 0 };
    let lt: felt252 = if a < b { 3 } else { -2 };
    let (d, under) = a.overflowing_sub(b);
    le + lt + if under { 500 } else { d.into() }
}

#[inline(never)]
fn nested(a: i16, b: i16, x: felt252) -> felt252 {
    let (s, over) = a.overflowing_add(b);
    let (t, under) = s.overflowing_sub(b);
    if over {
        if under { 5 } else { t.into() }
    } else {
        if t <= a { x + 3 } else { s.into() + x }
    }
}

#[inline(never)]
fn mixed(x: felt252, a: i8, y: felt252) -> felt252 {
    let first: Option<i8> = x.try_into();
    let second: Option<i64> = y.try_into();
    match first {
        Some(n) => {
            let (s, over) = n.overflowing_add(a);
            if over { 7 } else { let p: i16 = s.wide_mul(n); p.into() }
        },
        None => match second {
            Some(k) => k.into() + a.into(),
            None => -4,
        },
    }
}

#[inline(never)]
fn bump(a: i128) -> i128 {
    let step: i128 = 5;
    let (s, over) = a.overflowing_add(step);
    if over { step } else { s }
}

fn main() -> (felt252, felt252, felt252, felt252, felt252, felt252, felt252, felt252, felt252, i128) {
    (
        less(1, 2), less(2, 1), score(-9223372036854775808, 1), score(4, 4), nested(32767, 32767, 1),
        nested(-3, 2, 9), mixed(100, 27, 3), mixed(300, -1, 0x7fffffffffffffff),
        mixed(300, 1, 0x8000000000000000), bump(170141183460469231731687303715884105727),
    )
}
