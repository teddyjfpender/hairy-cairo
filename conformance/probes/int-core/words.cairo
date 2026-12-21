// Every integer-core operation on signed and unsigned words, for the reader and
// evaluator only: these declarations are outside the generic machine laws.
use core::num::traits::{OverflowingAdd, OverflowingSub, WideMul};

#[inline(never)]
fn byte(a: u8, b: u8) -> (u8, u8, u16, felt252) {
    let (s, o1) = a.overflowing_add(b);
    let (d, o2) = a.overflowing_sub(b);
    let order: felt252 = if a < b { 1 } else { 0 } + if a <= b { 10 } else { 0 };
    let same: felt252 = if a == b { 100 } else { 0 } + if a != b { 1000 } else { 0 };
    let over: felt252 = if o1 { 10000 } else { 0 } + if o2 { 20000 } else { 0 };
    (s, d, a.wide_mul(b), order + same + over)
}

#[inline(never)]
fn full(a: u128, b: u128) -> (u128, u128, felt252) {
    let (s, o1) = a.overflowing_add(b);
    let (d, o2) = a.overflowing_sub(b);
    let order: felt252 = if a < b { 1 } else { 0 } + if a <= b { 10 } else { 0 };
    let same: felt252 = if a == b { 100 } else { 0 } + if a != b { 1000 } else { 0 };
    let over: felt252 = if o1 { 10000 } else { 0 } + if o2 { 20000 } else { 0 };
    (s, d, order + same + over)
}

#[inline(never)]
fn double(a: u64, b: u64) -> (u128, u64) {
    let (d, below) = a.overflowing_sub(b);
    (a.wide_mul(b), if below { 7 } else { d })
}

#[inline(never)]
fn signed(a: i16, b: i16) -> (i16, i16, i32, felt252) {
    let (s, o1) = a.overflowing_add(b);
    let (d, o2) = a.overflowing_sub(b);
    let order: felt252 = if a < b { 1 } else { 0 } + if a <= b { 10 } else { 0 };
    let same: felt252 = if a == b { 100 } else { 0 } + if a != b { 1000 } else { 0 };
    let over: felt252 = if o1 { 10000 } else { 0 } + if o2 { 20000 } else { 0 };
    (s, d, a.wide_mul(b), order + same + over)
}

#[inline(never)]
fn casts(x: felt252) -> (felt252, felt252, felt252, felt252, felt252) {
    let a: Option<u8> = x.try_into();
    let b: Option<u64> = x.try_into();
    let c: Option<u128> = x.try_into();
    let d: Option<i32> = x.try_into();
    let e: Option<i128> = x.try_into();
    (
        if let Some(v) = a { v.into() } else { -1 },
        match b { Some(v) => v.into(), None => -2 },
        match c { None => -3, Some(v) => v.into() + 1 },
        if let Some(v) = d { v.into() } else { -4 },
        if let Some(v) = e { v.into() } else { -5 },
    )
}

#[inline(never)]
fn nested(a: u32, b: u32) -> (u32, felt252) {
    let flag = if a == b { true } else { a < b };
    let (low, pick): (u32, felt252) = if flag { (a, 3) } else { (b, b.into()) };
    (low, pick)
}

fn main() -> felt252 {
    1
}
