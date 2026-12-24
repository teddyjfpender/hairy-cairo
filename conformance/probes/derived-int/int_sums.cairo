// Other lists of conversions than the corpus: full width among narrower ones, a
// repeated width, a full-width conversion last, and negative and hexadecimal fallbacks.
#[inline(never)]
fn three(x: felt252) -> felt252 {
    let a: Option<i64> = x.try_into();
    let b: Option<i128> = x.try_into();
    let c: Option<i8> = x.try_into();
    let mut total: felt252 = 0;
    if let Some(v) = a { total += v.into(); } else { total += -7; }
    if let Some(v) = b { total += v.into(); } else { total += 0x100; }
    if let Some(v) = c { total += v.into(); } else { total += 31; }
    total
}

#[inline(never)]
fn twice(value: felt252) -> felt252 {
    let first: Option<i32> = value.try_into();
    let second: Option<i32> = value.try_into();
    let mut sum: felt252 = 0;
    if let Some(word) = first { sum += word.into(); } else { sum += 5; }
    if let Some(word) = second { sum += word.into(); } else { sum += 6; }
    sum
}

#[inline(never)]
fn last(x: felt252) -> felt252 {
    let a: Option<i16> = x.try_into();
    let b: Option<i128> = x.try_into();
    let mut r: felt252 = 0;
    if let Some(v) = a { r += v.into(); } else { r += 1; }
    if let Some(v) = b { r += v.into(); } else { r += 2; }
    r
}

fn main() -> (felt252, felt252, felt252, felt252, felt252, felt252) {
    (
        three(-128), three(0x8000000000000000), three(0x80000000000000000000000000000000),
        twice(2147483647), twice(-2147483649), last(-32768),
    )
}
