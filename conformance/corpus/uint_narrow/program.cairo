// u8, u16, u32: square roots, conversion from felt252 (in range and not), u16 bitwise.
use core::num::traits::Sqrt;

#[inline(never)]
fn roots(a: u8, b: u16, c: u32) -> felt252 {
    let x: u8 = a.sqrt();
    let y: u8 = b.sqrt();
    let z: u16 = c.sqrt();
    x.into() + y.into() * 1000 + z.into() * 1000000
}

#[inline(never)]
fn narrow(x: felt252) -> felt252 {
    let a: Option<u8> = x.try_into();
    let b: Option<u16> = x.try_into();
    let c: Option<u32> = x.try_into();
    let d: Option<u64> = x.try_into();
    let mut r: felt252 = 0;
    if let Some(v) = a { r += v.into(); } else { r += 1; }
    if let Some(v) = b { r += v.into(); } else { r += 10; }
    if let Some(v) = c { r += v.into(); } else { r += 100; }
    if let Some(v) = d { r += v.into(); } else { r += 1000; }
    r
}

#[inline(never)]
fn bits16(a: u16, b: u16) -> felt252 {
    let x = a & b;
    let y = a | b;
    let z = a ^ b;
    x.into() + y.into() * 65536 + z.into() * 4294967296
}

fn main() -> (felt252, felt252, felt252, felt252, felt252, felt252, felt252) {
    (
        roots(255, 65535, 4294967295),
        roots(0, 1, 99),
        narrow(200),
        narrow(60000),
        narrow(4000000000),
        narrow(-1),
        bits16(0xf0f0, 0x3c3c),
    )
}
