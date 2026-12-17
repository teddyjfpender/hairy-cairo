// u64 multiplication, wrapping add and comparisons.
use core::num::traits::WrappingAdd;

#[inline(never)]
fn mix(a: u64, b: u64) -> u64 {
    let p = a * b;
    let w = p.wrapping_add(0xffff_ffff_ffff_ffff);
    if w > p {
        w - p
    } else {
        p - w
    }
}

fn main() -> u64 {
    mix(0xffff_ffff, 0x1_0001)
}
