// u128 overflowing add, checked mul and division.
use core::num::traits::OverflowingAdd;

#[inline(never)]
fn mix(x: u128, y: u128) -> u128 {
    let (sum, overflow) = x.overflowing_add(y);
    let prod = (y + 0x1_0000_0000_0000_0000) * 0xffff;
    if overflow {
        sum + prod / 3
    } else {
        prod % 7
    }
}

fn main() -> u128 {
    mix(0xffffffffffffffffffffffffffffffff, 5)
}
