// u256 add, mul and division (two u128 limbs).
#[inline(never)]
fn mix(a: u256, b: u256) -> u256 {
    let c = a + b * b;
    c / 0x10000 + c % 0x10000
}

fn main() -> u256 {
    mix(0x1_0000000000000000_0000000000000001, 0xffffffffffffffffffffffffffffffff)
}
