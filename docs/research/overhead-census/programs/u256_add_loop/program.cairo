// Census: u256 accumulation (two u128 limbs, checked add with carry).
#[inline(never)]
fn sum(n: u32) -> u256 {
    let mut acc: u256 = 0x1_0000000000000000_0000000000000000;
    let mut x: u256 = 0xffffffffffffffffffffffffffffffff;
    let mut i: u32 = 0;
    while i != n {
        acc = acc + x;
        x = x + 1;
        i += 1;
    }
    acc
}

fn main() -> u256 {
    sum(500)
}
