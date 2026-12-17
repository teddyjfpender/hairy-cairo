// Checked u256 kernel: acc + a * b (overflow-checked mul and add), 32 times, with
// a = (2**128 + 0x1234567890abcdef1234567890abcdef + i), b = 0xfedcba9876543210fedcba98.
#[inline(never)]
fn kernel(acc: u256, a: u256, b: u256) -> u256 {
    acc + a * b
}

fn main() -> (u128, u128) {
    let b = u256 { low: 0xfedcba9876543210fedcba98, high: 0 };
    let mut acc: u256 = 0;
    for i in 0..32_u128 {
        let a = u256 { low: 0x1234567890abcdef1234567890abcdef + i, high: 1 };
        acc = kernel(acc, a, b);
    }
    (acc.low, acc.high)
}
