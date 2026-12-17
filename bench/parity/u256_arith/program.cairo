// bench/cairo0/modern/u256_arith.cairo with its constants as run-time inputs (REQ-EFF-3):
// acc + a * b (overflow-checked u256 mul and add), n times, with
// a = (a_high * 2**128 + a_low + i), b = b_low.
#[inline(never)]
fn kernel(acc: u256, a: u256, b: u256) -> u256 {
    acc + a * b
}

fn main(n: u128, a_low: u128, a_high: u128, b_low: u128) -> (u128, u128) {
    let b = u256 { low: b_low, high: 0 };
    let mut acc: u256 = 0;
    for i in 0..n {
        let a = u256 { low: a_low + i, high: a_high };
        acc = kernel(acc, a, b);
    }
    (acc.low, acc.high)
}
