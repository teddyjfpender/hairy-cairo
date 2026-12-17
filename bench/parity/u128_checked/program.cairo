// bench/cairo0/modern/u128_checked.cairo with its constants as run-time inputs (REQ-EFF-3):
// acc + (x * x + 7) * 1000003, with u64 then u128 overflow checks, over x = step * i + base for
// i in [0, n).
#[inline(never)]
fn kernel(acc: u128, x: u64) -> u128 {
    let t: u64 = x * x + 7;
    acc + t.into() * 1000003
}

fn main(n: u64, step: u64, base: u64) -> u128 {
    let mut acc: u128 = 0;
    for i in 0..n {
        acc = kernel(acc, step * i + base);
    }
    acc
}
