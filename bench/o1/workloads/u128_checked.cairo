// Checked integer kernel: acc + (x * x + 7) * 1000003, with u64 then u128 overflow checks,
// over x = 1000 * i + 5 for i in [0, n). n is a runtime input (300 on the scoreboard), so the
// u64 checks on 1000 * i + 5 are required in every arm (no elision from a literal bound).
#[inline(never)]
fn kernel(acc: u128, x: u64) -> u128 {
    let t: u64 = x * x + 7;
    acc + t.into() * 1000003
}

fn main(n: u64) -> u128 {
    let mut acc: u128 = 0;
    for i in 0..n {
        acc = kernel(acc, 1000 * i + 5);
    }
    acc
}
