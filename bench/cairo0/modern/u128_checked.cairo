// Checked integer kernel: acc + (x * x + 7) * 1000003, with u64 then u128 overflow checks,
// over x = 1000 * i + 5 for i in [0, 300).
#[inline(never)]
fn kernel(acc: u128, x: u64) -> u128 {
    let t: u64 = x * x + 7;
    acc + t.into() * 1000003
}

fn main() -> u128 {
    let mut acc: u128 = 0;
    for i in 0..300_u64 {
        acc = kernel(acc, 1000 * i + 5);
    }
    acc
}
