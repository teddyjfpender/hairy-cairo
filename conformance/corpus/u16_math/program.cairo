// u16 arithmetic in a data-dependent loop with division and remainder.
#[inline(never)]
fn collatz_steps(mut n: u16) -> u16 {
    let mut steps: u16 = 0;
    while n != 1 {
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
        steps += 1;
    }
    steps
}

fn main() -> u16 {
    collatz_steps(27)
}
