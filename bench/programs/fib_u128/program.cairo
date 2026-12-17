// 300 Fibonacci steps in u128 modulo a prime: overflow checks and range checks per step.
#[inline(never)]
fn fib(n: u32) -> u128 {
    let p: u128 = 0xffffffffffffffffffffffffffffff61;
    let (mut a, mut b): (u128, u128) = (0, 1);
    let mut i = 0;
    while i != n {
        let c = if a >= p - b { a - (p - b) } else { a + b };
        a = b;
        b = c;
        i += 1;
    }
    a
}

fn main() -> u128 {
    fib(300)
}
