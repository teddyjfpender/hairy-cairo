// Iterative Fibonacci over felt252: a long, tight loop dominated by felt arithmetic and gas checks.
#[inline(never)]
fn fib(n: u32) -> felt252 {
    let mut a: felt252 = 0;
    let mut b: felt252 = 1;
    let mut i: u32 = 0;
    while i != n {
        let t = a + b;
        a = b;
        b = t;
        i += 1;
    }
    a
}

fn main() -> felt252 {
    fib(5000)
}
