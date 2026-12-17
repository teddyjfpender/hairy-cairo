// (a, b) <- (b, a + b) 1000 times from (0, 1); return a = fib(1000) mod P.
fn main() -> felt252 {
    let mut a: felt252 = 0;
    let mut b: felt252 = 1;
    for _ in 0..1000_u32 {
        let next = a + b;
        a = b;
        b = next;
    }
    a
}
