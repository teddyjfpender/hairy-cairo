// (a, b) <- (b, a + b) n times from (0, 1); return a = fib(n) mod P. n is a runtime input (1000
// on the scoreboard). Same kernel as bench/cairo0/modern/fib.cairo with the trip count opaque.
fn main(n: u32) -> felt252 {
    let mut a: felt252 = 0;
    let mut b: felt252 = 1;
    for _ in 0..n {
        let next = a + b;
        a = b;
        b = next;
    }
    a
}
