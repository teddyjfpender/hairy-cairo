// bench/cairo0/modern/fib.cairo with its constants as run-time inputs (REQ-EFF-3):
// (a, b) <- (b, a + b) n times from (a0, b0); return a.
fn main(a0: felt252, b0: felt252, n: u32) -> felt252 {
    let mut a: felt252 = a0;
    let mut b: felt252 = b0;
    for _ in 0..n {
        let next = a + b;
        a = b;
        b = next;
    }
    a
}
