// bench/cairo0/modern/fib_rec.cairo with its constant as a run-time input (REQ-EFF-3):
// naive recursive fib(n) over felts.
fn fib_rec(n: felt252) -> felt252 {
    if n == 0 {
        0
    } else if n == 1 {
        1
    } else {
        fib_rec(n - 1) + fib_rec(n - 2)
    }
}

fn main(n: felt252) -> felt252 {
    fib_rec(n)
}
