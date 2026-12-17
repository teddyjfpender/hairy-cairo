// Naive recursive fib(20) over felts.
fn fib_rec(n: felt252) -> felt252 {
    if n == 0 {
        0
    } else if n == 1 {
        1
    } else {
        fib_rec(n - 1) + fib_rec(n - 2)
    }
}

fn main() -> felt252 {
    fib_rec(20)
}
