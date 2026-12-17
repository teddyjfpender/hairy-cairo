// Doubly recursive Fibonacci over felt252.
fn fib(n: felt252) -> felt252 {
    if n == 0 {
        0
    } else if n == 1 {
        1
    } else {
        fib(n - 1) + fib(n - 2)
    }
}

fn main() -> felt252 {
    fib(15)
}
