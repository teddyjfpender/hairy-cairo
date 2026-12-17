// Cairo 0 counterpart of bench/programs/fib_iterative: 5000 felt Fibonacci steps.
func fib(n: felt, a: felt, b: felt) -> felt {
    if (n == 0) {
        return a;
    }
    return fib(n - 1, b, a + b);
}

func main() {
    let r = fib(5000, 0, 1);
    return ();
}
