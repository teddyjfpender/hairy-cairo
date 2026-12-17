// Cairo 0 counterpart of conformance/corpus/recursion_fib: doubly recursive fib(15).
func fib(n: felt) -> felt {
    alloc_locals;
    if (n == 0) {
        return 0;
    }
    if (n == 1) {
        return 1;
    }
    let a = fib(n - 1);
    local a1 = a;
    let b = fib(n - 2);
    return a1 + b;
}

func main() {
    let r = fib(15);
    assert r = 610;
    return ();
}
