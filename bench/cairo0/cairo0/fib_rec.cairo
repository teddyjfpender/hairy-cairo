// Naive recursive fib(20) over felts; output it.
%builtins output
from starkware.cairo.common.serialize import serialize_word

func fib_rec(n: felt) -> felt {
    alloc_locals;
    if (n == 0) {
        return 0;
    }
    if (n == 1) {
        return 1;
    }
    let a = fib_rec(n - 1);
    local a_saved = a;
    let b = fib_rec(n - 2);
    return a_saved + b;
}

func main{output_ptr: felt*}() {
    let r = fib_rec(20);
    serialize_word(r);
    return ();
}
