// (a, b) <- (b, a + b) 1000 times from (0, 1); output a = fib(1000) mod P.
%builtins output
from starkware.cairo.common.serialize import serialize_word

func fib(a: felt, b: felt, n: felt) -> felt {
    if (n == 0) {
        return a;
    }
    return fib(b, a + b, n - 1);
}

func main{output_ptr: felt*}() {
    let r = fib(0, 1, 1000);
    serialize_word(r);
    return ();
}
