// (a, b) <- (b, a + b) 1000 times from (0, 1); output a = fib(1000) mod P.
// Expert form: ap-based loop, 4 instructions per iteration.
%builtins output
from starkware.cairo.common.serialize import serialize_word

func fib() -> felt {
    // Frame shape: [a, b, n].
    [ap] = 0, ap++;
    [ap] = 1, ap++;
    [ap] = 1000, ap++;
    body:
    [ap] = [ap - 2], ap++;  // a' = b
    [ap] = [ap - 4] + [ap - 3], ap++;  // b' = a + b
    [ap] = [ap - 3] + (-1), ap++;  // n' = n - 1
    jmp body if [ap - 1] != 0;
    [ap] = [ap - 3], ap++;
    ret;
}

func main{output_ptr: felt*}() {
    let r = fib();
    serialize_word(r);
    return ();
}
