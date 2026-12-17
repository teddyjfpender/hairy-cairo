// (a, b) <- (b, a + b) 1000 times from (0, 1); output a = fib(1000) mod P.
// Stronger Cairo 0 expert form (no unrolling): 3 instructions per iteration.
// The loop head frame is [a, n_prev, b, n]; each iteration pushes only c = a + b and n - 1,
// so the new frame [b, n, c, n - 1] already has (a', b') = (b, c) four and two cells below ap:
// no copy of b is needed.
%builtins output
from starkware.cairo.common.serialize import serialize_word

func fib() -> felt {
    [ap] = 0, ap++;  // a
    [ap] = 0, ap++;  // unused slot (keeps the frame shape [a, _, b, n])
    [ap] = 1, ap++;  // b
    [ap] = 1000, ap++;  // n
    body:
    [ap] = [ap - 4] + [ap - 2], ap++;  // c = a + b
    [ap] = [ap - 2] + (-1), ap++;  // n' = n - 1
    jmp body if [ap - 1] != 0;
    [ap] = [ap - 4], ap++;  // a
    ret;
}

func main{output_ptr: felt*}() {
    let r = fib();
    serialize_word(r);
    return ();
}
