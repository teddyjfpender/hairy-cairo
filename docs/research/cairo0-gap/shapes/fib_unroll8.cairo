// (a, b) <- (b, a + b) 1000 times from (0, 1); output a = fib(1000) mod P.
// Target shape for hairy-cairo's loop-native backend (not a Cairo 0 baseline): the loop body is
// unrolled 8 times, the copy `a' = b` disappears because the unrolled values are already
// adjacent on the ap stack, and the counter is tested once per 8 iterations.
// 1000 = 125 * 8, so no remainder loop is needed for this trip count; a compiler must emit
// one for a trip count that is not a multiple of 8 (not measured here).
%builtins output
from starkware.cairo.common.serialize import serialize_word

func fib() -> felt {
    // Frame shape at the loop head: [a, b, n].
    [ap] = 0, ap++;
    [ap] = 1, ap++;
    [ap] = 125, ap++;
    body:
    [ap] = [ap - 3] + [ap - 2], ap++;  // c1 = a + b
    [ap] = [ap - 3] + [ap - 1], ap++;  // c2 = b + c1
    [ap] = [ap - 2] + [ap - 1], ap++;  // c3
    [ap] = [ap - 2] + [ap - 1], ap++;  // c4
    [ap] = [ap - 2] + [ap - 1], ap++;  // c5
    [ap] = [ap - 2] + [ap - 1], ap++;  // c6
    [ap] = [ap - 2] + [ap - 1], ap++;  // c7 = F(k+8)
    [ap] = [ap - 2] + [ap - 1], ap++;  // c8 = F(k+9)
    [ap] = [ap - 9] + (-1), ap++;  // n' = n - 1; frame is now [c7, c8, n']
    jmp body if [ap - 1] != 0;
    [ap] = [ap - 3], ap++;
    ret;
}

func main{output_ptr: felt*}() {
    let r = fib();
    serialize_word(r);
    return ();
}
