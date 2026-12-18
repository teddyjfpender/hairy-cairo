// Review 4 variant: serialize_word(r) replaced by a tempvar, so main does no output I/O (the
// modern arm returns its value to the runner and pays no serialization). Otherwise unchanged.
// (a, b) <- (b, a + b) n times from (0, 1); output a = fib(n) mod P. n is a runtime input.
// From docs/research/cairo0-gap/c0-stronger/fib_ap3.cairo (3 instructions per iteration) with
// the trip count opaque and a zero-trip guard.
%builtins output
from starkware.cairo.common.serialize import serialize_word

func fib(n: felt) -> felt {
    jmp start if [fp - 3] != 0;
    [ap] = 0, ap++;  // n = 0: fib(0) = 0
    ret;
    start:
    [ap] = 0, ap++;  // a
    [ap] = 0, ap++;  // unused slot (keeps the frame shape [a, _, b, n])
    [ap] = 1, ap++;  // b
    [ap] = [fp - 3], ap++;  // n
    body:
    [ap] = [ap - 4] + [ap - 2], ap++;  // c = a + b
    [ap] = [ap - 2] + (-1), ap++;  // n' = n - 1
    jmp body if [ap - 1] != 0;
    [ap] = [ap - 4], ap++;  // a
    ret;
}

func main{output_ptr: felt*}() {
    alloc_locals;
    local n;
    %{ ids.n = program_input['n'] %}
    let r = fib(n);
    tempvar keep = r;
    return ();
}
