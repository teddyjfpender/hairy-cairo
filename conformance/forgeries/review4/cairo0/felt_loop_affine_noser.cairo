// Review 4 variant: serialize_word(r) replaced by a tempvar, so main does no output I/O (the
// modern arm returns its value to the runner and pays no serialization). Otherwise unchanged.
// acc <- 3*acc + i for i in [0, n); output acc. n is a runtime input (hint-read in main).
// From docs/research/cairo0-gap/c0-stronger/felt_loop_affine.cairo (the strongest non-unrolled
// Cairo 0 reference, 4 instructions per iteration) with the trip count opaque: j = i - n runs
// -n..-1 and doubles as the loop test, and w = acc + c with c = n / 2 (field) gives
// w' = 3 w + j (3(w - c) + j + n + c = 3w + j + n - 2c). A zero-trip guard handles n = 0.
%builtins output
from starkware.cairo.common.serialize import serialize_word

const HALF = 1809251394333065606848661391547535052811553607665798349986546028067936010241;

func loop(n: felt) -> felt {
    // Frame: [c, w, j] at fp + 0, 1, 2.
    [ap] = [fp - 3] * HALF, ap++;  // c = n / 2
    [ap] = [ap - 1], ap++;  // w = acc + c with acc = 0
    [ap] = [fp - 3] * (-1), ap++;  // j = -n
    jmp body if [ap - 1] != 0;
    [ap] = 0, ap++;  // n = 0: acc = 0
    ret;
    body:
    [ap] = [ap - 2] * 3, ap++;  // t = 3 w
    [ap] = [ap - 1] + [ap - 2], ap++;  // w' = t + j
    [ap] = [ap - 3] + 1, ap++;  // j' = j + 1
    jmp body if [ap - 1] != 0;
    [ap - 2] = [ap] + [fp], ap++;  // acc = w - c
    ret;
}

func main{output_ptr: felt*}() {
    alloc_locals;
    local n;
    %{ ids.n = program_input['n'] %}
    let acc = loop(n);
    tempvar keep = acc;
    return ();
}
