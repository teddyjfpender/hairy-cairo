// Review 4 variant: serialize_word(r) replaced by a tempvar, so main does no output I/O (the
// modern arm returns its value to the runner and pays no serialization). Otherwise unchanged.
// h <- pedersen(h, i) for i in [0, n) from h = 0. n is a runtime input.
// bench/cairo0/cairo0/pedersen_chain_expert.cairo with the trip count opaque: the counter
// d = i - n starts at -n and steps with i (same 7 instructions per iteration); zero-trip guard.
%builtins output pedersen
from starkware.cairo.common.cairo_builtins import HashBuiltin
from starkware.cairo.common.serialize import serialize_word

func chain{hash_ptr: HashBuiltin*}(n: felt) -> felt {
    jmp start if [fp - 3] != 0;
    [ap] = [fp - 4], ap++;  // return hash_ptr
    [ap] = 0, ap++;  // h = 0
    ret;
    start:
    // Frame shape: [ptr, h, i, d] with d = i - n.
    [ap] = [fp - 4], ap++;
    [ap] = 0, ap++;
    [ap] = 0, ap++;
    [ap] = [fp - 3] * (-1), ap++;
    body:
    [ap - 3] = [[ap - 4] + 0];  // x = h
    [ap - 2] = [[ap - 4] + 1];  // y = i
    [ap] = [ap - 4] + 3, ap++;  // ptr' = ptr + 3
    [ap] = [[ap - 5] + 2], ap++;  // h' = pedersen(h, i)
    [ap] = [ap - 4] + 1, ap++;  // i' = i + 1
    [ap] = [ap - 4] + 1, ap++;  // d' = d + 1
    jmp body if [ap - 1] != 0;
    [ap] = [ap - 4], ap++;  // return hash_ptr
    [ap] = [ap - 4], ap++;  // return h
    ret;
}

func main{output_ptr: felt*, pedersen_ptr: HashBuiltin*}() {
    alloc_locals;
    local n;
    %{ ids.n = program_input['n'] %}
    let h = chain{hash_ptr=pedersen_ptr}(n);
    tempvar keep = h;
    return ();
}
