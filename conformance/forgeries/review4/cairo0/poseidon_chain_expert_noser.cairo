// Review 4 variant: serialize_word(r) replaced by a tempvar, so main does no output I/O (the
// modern arm returns its value to the runner and pays no serialization). Otherwise unchanged.
// h <- poseidon_hash(h, i) (= hades(h, i, 2)[0]) for i in [0, n) from h = 0. n is a runtime input.
// bench/cairo0/cairo0/poseidon_chain_expert.cairo with the trip count opaque: the counter
// d = i - n starts at -n and steps with i (same 8 instructions per iteration); zero-trip guard.
%builtins output poseidon
from starkware.cairo.common.cairo_builtins import PoseidonBuiltin
from starkware.cairo.common.serialize import serialize_word

func chain{poseidon_ptr: PoseidonBuiltin*}(n: felt) -> felt {
    alloc_locals;
    local two = 2;
    jmp start if [fp - 3] != 0;
    [ap] = [fp - 4], ap++;  // return poseidon_ptr
    [ap] = 0, ap++;  // h = 0
    ret;
    start:
    // Frame shape: [ptr, h, i, d] with d = i - n.
    [ap] = [fp - 4], ap++;
    [ap] = 0, ap++;
    [ap] = 0, ap++;
    [ap] = [fp - 3] * (-1), ap++;
    body:
    [ap - 3] = [[ap - 4] + 0];  // s0 = h
    [ap - 2] = [[ap - 4] + 1];  // s1 = i
    [fp] = [[ap - 4] + 2];  // s2 = 2
    [ap] = [ap - 4] + 6, ap++;  // ptr' = ptr + 6
    [ap] = [[ap - 5] + 3], ap++;  // h' = hades(h, i, 2)[0]
    [ap] = [ap - 4] + 1, ap++;  // i' = i + 1
    [ap] = [ap - 4] + 1, ap++;  // d' = d + 1
    jmp body if [ap - 1] != 0;
    [ap] = [ap - 4], ap++;  // return poseidon_ptr
    [ap] = [ap - 4], ap++;  // return h
    ret;
}

func main{output_ptr: felt*, poseidon_ptr: PoseidonBuiltin*}() {
    alloc_locals;
    local n;
    %{ ids.n = program_input['n'] %}
    let h = chain{poseidon_ptr=poseidon_ptr}(n);
    tempvar keep = h;
    return ();
}
