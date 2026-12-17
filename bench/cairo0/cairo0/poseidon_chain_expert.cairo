// h <- poseidon_hash(h, i) (= hades(h, i, 2)[0]) for i in [0, 64) from h = 0.
// Expert: ap-based loop writing builtin cells directly, 8 instructions per iteration; the
// constant 2 lives in a frame cell so it can be asserted into the builtin through [[ap] + 2].
%builtins output poseidon
from starkware.cairo.common.cairo_builtins import PoseidonBuiltin
from starkware.cairo.common.serialize import serialize_word

func chain{poseidon_ptr: PoseidonBuiltin*}() -> felt {
    alloc_locals;
    local two = 2;
    // Frame shape: [ptr, h, i, d] with d = i - 64.
    [ap] = [fp - 3], ap++;
    [ap] = 0, ap++;
    [ap] = 0, ap++;
    [ap] = -64, ap++;
    body:
    [ap - 3] = [[ap - 4] + 0];  // s0 = h
    [ap - 2] = [[ap - 4] + 1];  // s1 = i
    [fp] = [[ap - 4] + 2];  // s2 = 2
    [ap] = [ap - 4] + 6, ap++;  // ptr' = ptr + 6
    [ap] = [[ap - 5] + 3], ap++;  // h' = hades(h, i, 2)[0]
    [ap] = [ap - 4] + 1, ap++;  // i' = i + 1
    [ap] = [ap - 1] + (-64), ap++;  // d = i' - 64
    jmp body if [ap - 1] != 0;
    [ap] = [ap - 4], ap++;  // return poseidon_ptr
    [ap] = [ap - 4], ap++;  // return h
    ret;
}

func main{output_ptr: felt*, poseidon_ptr: PoseidonBuiltin*}() {
    let h = chain();
    serialize_word(h);
    return ();
}
