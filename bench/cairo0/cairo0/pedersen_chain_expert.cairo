// h <- pedersen(h, i) for i in [0, 64) from h = 0.
// Expert: ap-based loop writing builtin cells directly, 7 instructions per iteration.
%builtins output pedersen
from starkware.cairo.common.cairo_builtins import HashBuiltin
from starkware.cairo.common.serialize import serialize_word

func chain{hash_ptr: HashBuiltin*}() -> felt {
    // Frame shape: [ptr, h, i, d] with d = i - 64.
    [ap] = [fp - 3], ap++;
    [ap] = 0, ap++;
    [ap] = 0, ap++;
    [ap] = -64, ap++;
    body:
    [ap - 3] = [[ap - 4] + 0];  // x = h
    [ap - 2] = [[ap - 4] + 1];  // y = i
    [ap] = [ap - 4] + 3, ap++;  // ptr' = ptr + 3
    [ap] = [[ap - 5] + 2], ap++;  // h' = pedersen(h, i)
    [ap] = [ap - 4] + 1, ap++;  // i' = i + 1
    [ap] = [ap - 1] + (-64), ap++;  // d = i' - 64
    jmp body if [ap - 1] != 0;
    [ap] = [ap - 4], ap++;  // return hash_ptr
    [ap] = [ap - 4], ap++;  // return h
    ret;
}

func main{output_ptr: felt*, pedersen_ptr: HashBuiltin*}() {
    let h = chain{hash_ptr=pedersen_ptr}();
    serialize_word(h);
    return ();
}
