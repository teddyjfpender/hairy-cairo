// h <- poseidon_hash(h, i) (= hades(h, i, 2)[0]) for i in [0, 64) from h = 0.
%builtins output poseidon
from starkware.cairo.common.builtin_poseidon.poseidon import poseidon_hash
from starkware.cairo.common.cairo_builtins import PoseidonBuiltin
from starkware.cairo.common.serialize import serialize_word

func chain{poseidon_ptr: PoseidonBuiltin*}(h: felt, i: felt) -> felt {
    if (i == 64) {
        return h;
    }
    let (h2) = poseidon_hash(h, i);
    return chain(h2, i + 1);
}

func main{output_ptr: felt*, poseidon_ptr: PoseidonBuiltin*}() {
    let h = chain(0, 0);
    serialize_word(h);
    return ();
}
