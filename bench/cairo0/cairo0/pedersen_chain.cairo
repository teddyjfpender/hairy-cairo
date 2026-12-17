// h <- pedersen(h, i) for i in [0, 64) from h = 0.
%builtins output pedersen
from starkware.cairo.common.cairo_builtins import HashBuiltin
from starkware.cairo.common.hash import hash2
from starkware.cairo.common.serialize import serialize_word

func chain{hash_ptr: HashBuiltin*}(h: felt, i: felt) -> felt {
    if (i == 64) {
        return h;
    }
    let (h2) = hash2(h, i);
    return chain(h2, i + 1);
}

func main{output_ptr: felt*, pedersen_ptr: HashBuiltin*}() {
    let h = chain{hash_ptr=pedersen_ptr}(0, 0);
    serialize_word(h);
    return ();
}
