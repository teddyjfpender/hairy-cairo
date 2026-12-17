// Cairo 0 counterpart of bench/programs/pedersen_chain: 256 chained Pedersen hashes.
%builtins pedersen
from starkware.cairo.common.cairo_builtins import HashBuiltin
from starkware.cairo.common.hash import hash2

func chain{hash_ptr: HashBuiltin*}(i: felt, n: felt, h: felt) -> felt {
    if (i == n) {
        return h;
    }
    let (h2) = hash2(h, i);
    return chain(i + 1, n, h2);
}

func main{pedersen_ptr: HashBuiltin*}() {
    let hash_ptr = pedersen_ptr;
    with hash_ptr {
        let r = chain(0, 256, 0);
    }
    let pedersen_ptr = hash_ptr;
    assert r = 2358627702542961939736331848492602126249704213588537153901490682686837321416;
    return ();
}
