// Cairo 0 counterpart of bench/programs/poseidon_chain: 256 chained Hades permutations.
%builtins poseidon
from starkware.cairo.common.cairo_builtins import PoseidonBuiltin
from starkware.cairo.common.poseidon_state import PoseidonBuiltinState

func chain{poseidon_ptr: PoseidonBuiltin*}(n: felt, s0: felt, s1: felt, s2: felt) -> felt {
    if (n == 0) {
        return s0;
    }
    assert poseidon_ptr.input = PoseidonBuiltinState(s0=s0, s1=s1, s2=s2);
    let out = poseidon_ptr.output;
    let poseidon_ptr = poseidon_ptr + PoseidonBuiltin.SIZE;
    return chain(n - 1, out.s0, out.s1, out.s2);
}

func main{poseidon_ptr: PoseidonBuiltin*}() {
    let r = chain(256, 1, 2, 3);
    assert r = 3132302137196833110001276774462042487825531660204731606970507578994915464413;
    return ();
}
