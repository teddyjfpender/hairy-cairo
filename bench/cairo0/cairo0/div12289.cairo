// Bounded division: (q, r) = divmod(x, 12289) for x = 16777213 * i + 12345, i in [0, 256);
// output (sum of q, sum of r). Idiomatic: unsigned_div_rem from the standard library; the sums
// carry one u32 range check per add (as the modern source's checked u32 adds).
// Elision (README rule: provable from the program text): x = 16777213 * i + 12345 is computed
// as a felt without the u32 mul and add checks the modern main performs; i < 256 keeps it < 2**32.
%builtins output range_check
from starkware.cairo.common.math import unsigned_div_rem
from starkware.cairo.common.serialize import serialize_word

const SHIFT_32 = 2 ** 128 - 2 ** 32;

func run{range_check_ptr}(sq: felt, sr: felt, i: felt) -> (felt, felt) {
    alloc_locals;
    if (i == 256) {
        return (sq, sr);
    }
    let (q, r) = unsigned_div_rem(16777213 * i + 12345, 12289);
    local sq2 = sq + q;
    local sr2 = sr + r;
    assert [range_check_ptr] = sq2 + SHIFT_32;
    assert [range_check_ptr + 1] = sr2 + SHIFT_32;
    let range_check_ptr = range_check_ptr + 2;
    return run(sq2, sr2, i + 1);
}

func main{output_ptr: felt*, range_check_ptr}() {
    let (sq, sr) = run(0, 0, 0);
    serialize_word(sq);
    serialize_word(sr);
    return ();
}
