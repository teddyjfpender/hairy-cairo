// Bounded division, expert form: the reduce kernel is the 3-range-check shape used by the
// compiler challenge's reviewed CASM (ccc/assurance/shifted.casm): hint divmod, check
// r + (2**128 - 12289) (r < 12289), r (r >= 0) and q (q < 2**128, so 12289*q + r cannot wrap).
// Elision (README rule: provable from the program text): x = 16777213 * i + 12345 is computed
// as a felt without the u32 mul and add checks the modern main performs; i < 256 keeps it < 2**32.
%builtins output range_check
from starkware.cairo.common.serialize import serialize_word

const SHIFT_32 = 2 ** 128 - 2 ** 32;

func reduce{range_check_ptr}(x: felt) -> (q: felt, r: felt) {
    alloc_locals;
    local q;
    local r;
    %{ ids.q, ids.r = divmod(ids.x, 12289) %}
    assert [range_check_ptr] = r;
    assert [range_check_ptr + 1] = r + (2 ** 128 - 12289);
    assert [range_check_ptr + 2] = q;
    assert x = q * 12289 + r;
    let range_check_ptr = range_check_ptr + 3;
    return (q, r);
}

func run{range_check_ptr}(sq: felt, sr: felt, i: felt) -> (felt, felt) {
    alloc_locals;
    if (i == 256) {
        return (sq, sr);
    }
    let (q, r) = reduce(16777213 * i + 12345);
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
