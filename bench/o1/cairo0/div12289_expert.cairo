// Bounded division, expert form, with the trip count n a runtime input.
// bench/cairo0/cairo0/div12289_expert.cairo with n opaque: the elision of the u32 checks on
// x = 16777213 * i + 12345 (justified there by the literal bound i < 256) is no longer available,
// so run() performs them (one range-check cell each, as the modern source's checked u32 mul and
// add). reduce() is unchanged: the 3-range-check shape (hint divmod; r >= 0, r < 12289, q < 2**128).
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

func run{range_check_ptr}(sq: felt, sr: felt, i: felt, n: felt) -> (felt, felt) {
    alloc_locals;
    if (i == n) {
        return (sq, sr);
    }
    // i < n < 2**32, so 16777213 * i < 2**56 is exact; check it fits u32, then the + 12345.
    tempvar m = 16777213 * i;
    assert [range_check_ptr] = m + SHIFT_32;
    tempvar x = m + 12345;
    assert [range_check_ptr + 1] = x + SHIFT_32;
    let range_check_ptr = range_check_ptr + 2;
    let (q, r) = reduce(x);
    local sq2 = sq + q;
    local sr2 = sr + r;
    assert [range_check_ptr] = sq2 + SHIFT_32;
    assert [range_check_ptr + 1] = sr2 + SHIFT_32;
    let range_check_ptr = range_check_ptr + 2;
    return run(sq2, sr2, i + 1, n);
}

func main{output_ptr: felt*, range_check_ptr}() {
    alloc_locals;
    local n;
    %{ ids.n = program_input['n'] %}
    let (sq, sr) = run(0, 0, 0, n);
    serialize_word(sq);
    serialize_word(sr);
    return ();
}
