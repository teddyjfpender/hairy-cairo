// u128_checked as a jmp loop (same kernel call, same 6 range checks per iteration).
// Checked integer kernel: acc + (x * x + 7) * 1000003 over x = 1000 * i + 5 for i in [0, n).
// n is a runtime input. bench/cairo0/cairo0/u128_checked.cairo with the trip count opaque: the
// elision of the u64 checks on 1000 * i + 5 (justified there by the literal bound i < 300) is no
// longer available, so run() performs them (one range-check cell each, as the modern source's
// checked u64 mul and add). The kernel is unchanged: one cell per checked operation.
%builtins output range_check
from starkware.cairo.common.serialize import serialize_word

const SHIFT_64 = 2 ** 128 - 2 ** 64;  // v + SHIFT_64 < 2**128  <=>  v < 2**64 (for 0 <= v < 2**128)

func kernel{range_check_ptr}(acc: felt, x: felt) -> felt {
    let sq = x * x;
    assert [range_check_ptr] = sq + SHIFT_64;
    let t = sq + 7;
    assert [range_check_ptr + 1] = t + SHIFT_64;
    let p = t * 1000003;
    assert [range_check_ptr + 2] = p;
    let s = acc + p;
    assert [range_check_ptr + 3] = s;
    let range_check_ptr = range_check_ptr + 4;
    return s;
}

func run{range_check_ptr}(n: felt) -> felt {
    if (n == 0) {
        return 0;
    }
    tempvar range_check_ptr = range_check_ptr;
    tempvar acc = 0;
    tempvar i = 0;
    tempvar d = n;
    body:
    let range_check_ptr = [ap - 4];
    let acc = [ap - 3];
    let i = [ap - 2];
    tempvar m = 1000 * i;
    assert [range_check_ptr] = m + SHIFT_64;
    tempvar x = m + 5;
    assert [range_check_ptr + 1] = x + SHIFT_64;
    let range_check_ptr = range_check_ptr + 2;
    let acc2 = kernel(acc, x);
    tempvar i2 = i + 1;
    tempvar d2 = n - i2;
    jmp body if d2 != 0;
    return acc2;
}

func main{output_ptr: felt*, range_check_ptr}() {
    alloc_locals;
    local n;
    %{ ids.n = program_input['n'] %}
    let acc = run(n);
    serialize_word(acc);
    return ();
}
