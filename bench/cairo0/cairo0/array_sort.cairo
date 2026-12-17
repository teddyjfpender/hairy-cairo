// Fill an array with v_i = i * (64 - i) for i in [0, 64), sum it (u32-checked), bubble-sort it
// (one pass writes a new array; repeat until no swap), output
// (sum, sorted[0], sorted[63], checksum sum((i + 1) * sorted[i])).
// Expert choices: one range check for the whole sum (all terms are u32 and non-negative, so the
// final sum fits u32 iff every prefix does: same success/failure as checked adds), and a
// hint-guided comparison costing one range-check cell.
%builtins output range_check
from starkware.cairo.common.alloc import alloc
from starkware.cairo.common.serialize import serialize_word

const SHIFT_32 = 2 ** 128 - 2 ** 32;

// 1 if a > b else 0, for a, b < 2**128.
func is_gt{range_check_ptr}(a: felt, b: felt) -> felt {
    alloc_locals;
    local res;
    %{ ids.res = 1 if ids.a > ids.b else 0 %}
    if (res == 0) {
        assert [range_check_ptr] = b - a;
        let range_check_ptr = range_check_ptr + 1;
        return 0;
    }
    assert [range_check_ptr] = a - b - 1;
    let range_check_ptr = range_check_ptr + 1;
    return 1;
}

func fill(out: felt*, i: felt) {
    if (i == 64) {
        return ();
    }
    assert out[i] = i * (64 - i);
    return fill(out, i + 1);
}

func sum(values: felt*, n: felt, acc: felt) -> felt {
    if (n == 0) {
        return acc;
    }
    return sum(values + 1, n - 1, acc + [values]);
}

func pass_rec{range_check_ptr}(
    values: felt*, remaining: felt, carry: felt, out: felt*, swapped: felt
) -> felt {
    alloc_locals;
    if (remaining == 0) {
        assert [out] = carry;
        return swapped;
    }
    local next = [values];
    let gt = is_gt(carry, next);
    if (gt != 0) {
        assert [out] = next;
        return pass_rec(values + 1, remaining - 1, carry, out + 1, 1);
    }
    assert [out] = carry;
    return pass_rec(values + 1, remaining - 1, next, out + 1, swapped);
}

func sort{range_check_ptr}(values: felt*, n: felt) -> felt* {
    alloc_locals;
    let (local out: felt*) = alloc();
    let swapped = pass_rec(values + 1, n - 1, [values], out, 0);
    if (swapped == 0) {
        return out;
    }
    return sort(out, n);
}

func checksum(values: felt*, n: felt, i: felt, acc: felt) -> felt {
    if (n == 0) {
        return acc;
    }
    return checksum(values + 1, n - 1, i + 1, acc + i * [values]);
}

func main{output_ptr: felt*, range_check_ptr}() {
    alloc_locals;
    let (values: felt*) = alloc();
    fill(values, 0);
    let s = sum(values, 64, 0);
    assert [range_check_ptr] = s + SHIFT_32;
    let range_check_ptr = range_check_ptr + 1;
    let sorted = sort(values, 64);
    local sorted_ptr: felt* = sorted;
    local s_saved = s;
    let c = checksum(sorted_ptr, 64, 1, 0);
    serialize_word(s_saved);
    serialize_word(sorted_ptr[0]);
    serialize_word(sorted_ptr[63]);
    serialize_word(c);
    return ();
}
