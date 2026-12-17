// Checked integer kernel: acc + (x * x + 7) * 1000003, with u64 then u128 overflow checks,
// over x = 1000 * i + 5 for i in [0, 300).
// The kernel treats its arguments as opaque u128 / u64 values and performs one range-check cell
// per checked operation of the modern source (u64 mul, u64 add, u128 mul, u128 add). The loop
// counter is a felt (its bound is evident), as a Cairo 0 author would write it.
// Elision (README rule: provable from the program text): x = 1000 * i + 5 is computed as a felt
// in run() without the u64 mul and add checks the modern main performs; i < 300 bounds it.
%builtins output range_check
from starkware.cairo.common.serialize import serialize_word

const SHIFT_64 = 2 ** 128 - 2 ** 64;  // v + SHIFT_64 < 2**128  <=>  v < 2**64 (for 0 <= v < 2**128)

func kernel{range_check_ptr}(acc: felt, x: felt) -> felt {
    // x < 2**64, so x * x < 2**128 is exact; check it fits u64.
    let sq = x * x;
    assert [range_check_ptr] = sq + SHIFT_64;
    let t = sq + 7;
    assert [range_check_ptr + 1] = t + SHIFT_64;
    // t < 2**64 and 1000003 < 2**20: the product is exact; check it fits u128.
    let p = t * 1000003;
    assert [range_check_ptr + 2] = p;
    let s = acc + p;
    assert [range_check_ptr + 3] = s;
    let range_check_ptr = range_check_ptr + 4;
    return s;
}

func run{range_check_ptr}(acc: felt, i: felt) -> felt {
    if (i == 300) {
        return acc;
    }
    let acc2 = kernel(acc, 1000 * i + 5);
    return run(acc2, i + 1);
}

func main{output_ptr: felt*, range_check_ptr}() {
    let acc = run(0, 0);
    serialize_word(acc);
    return ();
}
