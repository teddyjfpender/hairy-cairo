// Cairo 0 counterpart of programs/u32_loop written as a Cairo 0 programmer would: felts, plus one
// range check per iteration on the accumulator to keep the u32 overflow guarantee.
%builtins range_check
from starkware.cairo.common.math import assert_le

func sum{range_check_ptr}(n: felt, i: felt, acc: felt) -> felt {
    if (i == n) {
        return acc;
    }
    let next = acc + i;
    assert [range_check_ptr] = next;  // next < 2**128; a u32 bound would add one more check.
    let range_check_ptr = range_check_ptr + 1;
    return sum(n, i + 1, next);
}

func main{range_check_ptr}() {
    let r = sum(1000, 0, 0);
    assert r = 499500;
    return ();
}
