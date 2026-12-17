// x <- (65537 * x + 23) mod 12289, 256 times from 17 (expected 3017).
// Expert: inline hint divmod with the 3-range-check reduction per step, tail-recursive loop.
%builtins output range_check
from starkware.cairo.common.serialize import serialize_word

func run{range_check_ptr}(x: felt, n: felt) -> felt {
    alloc_locals;
    if (n == 0) {
        return x;
    }
    local q;
    local r;
    %{ ids.q, ids.r = divmod(ids.x * 65537 + 23, 12289) %}
    assert [range_check_ptr] = r;
    assert [range_check_ptr + 1] = r + (2 ** 128 - 12289);
    assert [range_check_ptr + 2] = q;
    assert x * 65537 + 23 = q * 12289 + r;
    let range_check_ptr = range_check_ptr + 3;
    return run(r, n - 1);
}

func main{output_ptr: felt*, range_check_ptr}() {
    let x = run(17, 256);
    serialize_word(x);
    return ();
}
