// x <- (65537 * x + 23) mod 12289, 256 times from 17 (expected 3017).
// Idiomatic: unsigned_div_rem. x < 12289 after each step, so 65537 * x + 23 < 2**32 needs no
// overflow check (a Cairo 0 author proves it by hand; a compiler can prove it from the bound).
%builtins output range_check
from starkware.cairo.common.math import unsigned_div_rem
from starkware.cairo.common.serialize import serialize_word

func run{range_check_ptr}(x: felt, n: felt) -> felt {
    if (n == 0) {
        return x;
    }
    let (_, r) = unsigned_div_rem(x * 65537 + 23, 12289);
    return run(r, n - 1);
}

func main{output_ptr: felt*, range_check_ptr}() {
    let x = run(17, 256);
    serialize_word(x);
    return ();
}
