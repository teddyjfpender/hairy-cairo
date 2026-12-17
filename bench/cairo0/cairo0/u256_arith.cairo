// Checked u256 kernel: acc + a * b (overflow-checked mul and add), 32 times, with
// a = (2**128 + 0x1234567890abcdef1234567890abcdef + i), b = 0xfedcba9876543210fedcba98.
// Uses the Cairo 0 standard library (uint256_mul, uint256_add); overflow is rejected by
// asserting the high half of the product and the carry are zero.
%builtins output range_check
from starkware.cairo.common.serialize import serialize_word
from starkware.cairo.common.uint256 import Uint256, uint256_add, uint256_mul

func kernel{range_check_ptr}(acc: Uint256, a: Uint256, b: Uint256) -> Uint256 {
    let (low, high) = uint256_mul(a, b);
    assert high.low = 0;
    assert high.high = 0;
    let (res, carry) = uint256_add(acc, low);
    assert carry = 0;
    return res;
}

func run{range_check_ptr}(acc: Uint256, i: felt) -> Uint256 {
    if (i == 32) {
        return acc;
    }
    let a = Uint256(low=0x1234567890abcdef1234567890abcdef + i, high=1);
    let b = Uint256(low=0xfedcba9876543210fedcba98, high=0);
    let acc2 = kernel(acc, a, b);
    return run(acc2, i + 1);
}

func main{output_ptr: felt*, range_check_ptr}() {
    let acc = run(Uint256(0, 0), 0);
    serialize_word(acc.low);
    serialize_word(acc.high);
    return ();
}
