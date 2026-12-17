// Cairo 0 counterpart of bench/programs/u256_mulmod: 200 modular u256 multiplications.
%builtins range_check
from starkware.cairo.common.uint256 import Uint256, uint256_mul_div_mod

func power{range_check_ptr}(n: felt, acc: Uint256, base: Uint256, m: Uint256) -> Uint256 {
    if (n == 0) {
        return acc;
    }
    let (_, _, r) = uint256_mul_div_mod(acc, base, m);
    return power(n - 1, r, base, m);
}

func main{range_check_ptr}() {
    let p = Uint256(1, 0x8000000000000110000000000000000);
    let r = power(200, Uint256(1, 0), Uint256(0x123456789abcdef0123456789abcdef, 0), p);
    assert r.low = 31314731919875899294618079840534338177;
    assert r.high = 4090098069840308130363142576719479518;
    return ();
}
