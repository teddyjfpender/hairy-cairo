// Cairo 0 counterpart of programs/u256_add_loop with the standard library uint256_add
// (which range-checks the result limbs) and an explicit no-carry assertion (checked add).
%builtins range_check
from starkware.cairo.common.uint256 import Uint256, uint256_add

func loop{range_check_ptr}(n: felt, acc: Uint256, x: Uint256) -> Uint256 {
    if (n == 0) {
        return acc;
    }
    let (acc2, c1) = uint256_add(acc, x);
    assert c1 = 0;
    let (x2, c2) = uint256_add(x, Uint256(1, 0));
    assert c2 = 0;
    return loop(n - 1, acc2, x2);
}

func main{range_check_ptr}() {
    let r = loop(500, Uint256(0, 1), Uint256(2 ** 128 - 1, 0));
    assert r.low = 124250;
    assert r.high = 501;
    return ();
}
