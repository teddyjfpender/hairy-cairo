// Cairo 0 counterpart of programs/array_sum_*: build a 500-felt array, then sum it.
from starkware.cairo.common.alloc import alloc

func build(a: felt*, i: felt, n: felt) {
    if (i == n) {
        return ();
    }
    assert a[i] = i;
    return build(a, i + 1, n);
}

func sum(a: felt*, n: felt) -> felt {
    if (n == 0) {
        return 0;
    }
    let rest = sum(a + 1, n - 1);
    return [a] + rest;
}

func main() {
    alloc_locals;
    let (local a: felt*) = alloc();
    build(a, 0, 500);
    let r = sum(a, 500);
    assert r = 124750;
    return ();
}
