// Cairo 0 counterpart of programs/felt_loop: sum of 0..999 over felts, tail recursion.
func sum(n: felt, i: felt, acc: felt) -> felt {
    if (i == n) {
        return acc;
    }
    return sum(n, i + 1, acc + i);
}

func main() {
    let r = sum(1000, 0, 0);
    assert r = 499500;
    return ();
}
