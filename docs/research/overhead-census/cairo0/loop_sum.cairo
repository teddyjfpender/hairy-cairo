// Cairo 0 counterpart of conformance/corpus/loop_sum: acc += i*i for i < 200, felts.
func loop(i: felt, acc: felt) -> felt {
    if (i == 200) {
        return acc;
    }
    return loop(i + 1, acc + i * i);
}

func main() {
    let r = loop(0, 0);
    assert r = 2646700;
    return ();
}
