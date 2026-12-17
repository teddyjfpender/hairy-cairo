// acc <- 3*acc + i for i in [0, 1000); output acc (felt252).
%builtins output
from starkware.cairo.common.serialize import serialize_word

func loop(acc: felt, i: felt) -> felt {
    if (i == 1000) {
        return acc;
    }
    return loop(acc * 3 + i, i + 1);
}

func main{output_ptr: felt*}() {
    let acc = loop(0, 0);
    serialize_word(acc);
    return ();
}
