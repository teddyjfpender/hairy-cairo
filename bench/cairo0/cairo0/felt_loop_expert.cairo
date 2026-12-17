// acc <- 3*acc + i for i in [0, 1000); output acc (felt252).
// Expert form: an ap-based loop, 5 instructions per iteration (mul, add, add, add, jnz).
%builtins output
from starkware.cairo.common.serialize import serialize_word

func loop() -> felt {
    // Per-iteration frame shape: [t, acc, i, d] with d = i - 1000.
    [ap] = 0, ap++;
    [ap] = 0, ap++;
    [ap] = 0, ap++;
    [ap] = -1000, ap++;
    body:
    [ap] = [ap - 3] * 3, ap++;  // t = 3 * acc
    [ap] = [ap - 1] + [ap - 3], ap++;  // acc' = t + i
    [ap] = [ap - 4] + 1, ap++;  // i' = i + 1
    [ap] = [ap - 1] + (-1000), ap++;  // d = i' - 1000
    jmp body if [ap - 1] != 0;
    [ap] = [ap - 3], ap++;
    ret;
}

func main{output_ptr: felt*}() {
    let acc = loop();
    serialize_word(acc);
    return ();
}
