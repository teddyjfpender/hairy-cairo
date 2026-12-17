// acc <- 3*acc + i for i in [0, 1000); output acc (felt252).
// Stronger Cairo 0 expert form (no unrolling): 4 instructions per iteration.
// With j = i - 1000 (runs -1000..-1) and w = acc + 500, the update acc' = 3 acc + i becomes
// w' = 3 w + j (felt252 field identity: 3(w - 500) + j + 1000 + 500 = 3w + j), and j doubles
// as the loop test. One correction at the end returns acc = w - 500.
%builtins output
from starkware.cairo.common.serialize import serialize_word

func loop() -> felt {
    // Frame shape at the loop head: [w, j].
    [ap] = 500, ap++;  // w = acc + 500 with acc = 0
    [ap] = -1000, ap++;  // j = i - 1000 with i = 0
    body:
    [ap] = [ap - 2] * 3, ap++;  // t = 3 w
    [ap] = [ap - 1] + [ap - 2], ap++;  // w' = t + j
    [ap] = [ap - 3] + 1, ap++;  // j' = j + 1
    jmp body if [ap - 1] != 0;
    // frame is now [.., t, w', j'] with w' at ap - 2
    [ap] = [ap - 2] + (-500), ap++;  // acc = w - 500
    ret;
}

func main{output_ptr: felt*}() {
    let acc = loop();
    serialize_word(acc);
    return ();
}
