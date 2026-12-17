// acc <- 3*acc + i for i in [0, 1000); output acc (felt252).
// Target shape for hairy-cairo's loop-native backend (not a Cairo 0 baseline): unrolled 8 times.
// Inside a block, i stays in one cell and the per-step "+ j" is folded into a compile-time offset:
// z_j = acc_j + c_j with c_0 = 0 and c_{j+1} = 3 c_j - j, so z_{j+1} = 3 z_j + i (2 steps).
// c_1..c_8 = 0, -1, -5, -18, -58, -179, -543, -1636. One correction at block end restores
// acc = z_8 - c_8. This is the affine induction-variable rewrite a certified felt252 rule can
// justify (felt252 is a field; the identity holds for every i).
%builtins output
from starkware.cairo.common.serialize import serialize_word

func loop() -> felt {
    // Frame shape at the loop head: [acc, i, d] with d = i - 1000.
    [ap] = 0, ap++;
    [ap] = 0, ap++;
    [ap] = -1000, ap++;
    body:
    // i is at ap-2 at the head; after each push its offset grows by one.
    [ap] = [ap - 3] * 3, ap++;  // t0 = 3 * z0 (z0 = acc)
    [ap] = [ap - 1] + [ap - 3], ap++;  // z1 = t0 + i
    [ap] = [ap - 1] * 3, ap++;
    [ap] = [ap - 1] + [ap - 5], ap++;  // z2
    [ap] = [ap - 1] * 3, ap++;
    [ap] = [ap - 1] + [ap - 7], ap++;  // z3
    [ap] = [ap - 1] * 3, ap++;
    [ap] = [ap - 1] + [ap - 9], ap++;  // z4
    [ap] = [ap - 1] * 3, ap++;
    [ap] = [ap - 1] + [ap - 11], ap++;  // z5
    [ap] = [ap - 1] * 3, ap++;
    [ap] = [ap - 1] + [ap - 13], ap++;  // z6
    [ap] = [ap - 1] * 3, ap++;
    [ap] = [ap - 1] + [ap - 15], ap++;  // z7
    [ap] = [ap - 1] * 3, ap++;
    [ap] = [ap - 1] + [ap - 17], ap++;  // z8
    [ap] = [ap - 1] + 1636, ap++;  // acc8 = z8 - c8
    [ap] = [ap - 19] + 8, ap++;  // i' = i + 8
    [ap] = [ap - 19] + 8, ap++;  // d' = d + 8; frame is now [acc8, i', d']
    jmp body if [ap - 1] != 0;
    [ap] = [ap - 3], ap++;
    ret;
}

func main{output_ptr: felt*}() {
    let acc = loop();
    serialize_word(acc);
    return ();
}
