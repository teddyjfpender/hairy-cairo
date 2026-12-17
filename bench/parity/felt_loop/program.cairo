// bench/cairo0/modern/felt_loop.cairo with its constants as run-time inputs (REQ-EFF-3):
// acc <- 3*acc + i for i in [0, n) from acc = acc0; return acc (felt252).
fn main(n: felt252, acc0: felt252) -> felt252 {
    let mut acc: felt252 = acc0;
    let mut i: felt252 = 0;
    while i != n {
        acc = acc * 3 + i;
        i += 1;
    }
    acc
}
