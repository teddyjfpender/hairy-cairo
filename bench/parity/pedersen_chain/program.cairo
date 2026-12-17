// bench/cairo0/modern/pedersen_chain.cairo with its constants as run-time inputs (REQ-EFF-3):
// h <- pedersen(h, i) for i in [0, n) from h = h0.
use core::pedersen::pedersen;

fn main(h0: felt252, n: felt252) -> felt252 {
    let mut h: felt252 = h0;
    let mut i: felt252 = 0;
    while i != n {
        h = pedersen(h, i);
        i += 1;
    }
    h
}
