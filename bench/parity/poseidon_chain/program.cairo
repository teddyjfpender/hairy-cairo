// bench/cairo0/modern/poseidon_chain.cairo with its constants as run-time inputs (REQ-EFF-3):
// h <- hades_permutation(h, i, 2).0 (= Cairo 0 poseidon_hash(h, i)) for i in [0, n) from h0.
use core::poseidon::hades_permutation;

fn main(h0: felt252, n: felt252) -> felt252 {
    let mut h: felt252 = h0;
    let mut i: felt252 = 0;
    while i != n {
        let (s0, _, _) = hades_permutation(h, i, 2);
        h = s0;
        i += 1;
    }
    h
}
