// h <- hades_permutation(h, i, 2).0 (= Cairo 0 poseidon_hash(h, i)) for i in [0, 64) from 0.
use core::poseidon::hades_permutation;

fn main() -> felt252 {
    let mut h: felt252 = 0;
    let mut i: felt252 = 0;
    while i != 64 {
        let (s0, _, _) = hades_permutation(h, i, 2);
        h = s0;
        i += 1;
    }
    h
}
