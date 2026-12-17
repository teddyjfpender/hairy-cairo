// h <- hades_permutation(h, i, 2).0 (= Cairo 0 poseidon_hash(h, i)) for i in [0, n) from 0.
// n is a runtime input (64 on the scoreboard).
use core::poseidon::hades_permutation;

fn main(n: felt252) -> felt252 {
    let mut h: felt252 = 0;
    let mut i: felt252 = 0;
    while i != n {
        let (s0, _, _) = hades_permutation(h, i, 2);
        h = s0;
        i += 1;
    }
    h
}
