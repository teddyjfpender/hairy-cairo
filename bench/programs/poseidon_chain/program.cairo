// 256 chained Poseidon hashes: builtin-heavy.
use core::poseidon::hades_permutation;

#[inline(never)]
fn chain(n: u32) -> felt252 {
    let mut s0: felt252 = 1;
    let mut s1: felt252 = 2;
    let mut s2: felt252 = 3;
    let mut i: u32 = 0;
    while i != n {
        let (a, b, c) = hades_permutation(s0, s1, s2);
        s0 = a;
        s1 = b;
        s2 = c;
        i += 1;
    }
    s0
}

fn main() -> felt252 {
    chain(256)
}
