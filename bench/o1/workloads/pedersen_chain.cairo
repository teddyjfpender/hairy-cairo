// h <- pedersen(h, i) for i in [0, n) from h = 0. n is a runtime input (64 on the scoreboard).
use core::pedersen::pedersen;

fn main(n: felt252) -> felt252 {
    let mut h: felt252 = 0;
    let mut i: felt252 = 0;
    while i != n {
        h = pedersen(h, i);
        i += 1;
    }
    h
}
