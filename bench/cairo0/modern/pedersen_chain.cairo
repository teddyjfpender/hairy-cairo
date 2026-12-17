// h <- pedersen(h, i) for i in [0, 64) from h = 0.
use core::pedersen::pedersen;

fn main() -> felt252 {
    let mut h: felt252 = 0;
    let mut i: felt252 = 0;
    while i != 64 {
        h = pedersen(h, i);
        i += 1;
    }
    h
}
