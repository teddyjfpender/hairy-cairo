// The Pedersen builtin.
use core::pedersen::pedersen;

fn main() -> felt252 {
    let mut h: felt252 = 0;
    let mut i: felt252 = 0;
    while i != 8 {
        h = pedersen(h, i);
        i += 1;
    }
    h
}
