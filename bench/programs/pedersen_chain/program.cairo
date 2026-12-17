// 256 chained Pedersen hashes: builtin-heavy.
use core::pedersen::pedersen;

#[inline(never)]
fn chain(n: u32) -> felt252 {
    let mut h: felt252 = 0;
    let mut i: u32 = 0;
    while i != n {
        h = pedersen(h, i.into());
        i += 1;
    }
    h
}

fn main() -> felt252 {
    chain(256)
}
