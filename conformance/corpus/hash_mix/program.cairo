// Poseidon over a span and a Pedersen HashState chain in one program.
use core::hash::HashStateTrait;
use core::pedersen::PedersenTrait;
use core::poseidon::poseidon_hash_span;

#[inline(never)]
fn mix(n: felt252) -> felt252 {
    let p = poseidon_hash_span(array![n, n + 1, n + 2, n + 3, n + 4].span());
    PedersenTrait::new(p).update(n).update(p).finalize()
}

fn main() -> felt252 {
    mix(42)
}
