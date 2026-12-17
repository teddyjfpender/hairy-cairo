// The Poseidon builtin over a span.
use core::poseidon::poseidon_hash_span;

fn main() -> felt252 {
    let data: Array<felt252> = array![1, 2, 3, 4, 5, 6, 7];
    poseidon_hash_span(data.span())
}
