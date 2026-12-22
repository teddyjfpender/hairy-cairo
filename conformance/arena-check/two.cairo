use core::dict::Felt252Dict;

// The program of `conformance/dishonest-memory/dicts.cairo` as an executable.
fn main(input: Span<felt252>, mut output: Array<felt252>) -> Array<felt252> {
    let mut first: Felt252Dict<felt252> = Default::default();
    first.insert(5, 42);
    let mut second: Felt252Dict<felt252> = Default::default();
    output.append(second.get(5));
    first.squash();
    second.squash();
    output
}
