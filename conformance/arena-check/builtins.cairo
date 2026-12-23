use core::dict::Felt252Dict;
use core::pedersen::pedersen;

// More builtins, a loop over dictionaries and a panic: another header around the same check.
fn main(mut input: Span<felt252>, mut output: Array<felt252>) -> Array<felt252> {
    while let Some(word) = input.pop_front() {
        let mut seen: Felt252Dict<u8> = Default::default();
        seen.insert(*word, 1);
        assert(seen.get(pedersen(*word, 1)) == 0, 'collision');
        output.append(*word);
    }
    output
}
