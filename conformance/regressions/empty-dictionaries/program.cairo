// Four dictionaries, of which only the third is used. An empty dictionary
// segment has the base of the next segment after relocation, so the segment
// arena holds repeated starts and ends. tools/check_contracts.py runs it as a
// control of the dictionary contracts (docs/spec/02-trust-base.md).
fn main() -> felt252 {
    let _first: Felt252Dict<felt252> = Default::default();
    let _second: Felt252Dict<felt252> = Default::default();
    let mut third: Felt252Dict<felt252> = Default::default();
    let _fourth: Felt252Dict<felt252> = Default::default();
    third.insert(7, 5);
    third.get(7) + third.get(8)
}
