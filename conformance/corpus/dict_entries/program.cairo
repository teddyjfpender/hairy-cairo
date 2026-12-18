use core::dict::{Felt252Dict, Felt252DictTrait, SquashedFelt252DictTrait};

fn main() -> u32 {
    let mut d: Felt252Dict<felt252> = Default::default();
    d.insert(8, 51);
    d.insert(8, 13);
    d.insert(3, 27);
    d.squash().into_entries().len()
}
