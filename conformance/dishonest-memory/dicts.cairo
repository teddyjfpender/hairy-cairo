use core::dict::{Felt252Dict, Felt252DictTrait, SquashedFelt252DictTrait};

fn fresh_read(k: felt252, v: felt252) -> felt252 {
    let mut first: Felt252Dict<felt252> = Default::default();
    first.insert(k, v);
    let mut second: Felt252Dict<felt252> = Default::default();
    let seen = second.get(k);
    first.squash();
    second.squash();
    seen
}
