// 400 Felt252Dict updates over 32 keys, then the squash: dictionary and segment-arena cost.
#[inline(never)]
fn churn(n: felt252) -> felt252 {
    let mut dict: Felt252Dict<felt252> = Default::default();
    let mut i: felt252 = 0;
    let mut key: felt252 = 7;
    while i != n {
        let k: u256 = key.into();
        let slot: felt252 = (k % 32).try_into().unwrap();
        dict.insert(slot, dict.get(slot) + i);
        key = key * 31 + 17;
        i += 1;
    }
    let mut sum = 0;
    let mut j: felt252 = 0;
    while j != 32 {
        sum += dict.get(j);
        j += 1;
    }
    sum
}

fn main() -> felt252 {
    churn(400)
}
