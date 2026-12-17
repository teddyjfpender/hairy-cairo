// Felt252Dict entry API with u64 values.
use core::dict::Felt252DictEntryTrait;

#[inline(never)]
fn bump(n: u64) -> u64 {
    let mut dict: Felt252Dict<u64> = Default::default();
    let mut i: u64 = 0;
    while i != n {
        let key: felt252 = (i % 4).into();
        let (entry, value) = dict.entry(key);
        dict = entry.finalize(value + i);
        i += 1;
    }
    dict.get(0) + dict.get(1) * 2 + dict.get(3) * 3
}

fn main() -> u64 {
    bump(17)
}
