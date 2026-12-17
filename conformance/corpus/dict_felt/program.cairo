// Felt252Dict: inserts, reads and the squash at the end of its lifetime.
#[inline(never)]
fn histogram(n: felt252) -> felt252 {
    let mut counts: Felt252Dict<felt252> = Default::default();
    let mut i: felt252 = 0;
    while i != n {
        let key: u256 = (i * i + 3).into();
        let bucket: felt252 = (key % 5).try_into().unwrap();
        counts.insert(bucket, counts.get(bucket) + 1);
        i += 1;
    }
    counts.get(0) * 1000 + counts.get(3) * 10 + counts.get(4)
}

fn main() -> felt252 {
    histogram(20)
}
