// cairo-compiler-challenge workloads/consumer: a batch of serialized transfers deserialized and
// applied (`process`), as the challenge's `transfer_batch` test builds it: transfer i moves 32
// from balance i to 7, for i < n (n a run-time input). Returns the count applied and the sums of
// the resulting balances.
#[derive(Copy, Drop, Serde)]
pub struct Transfer {
    pub from: u128,
    pub to: u128,
    pub amount: u128,
}

pub fn apply_transfer(tx: Transfer) -> Option<(u128, u128)> {
    if tx.amount > tx.from {
        return None;
    }
    Some((tx.from - tx.amount, tx.to + tx.amount))
}

pub fn process(mut input: Span<felt252>) -> Array<(u128, u128)> {
    let mut result = array![];
    while !input.is_empty() {
        let tx: Transfer = Serde::deserialize(ref input).expect('invalid transfer');
        if let Some(pair) = apply_transfer(tx) {
            result.append(pair);
        }
    }
    result
}

fn main(n: u32) -> (u32, u128, u128) {
    let mut input = array![];
    for i in 0..n {
        input.append(i.into());
        input.append(7);
        input.append(32);
    }
    let balances = process(input.span());
    let mut from_sum: u128 = 0;
    let mut to_sum: u128 = 0;
    for pair in balances.span() {
        let (f, t) = *pair;
        from_sum += f;
        to_sum += t;
    }
    (balances.len(), from_sum, to_sum)
}
