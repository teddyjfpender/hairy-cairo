// Balance transfers through a Felt252Dict<u128>: 8 accounts start at 100; 64 transfers
// (8 rounds x 8 accounts): from = k, to = 7 - k, amount = 10 * round + k + 1, applied only
// if the sender can afford it (checked u128 sub/add). Return
// (total balance, felt checksum sum((k + 1) * balance[k]), number applied).
use core::dict::Felt252Dict;

fn main() -> (u128, felt252, u32) {
    let mut bal: Felt252Dict<u128> = Default::default();
    for k in 0..8_u32 {
        bal.insert(k.into(), 100);
    }
    let mut applied: u32 = 0;
    for round in 0..8_u128 {
        for k in 0..8_u32 {
            let from: felt252 = k.into();
            let to: felt252 = (7 - k).into();
            let amount: u128 = 10 * round + k.into() + 1;
            let from_balance = bal.get(from);
            if amount <= from_balance {
                bal.insert(from, from_balance - amount);
                let to_balance = bal.get(to);
                bal.insert(to, to_balance + amount);
                applied += 1;
            }
        }
    }
    let mut total: u128 = 0;
    let mut check: felt252 = 0;
    for k in 0..8_u32 {
        let b = bal.get(k.into());
        total += b;
        check += (k + 1).into() * b.into();
    }
    (total, check, applied)
}
