// Census: an ERC20-like ledger without Starknet storage. 16 accounts with u128 balances in a
// Felt252Dict; 200 transfers, each a checked debit (panics on insufficient balance) and a checked
// credit. Storage syscalls are deliberately out of scope (they are not compiler-controlled).
use core::dict::Felt252Dict;

#[inline(never)]
fn transfer(ref balances: Felt252Dict<u128>, from: felt252, to: felt252, amount: u128) {
    let from_balance = balances.get(from);
    assert(from_balance >= amount, 'insufficient balance');
    balances.insert(from, from_balance - amount);
    let to_balance = balances.get(to);
    balances.insert(to, to_balance + amount);
}

fn main() -> u128 {
    let mut balances: Felt252Dict<u128> = Default::default();
    let mut k: felt252 = 0;
    while k != 16 {
        balances.insert(k, 1000000);
        k += 1;
    }
    let mut i: u32 = 0;
    while i != 200 {
        let from: felt252 = (i % 16).into();
        let to: felt252 = ((i * 7 + 3) % 16).into();
        transfer(ref balances, from, to, (i + 1).into());
        i += 1;
    }
    balances.get(0) + balances.get(5)
}
