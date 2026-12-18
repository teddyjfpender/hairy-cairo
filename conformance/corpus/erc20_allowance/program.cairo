// ERC20-like approve / transfer_from: allowances keyed by the Poseidon hash of
// (owner, spender), spent down on each transfer_from (storage-free).
use core::poseidon::PoseidonTrait;
use core::hash::{HashStateTrait, HashStateExTrait};

fn allowance_key(owner: felt252, spender: felt252) -> felt252 {
    PoseidonTrait::new().update_with(owner).update_with(spender).finalize()
}

#[inline(never)]
fn transfer_from(
    ref balances: Felt252Dict<u128>,
    ref allowances: Felt252Dict<u128>,
    spender: felt252,
    owner: felt252,
    to: felt252,
    amount: u128,
) -> Result<(), felt252> {
    let key = allowance_key(owner, spender);
    let allowed = allowances.get(key);
    if allowed < amount {
        return Result::Err('ERC20: insufficient allowance');
    }
    let balance = balances.get(owner);
    if balance < amount {
        return Result::Err('ERC20: insufficient balance');
    }
    allowances.insert(key, allowed - amount);
    balances.insert(owner, balance - amount);
    balances.insert(to, balances.get(to) + amount);
    Result::Ok(())
}

fn main() -> (u128, u128, u128, felt252) {
    let owner = 0x1234;
    let spender = 0x5678;
    let to = 0x9abc;
    let mut balances: Felt252Dict<u128> = Default::default();
    let mut allowances: Felt252Dict<u128> = Default::default();
    balances.insert(owner, 500);
    allowances.insert(allowance_key(owner, spender), 300);
    let mut last_error = 0;
    let amounts = array![100_u128, 150, 100, 50];
    for amount in amounts {
        match transfer_from(ref balances, ref allowances, spender, owner, to, amount) {
            Result::Ok(()) => {},
            Result::Err(e) => { last_error = e; },
        }
    };
    (balances.get(owner), balances.get(to), allowances.get(allowance_key(owner, spender)), last_error)
}
