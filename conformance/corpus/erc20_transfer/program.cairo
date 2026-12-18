// ERC20-like transfers: balances in a Felt252Dict keyed by account, with the
// insufficient-balance check a token contract makes (storage-free).
#[derive(Copy, Drop)]
struct Transfer {
    from: felt252,
    to: felt252,
    amount: u128,
}

#[inline(never)]
fn apply(ref balances: Felt252Dict<u128>, t: Transfer) -> bool {
    let from_balance = balances.get(t.from);
    if from_balance < t.amount {
        return false;
    }
    balances.insert(t.from, from_balance - t.amount);
    balances.insert(t.to, balances.get(t.to) + t.amount);
    true
}

fn main() -> (u128, u128, u128, u32) {
    let alice = 'alice';
    let bob = 'bob';
    let carol = 'carol';
    let mut balances: Felt252Dict<u128> = Default::default();
    balances.insert(alice, 1000);
    let transfers = array![
        Transfer { from: alice, to: bob, amount: 250 },
        Transfer { from: bob, to: carol, amount: 100 },
        Transfer { from: carol, to: alice, amount: 500 },
        Transfer { from: alice, to: carol, amount: 750 },
        Transfer { from: bob, to: alice, amount: 150 },
    ];
    let mut failed: u32 = 0;
    for t in transfers {
        if !apply(ref balances, t) {
            failed += 1;
        }
    };
    (balances.get(alice), balances.get(bob), balances.get(carol), failed)
}
