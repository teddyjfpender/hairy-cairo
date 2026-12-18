// Event emission shape: serialize Transfer / Approval events into (keys, data)
// felt252 arrays the way #[derive(starknet::Event)] lays them out, u256 amounts
// as two limbs. The variant key is a short string here (the contract plugin's
// selector! is unavailable outside a Starknet crate).
#[derive(Copy, Drop, Serde)]
struct Transfer {
    from: felt252,
    to: felt252,
    value: u256,
}

#[derive(Copy, Drop, Serde)]
struct Approval {
    owner: felt252,
    spender: felt252,
    value: u256,
}

#[derive(Copy, Drop)]
enum Event {
    Transfer: Transfer,
    Approval: Approval,
}

#[inline(never)]
fn append_keys_and_data(event: Event, ref keys: Array<felt252>, ref data: Array<felt252>) {
    match event {
        Event::Transfer(t) => {
            keys.append('Transfer');
            keys.append(t.from);
            keys.append(t.to);
            t.value.serialize(ref data);
        },
        Event::Approval(a) => {
            keys.append('Approval');
            keys.append(a.owner);
            keys.append(a.spender);
            a.value.serialize(ref data);
        },
    }
}

fn main() -> (u32, u32, felt252) {
    let events = array![
        Event::Transfer(Transfer { from: 0, to: 0x1, value: 1_000_000_u256 }),
        Event::Approval(Approval { owner: 0x1, spender: 0x2, value: 0xffffffffffffffffffffffffffffffffffff_u256 }),
        Event::Transfer(Transfer { from: 0x1, to: 0x3, value: 42_u256 }),
    ];
    let mut keys = array![];
    let mut data = array![];
    for e in events {
        append_keys_and_data(e, ref keys, ref data);
    };
    let mut digest = 0;
    for k in keys.span() {
        digest = digest * 7 + *k;
    };
    for d in data.span() {
        digest = digest * 11 + *d;
    };
    (keys.len(), data.len(), digest)
}
