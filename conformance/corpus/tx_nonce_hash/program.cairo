// Account nonce and replay protection: hash each transaction (Poseidon over its
// fields), reject stale nonces and repeated hashes.
use core::poseidon::poseidon_hash_span;

#[derive(Copy, Drop)]
struct Tx {
    sender: felt252,
    nonce: u64,
    tip: u128,
    call_hash: felt252,
}

fn tx_hash(tx: Tx) -> felt252 {
    poseidon_hash_span(
        array!['invoke', tx.sender, tx.nonce.into(), tx.tip.into(), tx.call_hash].span(),
    )
}

#[inline(never)]
fn process(txs: Span<Tx>) -> (u64, u32, felt252) {
    let mut nonce: u64 = 0;
    let mut seen: Felt252Dict<bool> = Default::default();
    let mut rejected: u32 = 0;
    let mut chain = 0;
    for tx in txs {
        let h = tx_hash(*tx);
        if *tx.nonce != nonce || seen.get(h) {
            rejected += 1;
            continue;
        }
        seen.insert(h, true);
        nonce += 1;
        chain = poseidon_hash_span(array![chain, h].span());
    };
    (nonce, rejected, chain)
}

fn main() -> (u64, u32, felt252) {
    let a = 0xa11ce;
    let txs = array![
        Tx { sender: a, nonce: 0, tip: 0, call_hash: 0x10 },
        Tx { sender: a, nonce: 1, tip: 5, call_hash: 0x20 },
        Tx { sender: a, nonce: 1, tip: 5, call_hash: 0x20 },
        Tx { sender: a, nonce: 3, tip: 0, call_hash: 0x30 },
        Tx { sender: a, nonce: 2, tip: 1, call_hash: 0x40 },
    ];
    process(txs.span())
}
