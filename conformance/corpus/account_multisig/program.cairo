// Storage-free account validation: an m-of-n multisig __validate__ that checks
// each signer is in the owner set, rejects duplicates, and counts the threshold
// over a Poseidon transaction hash.
use core::poseidon::poseidon_hash_span;

#[derive(Copy, Drop)]
struct Signature {
    signer: felt252,
    // Stand-in for an ECDSA check: the signer commits to the hash with its key.
    proof: felt252,
}

fn expected_proof(signer: felt252, tx_hash: felt252) -> felt252 {
    poseidon_hash_span(array![signer, tx_hash].span())
}

#[inline(never)]
fn validate(owners: Span<felt252>, threshold: u32, tx_hash: felt252, sigs: Span<Signature>) -> felt252 {
    let mut seen: Felt252Dict<bool> = Default::default();
    let mut valid: u32 = 0;
    for sig in sigs {
        let mut is_owner = false;
        for owner in owners {
            if *owner == *sig.signer {
                is_owner = true;
                break;
            }
        };
        if !is_owner || seen.get(*sig.signer) {
            continue;
        }
        if *sig.proof == expected_proof(*sig.signer, tx_hash) {
            seen.insert(*sig.signer, true);
            valid += 1;
        }
    };
    if valid >= threshold { 'VALID' } else { 0 }
}

fn main() -> (felt252, felt252) {
    let owners = array![0x111, 0x222, 0x333];
    let tx_hash = poseidon_hash_span(array!['transfer', 0x999, 42].span());
    let good = array![
        Signature { signer: 0x111, proof: expected_proof(0x111, tx_hash) },
        Signature { signer: 0x111, proof: expected_proof(0x111, tx_hash) },
        Signature { signer: 0x444, proof: expected_proof(0x444, tx_hash) },
        Signature { signer: 0x333, proof: expected_proof(0x333, tx_hash) },
    ];
    let bad = array![
        Signature { signer: 0x222, proof: expected_proof(0x222, tx_hash) },
        Signature { signer: 0x333, proof: 7 },
    ];
    (validate(owners.span(), 2, tx_hash, good.span()), validate(owners.span(), 2, tx_hash, bad.span()))
}
