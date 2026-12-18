// Airdrop claim: verify a Merkle proof (Pedersen, sorted pairs, as in
// OpenZeppelin's Cairo merkle_proof) for (account, amount) leaves.
use core::pedersen::pedersen;

fn hash_pair(a: felt252, b: felt252) -> felt252 {
    let a_u: u256 = a.into();
    let b_u: u256 = b.into();
    if a_u < b_u { pedersen(a, b) } else { pedersen(b, a) }
}

fn leaf(account: felt252, amount: u128) -> felt252 {
    pedersen(pedersen(0, account), amount.into())
}

#[inline(never)]
fn verify(root: felt252, mut node: felt252, proof: Span<felt252>) -> bool {
    for sibling in proof {
        node = hash_pair(node, *sibling);
    };
    node == root
}

fn main() -> (bool, bool, felt252) {
    let l0 = leaf(0xa, 100);
    let l1 = leaf(0xb, 250);
    let l2 = leaf(0xc, 75);
    let l3 = leaf(0xd, 5000);
    let n01 = hash_pair(l0, l1);
    let n23 = hash_pair(l2, l3);
    let root = hash_pair(n01, n23);
    let ok = verify(root, l2, array![l3, n01].span());
    let forged = verify(root, leaf(0xc, 7500), array![l3, n01].span());
    (ok, forged, root)
}
