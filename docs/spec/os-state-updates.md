# Reconstructing state from the December diffs

The [state update checker](../../tools/os_state_updates.py) takes the
authenticated state immediately before the [December interval](os-binding.md)
and applies each [committed state diff](os-block-commitments.md#state-diffs)
in height order. It requires the resulting contract root and the global
state root to match the header after **every** block. The last comparison
uses the pinned Core output.

This is a check of how the diffs change state. It does not derive any
write, deployment or nonce increment by executing a transaction. It
cannot establish that a caller was authorized, authenticate intermediate
storage reads or writes within a block, or verify a proof.

## Measured transitions

All 1,500 contract roots matched. The 21,288 storage writes below count a
key each time it changes across a block boundary. They span 8,102 distinct
contract and key pairs. The computation used the pinned native library
described below. Reproducing the full check takes 372 initial multiproofs,
including 104 for additional alias lookups, and 111 sibling paths for
deletions. All 483 requests refer to the same initial height.

| Checked item | Count |
| --- | ---: |
| Contract addresses | 770 |
| Storage trees | 437 |
| Insertions into empty slots | 5,987 |
| Changes between nonzero values | 14,834 |
| Slots cleared | 467 |
| Nonce updates | 3,954 |
| Deployments into previously empty leaves | 133 |

The SHA-256 of the ordered contracts roots was
`8a457d535784fcdb9b29375db645814600efaabc4b8d51e2a4945a8d09636249`.
Each record is a canonical JSON pair of the height and hexadecimal root,
followed by one newline.

## Initial paths and updates

1. Start with the [rehashed header chain and subtree roots](os-class-state.md#evidence-from-the-core-output).
   Require an unchanged class root and reject declarations, migrations
   and class replacements in this profile. Bind each state diff to the
   height, previous state root, new root, block hash, state diff length
   and state diff commitment.
2. At height 20,216,428, request compressed Patricia paths for all touched
   addresses, all touched storage keys of pre-existing contracts and the
   alias lookups below. Check each [contract leaf][contract] against its
   class, storage root, nonce and version zero. Addresses 1 and 2 are
   the system contracts with a zero class and nonce. A new deployment
   requires an absent leaf, an empty initial storage tree and a nonzero
   class hash.
3. Check each multiproof, rehashing binary nodes and edges and consuming
   all requested paths. Keep untouched sibling hashes. An insertion can
   split a shared edge. A deletion can remove the last leaf in a branch,
   in which case the surviving side may start with another compressed
   edge. If its shape is unknown, fetch and authenticate a path into
   that sibling at the **initial** height. Merge the two edges before
   rehashing. A missing sibling witness stops the check.
4. Apply the storage changes of each contract in order. Record the
   storage root after each block that changes it. Reject unchanged
   storage writes in these squashed diffs. Update the contracts tree
   with those roots, the strictly increasing account nonces and the
   deployed classes. Require the new contracts root and the common
   classes root to produce the global commitment at each boundary.

No final contract or storage path is needed to compute a new state.
The [address proofs](os-class-state.md#contract-addresses-and-legacy-classes)
make a separate comparison with direct-call identities.

## Alias allocation

[The OS][aliases] visits modified contracts in increasing address order.
For each address above 15 it visits modified storage keys in increasing
order and then the address. Only values of at least 128 require an alias.
The checker reads the previous counter and all eligible keys under the
initial storage root of address 2. It checks distinct existing aliases,
reuses them, allocates successive numbers for previously unassigned keys,
and compares the exact changed mapping and counter with the reported diff.
A block with no new allocations must have no alias changes. This check
covers the eligible keys in the interval. It leaves earlier allocation
history and unrelated entries in the initial tree outside its scope.

The interval touched 4,976 eligible keys. The initial proofs showed that
3,305 already had aliases. The checker reproduced the exact allocation of
the remaining 1,671 aliases over 518 blocks, advancing the counter from
320,928,506 to 320,930,177. It found no new allocation in the other 982
blocks.

## Reproduction

Start with the [class root cache](os-class-state.md#reproduction),
[block and update caches](os-block-commitments.md#reproduction) and
the same pinned OS Python environment. Use a separate directory for
the initial paths.

```sh
"$os_python" -I tools/test_os_state_updates.py
"$os_python" -I tools/os_state_updates.py --cache "$cache" \
  --updates "$cache/updates" --proofs "$cache/proofs" --trie "$cache/trie" \
  --starknet https://mainnet.nodes.starknet.org/rpc/v0_10
```

The checker caches `starknet_getStorageProof` responses by SHA-256 of the
canonical request parameters. Omit `--starknet` to rerun offline. The
[combined command](os-qualify.md) supplies the verified diffs directly
to the same update checker.

The [offline fixture](../../conformance/starknet-host/os-state-update.json)
contains the previous header, its subtree roots, three multiproofs and one
sibling proof for the last block. Together with the
[final diff](../../conformance/starknet-host/os-block-commitments.json)
and [final header](../../conformance/starknet-host/os-class-proof.json),
the test reconstructs the Core root after one insertion, five value changes,
one deletion and two nonce updates. Ten existing aliases were reused. The
test also changes a storage value and requires rejection.

## Optional native hash

The default Pedersen hash comes from the pinned Cairo Python environment.
For a faster run on Linux x86-64, both commands can take
`--pedersen-library "$library"`. Supply a reviewed regular file
`libcrypto_c_exports.so` from the [crypto-cpp-py 2.0.0 distribution][wheel].
The checker uses only the exported `Hash` operation. It checks the library
digest before loading and compares three outputs with Cairo. All trie and
root comparisons remain enabled. No download or installation occurs.

| Input | SHA-256 |
| --- | --- |
| `crypto_cpp_py-2.0.0-cp312-cp312-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl` | `447f2ea1a21f69d4096c4eea2804288ed86c74c36a75b11c9c84d37ba0961e19` |
| `libcrypto_c_exports.so` | `5d99ad814f6728ebc316974fb88a321414d4d9b8908ee906e1b75c075785750f` |

[contract]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/state/commitment.cairo
[aliases]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/state/aliases.cairo
[wheel]: https://pypi.org/project/crypto-cpp-py/2.0.0/#files
