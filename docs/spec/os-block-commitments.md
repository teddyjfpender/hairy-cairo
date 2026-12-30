# Reconstructing the December block commitments

The [block checker](../../tools/os_block_commitments.py) follows the last
[December Core update](os-binding.md) from block 20,216,428 through
20,217,928. It rehashes every new header and recomputes **all four commitments
in each of 1,500 blocks**. It uses the [RPC corpus](os-corpus.md), archived
state updates and twelve extra transaction records from the sequencer.

| Checked against a header commitment | Count |
| --- | ---: |
| Invoke V3 transactions | 4,058 |
| Deploy Account V3 transactions | 7 |
| Receipts | 4,065 |
| Successful transactions | 3,441 |
| Reverted transactions | 624 |
| Ordered events | 16,419 |
| Contract deployments | 133 |
| Nonce updates across block diffs | 3,954 |
| Storage updates across block diffs, including system contracts | 21,288 |

The checker requires the [same pinned inventory](os-class-identity.md)
as the [class and address check](os-class-state.md). The observations
are conditional on the pinned Core output and standard hash binding
assumptions. The checker does not verify signatures, a STARK proof, a
consensus history or the state transition itself.

## Transactions and proof facts

The [V3 payload calculation][tx] includes the version, account, resource limits,
tip, paymaster data, mainnet chain identifier, nonce, data availability modes
and transaction-specific fields. For account deployments the checker derives
the [new address][address] from the salt, class and constructor arguments.
The [transaction tree][transactions] includes the ordered signature words.
The [64-bit Patricia construction][tree] uses the transaction index as key.

**Twelve Invoke V3 hashes differed using only the primary RPC fields.**
Each response omitted `proof_facts`. For those transactions the public sequencer
returned nine words each. After checking the block hash, transaction identifier
and all common transaction fields, the checker included those words in the
payload hash. All 4,065 transaction identifiers then matched. The checker
refuses inconsistent records or absent supplemental data. It never substitutes
a value for an explicitly supplied field.

The 12 records contain `PROOF2`, `VIRTUAL_SNOS` and `VIRTUAL_SNOS0` with
one message hash each. The checker tests the [observed allowed program][constants],
the counted [output shape][virtual], a nonzero base block hash in the
rehash chain and the minimum [ten-block delay][constraints]. The observed
delays were 14–17 blocks. It also recomputes the [unencrypted configuration][config]
from `StarknetOsConfig4`, `SN_MAIN` and the fee token address, using the
Cairo Blake2s encoding. The result agrees with the eighth word of the
Core output and with the virtual configurations. The version, program
choice and message count checks are specific to this sample.

A virtual proof fact is part of the transaction input. It cannot substitute
for a trace of the mainnet OS or for verification of the referenced proof.
The virtual message hash has no accompanying message preimage here.

## Receipts, events and trace comparisons

The [receipt hash][receipts] covers the transaction identifier, fee amount,
empty L1 message list, revert reason and the L1 gas and data gas fields. The
protocol inserts zero for the L2 gas slot. A successful check gives no
independent assurance about the reported L2 gas value. Reverted receipts
hash the reason with Starknet Keccak. All 624 matching RPC execution records
supply only that reason. Their missing invocation subtrees remain unknown.

The [event tree][events] binds the emitting address, transaction identifier,
keys and data in receipt order. The checker gathers nested trace events by
their phase-local indices, rejects gaps and duplicates, and compares the result
with those receipts. For validation, successful execution, account deployment
and fee transfer it also compares the top-level selectors, caller, account and
calldata with the reconstructed transaction or fee event. This cross-check
cannot authenticate an arbitrary nested caller, its selected code, operands
or builtin activity.

## State diffs

The [state diff hash][diff] covers the sorted address and class updates,
declaration lists, storage changes and nonces. There were no Sierra or
deprecated declarations, class replacements or migrations reported in this
interval. Each constructor's reported address and class matched a deployment
record. The checker compares the sender nonce increment in each trace and the
last nonce per account against the block diff.

The checker compares the last reported write to every non-system storage
change. Four block diffs omitted a key written multiple times in their
traces. At blocks 20,217,120, 20,217,127, 20,217,830 and 20,217,844, the
[contract and storage paths](os-class-state.md#contract-addresses-and-legacy-classes)
showed the same value immediately before and after the block. That value
matched the last reported write. The checker requires both proofs for any
such extra key. The proofs leave intermediate writes unverified.

The OS [reserves addresses 1 and 2][constants]. The block-hash update at
address 1 matched the header ten heights back in every block. Nine extra
headers extend the history back from the pinned parent for this check.
Address 2 recorded 1,671 new [aliases][aliases] in 518 blocks. The checker
compares the changed keys with the set of modified contracts and storage keys,
checks contiguous new values, and follows the counter from the first recorded
increment. It does not reconstruct the initial alias mapping or prove its
complete evolution. The [state update check](os-state-updates.md) separately
reconstructs every new root from the initial paths and checks the precise
alias order, including lookups of existing aliases.

## Reproduction

Start with the [December corpus cache](os-corpus.md#reproduce-the-inventory)
and the Python environment pinned for [OS checks](os-assumptions.md).
The [offline fixture](../../conformance/starknet-host/os-block-commitments.json)
includes the final block transactions, receipts and state diff for the
[final header](../../conformance/starknet-host/os-class-proof.json), plus
account deployment and missing-facts examples. The two payload examples
omit signatures, which are used separately in the transaction tree.

```sh
"$os_python" -I tools/test_os_block_commitments.py
"$os_python" -I tools/os_block_commitments.py --cache "$cache" \
  --updates "$cache/updates" --starknet https://mainnet.nodes.starknet.org/rpc/v0_10 \
  --feeder https://feeder.alpha-mainnet.starknet.io
```

Both URLs are optional after caching. The feeder request uses
`get_state_update` with `includeBlock=true` for a height with an incomplete
Invoke payload. The cache retains the matching transaction and block hash.
The run checks the evidence again offline. Require a successful exit and
the final summary. The SHA-256 of the ordered per-block counts with heights and
hashes was `ddb2f7b34d84f5689bedabf084a04c4a8fb32ac334fe4d633b30919e005c299f`.

[tx]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_api/src/transaction_hash.rs
[address]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_api/src/core.rs
[transactions]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_api/src/block_hash/transaction_commitment.rs
[tree]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_api/src/crypto/patricia_hash.rs
[receipts]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_api/src/block_hash/receipt_commitment.rs
[events]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_api/src/block_hash/event_commitment.rs
[diff]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_api/src/block_hash/state_diff_hash.rs
[constants]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/constants.cairo
[constraints]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/execution_constraints.cairo
[virtual]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/virtual_os_output.cairo
[config]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/os_config/os_config.cairo
[aliases]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/state/aliases.cairo
