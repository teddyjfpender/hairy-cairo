# December mainnet inputs for the OS replay

We checked the **1,500 Starknet blocks** between the old and new heights in the
[December 28 Core state update](os-binding.md). All had version 0.14.4. We matched both
boundary hashes and state roots, checked the intervening parent links, paired receipts with
transaction traces by ordered hash and looked up each reported entry in its class.
The [saved inventory](../../conformance/starknet-host/os-corpus.json) records the results.

**These are RPC observations.** They locate examples for the [PIE replay](os-replay.md).
The Core output identifies an OS hash, but it does not expose the instruction trace or the
memory of its inner runs. No exact-program PIE was available for this interval. None of the
numbers in this table count towards the VM replay target.

| RPC observation | December 28 update |
| --- | ---: |
| Block numbers, inclusive | 20,216,429–20,217,928 |
| Transactions | 4,065 |
| Successful / reverted | 3,441 / 624 |
| Reported invocation nodes, including validation and fees | 34,982 |
| Nested nodes | 23,411 |
| Delegate calls / constructors | 205 / 133 |
| CASM classes / nodes matched to entries | 154 / 34,788 |
| Cairo 0 classes / nodes matched to entries | 11 / 194 |

At block 20,216,448 there are examples of a revert, delegate invocation and legacy class.
The first constructor is in 20,216,473. The first deploy-account transaction is in
20,216,482. These observations do not establish low-level branching. In particular, all
624 reverted transactions have a reason in place of their execution subtree. We count
validation and fee calls that are present. We cannot infer which contract bodies were
entered, returned a failure or were skipped from a reason alone.

Every reported entry declared range check. There were no entries with zero builtins, L1
handlers or reported class replacements. Expand the corpus beyond this update for these cases
with a separate pin. Twenty-three nodes each declared AddMod and MulMod. Declared slots give
no instance counts or batch guarantees. Both builtins remain excluded.

## Reproduce the inventory

Use Python 3.12 and an archive endpoint serving Starknet RPC 0.10. The observation used
`https://mainnet.nodes.starknet.org/rpc/v0_10`. The first run makes batched requests for the
blocks and traces plus class requests. The cache holds transaction and contract data. Keep
it outside the checkout. A second run without the endpoint checks the cache offline.
To refresh everything, choose a new directory.

```sh
cache=$(mktemp -d)
url=https://mainnet.nodes.starknet.org/rpc/v0_10
python3 -I tools/os_corpus.py --cache "$cache" --starknet "$url" --plan "$cache/inputs.json"
python3 -I tools/os_corpus.py --cache "$cache"
python3 -I tools/test_os_corpus.py
```

The [checker](../../tools/os_corpus.py) uses `starknet_getBlockWithReceipts` and
`starknet_traceBlockTransactions`. It checks the finality labels are accepted, allowing a
change from L2 to L1. The digest covers normalized block numbers, hashes, roots and each
ordered transaction hash, type, status and invocation list. Each node includes the class,
entry type, selector, phase, call type, depth, revert flag and contract address. Phase order
is the fixed order in `PHASES`. It is a serialization convention, not a proof of execution order.
Nothing depends on the prose in a revert reason.

For each distinct class we used `starknet_getCompiledCasm`, or `starknet_getClass` at
the final height for a legacy class. The second digest covers the class key, format,
SHA-256 of all 32-byte big-endian bytecode words and the sorted mapping from entry type
and selector to offset and ordered builtins. It excludes compiler metadata. These are
reproducibility digests. We trust the endpoint for the response to each key, including
class identity, state and the contents of the receipts. There is no independent class
certificate, receipt-commitment proof or proof of the parent chain here.

## Generate and check execution artifacts

The optional plan selects the 100 blocks with the most reported invocation nodes, breaking
ties by lower height. These blocks contain 13,046 reported nodes. The plan gives the required
OS hash and both state roots for each singleton run. Add the targeted cases above separately
where absent. Generate full PIEs with a compatible SNOS, the archived execution inputs and
the matching program. An output-only archive cannot supply memory, register steps or builtin
metadata. Do not substitute a PIE from another OS revision.

Use the runner and Cairo environment in the [replay instructions](os-replay.md#reproduction).
The following command expects a directory of trusted, disjoint candidate PIEs.

```sh
"$work/env/bin/python" -I tools/os_corpus.py --cache "$cache" --starknet "$url" \
  --runner "$runner" --eth https://eth.drpc.org --require-volume --pie "$work"/candidate/*.zip
```

The optional mode rechecks the Core getter and uses the secure replay with historical mode
disabled. It rejects mismatched program identity, overlapping ranges, different boundary
roots, changed entry offsets, builtin order or class code. It compares each distinct loaded
code region to the word digest from RPC. Incomplete bytecode memory fails the comparison.
It also compares the sequence of class hashes, entry types and selectors. Differences in
phase order or unavailable RPC subtrees can reject a legitimate PIE. Investigate any
difference instead of inferring agreement from missing data. A matching sequence cannot
distinguish repeated identical calls or bind them to a particular transaction on its own.

Only actual VM calls and disjoint heights count for `--require-volume` (10,000 calls
and 100 blocks). Volume does not imply branch coverage. A passing sample would still
require independent class and proof binding and a proof for all applicable executions.
