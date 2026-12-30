# December mainnet inputs for the OS replay

We checked the **1,500 Starknet blocks** between the old and new heights in the
[December 28 Core state update](os-binding.md). All had version 0.14.4. We matched both
boundary hashes and state roots, checked the intervening parent links, paired receipts with
transaction traces by ordered hash and looked up each reported entry in its class.
The [saved inventory](../../conformance/starknet-host/os-corpus.json) records the results.

**These are RPC observations.** They locate examples for the [PIE replay](os-replay.md).
The Core output identifies an OS hash, but it does not expose the instruction trace or the
memory of its inner runs. The [separate VM regression](os-replay.md#december-replay) includes
eight matching December blocks with 146 calls. This leaves at least **92 more
distinct blocks and 9,854 more calls** for the 100-block and 10,000-call
target. Only fresh VM observations count. The RPC counts below remain separate.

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

For deploy-account transactions the [pinned OS](https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/transaction_impls.cairo#L639-L697)
calls the constructor, handles the nonce and calls `__validate_deploy__` before
fee transfer. Both inventory digests use this order and preserve the nested calls
of each phase. Seven deploy-account transactions across six blocks (20,216,482,
20,216,497, 20,216,688, 20,217,345, 20,217,842 and 20,217,849) changed order
compared with a validation-first traversal. The call contents and counts are
unchanged. This ordering follows the source and still needs the execution check
on each PIE.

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

The [dispatch inventory](../../conformance/starknet-host/os-dispatch.json)
also commits to the ordered transaction hash, caller, contract address, calldata
and return data per invocation. The 34,982 nodes contain 272,824 input words and
55,908 result words. The [comparison](../../tools/os_dispatch.py) records each
array's length and SHA-256 over its canonical 32-byte big-endian felts. The
outer digest includes every height, even those with no calls. Reverted execution
subtrees without a frame are still missing.

For each distinct class we used `starknet_getCompiledCasm`, or `starknet_getClass` at
the final height for a legacy class. The second digest covers the class key, format,
SHA-256 of all 32-byte big-endian bytecode words, body length, segment boundaries and
original first words, plus the sorted mapping from entry type and selector to offset
and ordered builtins. It excludes compiler metadata. These are
reproducibility digests. We trust the endpoint for the response to each key, including
class identity, state and the contents of the receipts. The [Sierra identity check](os-class-identity.md) independently recomputes the
154 Sierra identifiers and compares the selector sets. The [state proof check](os-class-state.md) independently
recomputes the parent chain and matches the committed class representation at
every boundary and recomputes the 11 legacy class hashes. The
[block commitment check](os-block-commitments.md) independently recomputes the
transaction, receipt, event and state diff commitments for every block. It includes
12 Invoke payloads whose complete proof facts required a second source. None of
these hashes alone establishes the order of calls inside a transaction.

To check the public data together against a single cache, use the
[qualification command](os-qualify.md). Its checkpoint mode measures the public
evidence alone. Its execution mode also requires fresh verification of each PIE.

## Generate and check execution artifacts

The default [generation plan](os-generate.md#select-inputs) selects the 100 blocks with the most reported invocation nodes, breaking
ties by lower height. These blocks contain 13,046 reported nodes. The plan gives the required
OS hash and both state roots for each singleton run. Add the targeted cases above separately
where absent. Generate full PIEs with a compatible SNOS, the archived execution inputs and
the matching program. An output-only archive cannot supply memory, register steps or builtin
metadata. Do not substitute a PIE from another OS revision.

One public producer to try is
[SNOS v0.14.4-alpha.0](https://github.com/keep-starknet-strange/snos/tree/2bcebf8e7c04ba609ac70df1f42910673117b6dc).
Its [dependencies](https://github.com/keep-starknet-strange/snos/blob/2bcebf8e7c04ba609ac70df1f42910673117b6dc/Cargo.toml)
pin Apollo 0.14.4 RC.7. Its
[reported OS hash](https://github.com/starkware-libs/sequencer/blob/APOLLO-0.14.4-RC.7/crates/apollo_starknet_os_program/src/program_hash.json)
equals the December hash. This does not identify the host generator used by the sequencer.
Use a separate build directory, Rust 1.95 or later, the native Cairo dependencies and
an archive RPC supporting state proofs at both heights of each run. The
[generator package](https://github.com/keep-starknet-strange/snos/blob/2bcebf8e7c04ba609ac70df1f42910673117b6dc/crates/core/generate-pie/Cargo.toml)
enables the RPC client's `cairo_native` feature. Check for LLVM 19 and MLIR
before building against the [pinned lockfile](https://github.com/keep-starknet-strange/snos/blob/2bcebf8e7c04ba609ac70df1f42910673117b6dc/Cargo.lock).
The [generator](https://github.com/keep-starknet-strange/snos/blob/2bcebf8e7c04ba609ac70df1f42910673117b6dc/crates/core/generate-pie/src/main.rs)
logs its RPC URL. Keep credentials out of URLs and shared logs.

The commands below use the upstream native feature. For the isolated
[VM build](os-generate.md#build-with-cairo-vm-execution) use the same archive checks. A single storage-proof request
for address 1 at 20,216,429 succeeded on the endpoint above. Availability for every
state read, class and proof is unverified. The upstream native profile remains untested. After building SNOS, use the
[generation driver](os-generate.md) to verify individual blocks from the plan and save
the evidence alongside each archive. The final two commands below show how to run a
single input manually.

```sh
git clone --depth 1 --branch v0.14.4-alpha.0 https://github.com/keep-starknet-strange/snos.git "$work/snos"
(
  set -eu
  cd "$work/snos"
  test "$(git rev-parse HEAD)" = 2bcebf8e7c04ba609ac70df1f42910673117b6dc
  cargo build --release --locked -p generate-pie
)
mkdir -p "$work/candidate"
block=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["inputs"][0]["block"])' "$cache/inputs.json")
SNOS_RPC_URL="$url" "$work/snos/target/release/generate-pie" --chain mainnet \
  --blocks "$block" --layout all_cairo --output "$work/candidate/$block.zip"
```

Use the runner and Cairo environment in the [replay instructions](os-replay.md#reproduction).
The following command expects a directory of trusted, disjoint candidate PIEs. Omit
`--require-volume` when testing only one block. Verify every generated program against the
snapshot even when the source tag reports the expected hash.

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
difference instead of inferring agreement from missing data. For both generation and replay, the checker reads the transaction hash from
the execution context, checks the caller and contract, and requires the entry arguments
to agree with the context. It compares every argument and return span with the RPC
inventory using the digest above. This covers pointer pairs for Cairo 1 and size and
pointer pairs for legacy calls. It rejects spans crossing segments. Repeated identical
calls within a transaction can still be indistinguishable. This comparison alone
does not establish the call tree, per-block partition within a PIE, or typed ABI.

Only actual VM calls and disjoint heights count for `--require-volume` (10,000 calls
and 100 blocks). Volume does not imply branch coverage. A passing sample would still
require independent class and proof binding and a proof for all applicable executions.

## Segmented bytecode and a September regression

The OS can skip unneeded CASM segments when computing the
[Blake](https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/contract_class/blake_compiled_class_hash.cairo)
or [Poseidon](https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/contract_class/poseidon_compiled_class_hash.cairo)
class hash. The first word of a skipped segment is forced to −1 in the field. The
remaining words of that segment are unconstrained by this rule. The
[host hint](https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_os/src/hints/hint_implementation/compiled_class/implementation.rs)
also rejects access to the skipped segment. During contract execution we check the PC and
the standard operand addresses of each instruction against the skipped regions. This leaves
OS accesses outside the calls, hints, extra memory accesses of instruction extensions and
the validation of the guessed hash outside this check.

For every invocation the checker reads all contract PCs from the secure replay. They must
stay in the selected code interval, with one exception for the
[OS-appended return instruction](https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/contract_class/compiled_class.cairo#L120).
At that location we require the prescribed opcode and a following pointer, without
certifying the cost table. The checker restores an RPC head word for digest comparison
only at an RPC-declared segment start containing −1 when **no PC or standard operand in
any call** visited the segment. In the unrelocated trace, dst and op0 are stack cells and
we require code to be in a separate segment. For op1, the checker decodes the signed
offset and source from the instruction at the actual PC. It follows a pointer in op0 for
indirect addressing and includes the next word for immediates. It collects accesses from
all calls before checking any skipped region, including reads by later invocations of a
different class. Every other word, including the rest of a skipped segment, must
match the original body. This stricter check may reject valid sparse representations.
Flat positive lengths must sum to the body length. Missing lengths, `[0]` and legacy
classes require the whole body verbatim. Nested vectors are unsupported and rejected.

The [historical regression](../../conformance/starknet-host/os-corpus-history.json)
passed for the September 29 PIE covering 15,627,902–15,627,904. All 16 calls matched
the seven class regions across 26,912 contract steps. We counted 13,105 op1 addresses
in segments containing executed code, counting repeated accesses, and 894 skipped segment
heads. All 16 dispatches agreed on transaction, caller, contract, 359 calldata
words and 12 return words. This check uses the historical program and a separate class inventory. It never
contributes to the December totals.

```sh
"$work/env/bin/python" -I tools/os_corpus.py --cache "$cache/historical" \
  --starknet "$url" --runner "$runner" --historical-classes "$work/15627902-15627904.zip"
```

## Require observed branches separately from volume

For the pinned version, the combined command is

```sh
"$work/env/bin/python" -I tools/os_corpus.py --cache "$cache" --starknet "$url" \
  --runner "$runner" --eth https://eth.drpc.org --finalized --verify \
  --require-volume --require-branches --pie "$work"/candidate/*.zip
```

With `--verify`, the invocation and class comparisons consume the same secure
replay as [the integrated checker](os-replay.md#one-json-report-from-hc). The
branch check demands a Cairo 1 success and failure, legacy entry, empty slot
list, contract and library syscall dispatches, deployment and replacement.
These counts describe events at the named sites. They cannot distinguish all
causes of failure, price exhaustion or every path through dispatch. A missing
case fails independently of the volume threshold. The pinned RPC inventory
does not exhibit all of those branches. Keep such a result open and expand
the evidence in a separately pinned window. The checker will refuse a PIE
outside the current bounds.
