# Check the public inputs and measure a December VM sample

[The qualification command](../../tools/os_qualify.py) runs the public
checks on one cache. Its live mode also requires fresh secure replays of
the supplied PIEs. A report is an observation. It cannot approve a
release, certify a deployment or discharge any of O1–O6.

## Prepare the inputs

Use the pinned [OS Python environment](os-replay.md#reproduction) and a
trusted `hc-oracle` from the checkout. Keep the following caches outside
the checkout. The individual checks can populate them from the archive
RPC and sequencer. The qualification command itself requires every public
input locally, even in live mode.

| Input | Default | Preparation |
| --- | --- | --- |
| Blocks, transactions, traces and compiled classes | `--cache` | [December corpus](os-corpus.md#reproduce-the-inventory) |
| Sierra, including the exact ABI string | `CACHE/sierra` | [Class identity](os-class-identity.md#reproduction) |
| Global roots and class multiproofs | `CACHE/proofs` | [Class state](os-class-state.md#reproduction) |
| Contract multiproofs | `CACHE/address-proofs` | [Class state with addresses](os-class-state.md#contract-addresses-and-legacy-classes) |
| State diffs, older headers, extra proof facts and unchanged slots | `CACHE/updates` | [Block commitments](os-block-commitments.md#reproduction) |
| Initial contract and storage paths | `CACHE/trie` | [State updates](os-state-updates.md#reproduction) |
| Archived executables | `--archived-compilers` | [Compiler releases 2.6.0 and 2.7.0](os-class-state.md#rebuilding-with-the-two-historical-compiler-releases) |

Override the five subdirectories with `--sierra`, `--proofs`, `--addresses`,
`--updates` and `--trie`. The optional [native Pedersen library](os-state-updates.md#optional-native-hash)
can be selected with `--pedersen-library` for state and address proofs. Use separate, stable directories and regular input files.
A previous identity report, a saved PIE report or a checkpoint cannot
substitute for any stage.

## Offline checkpoint

```sh
python3 -I tools/test_os_qualify.py
"$os_python" -I tools/os_qualify.py --checkpoint --cache "$cache" \
  --oracle "$oracle" --archived-compilers "$directory" \
  --report "$work/public-checkpoint.json"
```

The checker validates the [inventory](os-corpus.md) once. It passes those
same class tables and ordered calls to the subsequent checks. It rehashes
the [dispatch contexts](../../tools/os_dispatch.py), all four header
commitments and the header chain. It applies the checked state diffs to
the initial contract and storage paths and compares every new state root.
It checks the Sierra identifiers and both compiled hash candidates on
the same in-memory inputs used for recompilation. The run requires all
154 current rebuilds, the ten applicable archived rebuilds, a unique
state-selected representation for every Sierra class, the eleven legacy
identifiers and the full direct-call address checks. The committed class
root remains constant throughout the observed interval.

The command fingerprints the five checked-in pins, public cache inputs,
compilers, oracle, runner and candidate archives under logical names.
It checks file membership and metadata across stages and rehashes the files
before success. A changed input invalidates the run. This guards against
mixing results from different cache revisions. Use trusted binaries, an
unchanged checkout and a private working directory. The checks cannot
attest the toolchain or isolate hostile concurrent writers.

## Live measurement

Supply disjoint trusted archives produced for the pinned OS. Build the
runner and Lean modules described in [the replay instructions](os-replay.md#reproduction).
Use credential-free archive providers. Repeat `--eth` for additional providers.
The command rechecks the public gates before the first replay.

```sh
"$os_python" -I tools/os_qualify.py --cache "$cache" \
  --oracle "$oracle" --archived-compilers "$directory" \
  --runner "$runner" --eth "$eth" --starknet "$url" \
  --report "$work/live-sample.json" --pie "$work"/verified/*/pie.zip
```

Each PIE goes through [the integrated verifier](os-replay.md#one-json-report-from-hc)
with live Starknet boundaries, archived and finalized Ethereum getters,
the finalized verifier route, secure replay, Lean checks, reference
builtin records and modular batches. Add `--require-complete` to reject
any missing builtin outputs. Otherwise the per-PIE evidence identifies
the proposed completions and their scope. Modular contract coverage remains
excluded in both modes.

For larger samples, add `--bracket-route` to the live command. In this
mode all providers must pass the archived getters, finalized getters
and common route checks both immediately before the first replay and
after the last replay. A provider whose finalized height regresses, or
which no longer sees its original finalized block or the opening common
head at the same canonical height, fails the run. Both sets of results
appear in `route.before` and `route.after` in the enclosing report.
Individual rows have empty `core_checks`. Keep the enclosing report with
the rows. This option does not sample the route between observations.
It still checks live Starknet boundaries, the full program, every CPU
transition and all the other replay checks for each PIE. Without this
option each PIE gets a separate Ethereum observation as before.

The observer reads the [ten output words][header] from that same replay.
It checks both roots, heights and block hashes against the rehashed chain.
The [direct OS marker][direct] must be zero and the configuration hash must
match the one reconstructed from the pinned Core output. Both serialization
flags must be bits. The observed Core call used an aggregator. Those flags
need not equal its flags and its nonzero OS marker does not belong in a
direct PIE. This comparison does not identify any PIE as an inner task
of that aggregator.

The class observer uses the committed segmentation. In particular the four
positive RPC singletons matched unsegmented leaves. Those bodies must be
present verbatim and cannot use a skip marker. The observer checks code
regions, executed PCs, offsets and builtin order, then compares invocation
identities and transaction, caller, contract, calldata and return spans.
The [limits of the corpus comparison](os-corpus.md#generate-and-check-execution-artifacts)
still apply, including missing reverted subtrees. A discrepancy aborts the
measurement. A plan, a trace count and a historical archive contribute no
verified calls.

For a completed measurement, read `vm.remaining.blocks` and
`vm.remaining.calls` for the minimum shortfall against 100 distinct
blocks and 10,000 calls. Both counts stop at zero. The independent
`vm.remaining.cases` list names every missing branch. A larger sample
can still miss a required branch. If a stage aborts before measurement,
no estimate from a partial replay can establish either gate. The standalone
`os_corpus.py` replay prints the same three fields under `remaining`.

## Transaction information in each live replay

Live mode carries the 4,065 checked V3 transactions forward from the
[block commitments](os-block-commitments.md). The map uses each recomputed
transaction hash exactly once and retains the account address and completed
payload. This includes the twelve Invoke transactions with proof facts
recovered from the sequencer record. The transaction commitment covers
the signatures. The map reaches the observer only after the whole chain
matches the pinned Core output.

For each actual dispatch, the observer uses the ordered RPC invocation
to select the transaction and expected selector. It follows the execution
context in VM memory, checks that selector and compares all 19 cells of
[TxInfo][txinfo]. The scalar checks cover version, account, zero legacy
maximum fee, transaction hash, chain identifier, nonce, tip and both data
availability modes. The five start/end pairs must encode valid spans.
The observer checks lengths and every ordered word of the signature,
resource bounds in OS order, paymaster data, account deployment data and
proof facts. For the seven Deploy Account transactions, the account is
the address computed from the class, salt and constructor calldata. Their
account deployment span must be empty. Constructor calldata is checked
in the constructor invocation before validation.

A missing, extra or mismatched frame fails the replay. The per-PIE and
aggregate `tx_info_frames` counts must equal the corresponding `calls`
counts. The checkpoint mode checks commitments without making VM claims.

## Transaction information in the included PIEs

The [offline check](../../tools/test_os_tx_info.py) exercises the observer
on all 242 dispatches in ten [included executions](os-replay.md#december-replay).

| Block and public inputs | Transactions | Frames | Sender proof observations |
| --- | --- | ---: | --- |
| [20,216,429](../../conformance/starknet-host/os-tx-info-20216429.json) | Invoke | 4 | The sender class matches both calls to the account. The nonce increased once. |
| [20,216,482](../../conformance/starknet-host/os-tx-info-20216482.json) | Invoke and Deploy Account | 7 | The deployment address was absent before execution. The new account has the constructor class and nonce one. |
| [20,216,537](../../conformance/starknet-host/os-tx-info-20216537.json) | Two Invokes | 88 | Both sender classes and both nonce changes match the initial and final state. |
| [20,216,624](../../conformance/starknet-host/os-tx-info-20216624.json) | Reverted Invoke | 2 | The nonce increased once. Validation and fee transfer both returned. The receipt supplies no failed VM frame. |
| [20,216,734](../../conformance/starknet-host/os-tx-info-20216734.json) | Two Invokes | 9 | Both senders have the expected nonce change. One frame uses Cairo 0. |
| [20,216,797](../../conformance/starknet-host/os-tx-info-20216797.json) | Two Invokes | 9 | Both sender classes and both nonce changes match. |
| [20,216,963](../../conformance/starknet-host/os-tx-info-20216963.json) | Two Invokes | 8 | Both sender classes and both nonce changes match the initial and final state. |
| [20,217,010](../../conformance/starknet-host/os-tx-info-20217010.json) | Two Invokes | 49 | Both sender classes and both nonce changes match. This includes the transaction with circuit evaluation. |
| [20,217,068](../../conformance/starknet-host/os-tx-info.json) | Two Invokes | 8 | Both account classes match validation and execution, and both nonces increased once. |
| [20,217,359](../../conformance/starknet-host/os-tx-info-20217359.json) | Five Invokes | 58 | The five sender proofs match on each side. Two frames use Cairo 0. |

Each fixture contains the block with receipts, its traces, state update
and the ten preceding headers needed for the block-hash contract. Contract
multiproofs authenticate account classes and nonces in transaction order
at both boundaries. The test checks the block hashes, all four commitments,
the direct output header and the sender nonce before and after each block.
The seven new fixtures retain only the paths for transaction senders
from the corpus address multiproofs. The test recomputes all retained nodes
and rejects unused nodes. It requires the three Cairo 0 entries at their
exact positions in dispatch order, checks deployment routes and counts
returned Cairo 1 frames separately.
Synthetic memory controls exercise nonempty proof facts and corrupt spans.

```sh
"$os_python" -I tools/test_os_tx_info.py --runner "$runner"
```

Omitting `--runner` skips the VM comparison. The offline test ties the
headers to the pinned archives. The combined public checks above independently
link those headers to Core. Comparing signature words does not verify a
signature. This test contributes no additional replay volume.

The test without the OS environment compares all ten sets of dispatch
digests and checks for duplicate transaction identifiers. With the pinned
environment and VM runner, the check reconstructs the 21 signed transaction
inputs and compares the V3 transaction context in all 242 frames. This
includes 239 returned Cairo 1 frames and three Cairo 0 frames. It does
not establish a class certificate or run the Lean and live checks. Only
a fresh integrated run can measure the VM gates.

## Eight-block live measurement

**Qualification failed on volume and branches.** The [full JSON report](../../conformance/starknet-host/os-qualify-c9ecc13.json)
records `failed` and `vm_qualified=false`. The command exited with code 1.
We ran [this qualification code](https://github.com/teddyjfpender/hairy-cairo/tree/c9ecc1341bd5410df04af72c25a5b56554bf673a)
against the [eight locally generated archives](os-replay.md#december-replay)
in increasing block order. We used dRPC for Ethereum and
`mainnet.nodes.starknet.org` for Starknet. The provider names in the
embedded December snapshot describe the original snapshot.

The nine other gates passed, including the final rehash of 8,462 inputs.
The public stages checked 1,500 headers and state transitions, 4,065
transactions, 154 Sierra rebuilds, ten archived compiler comparisons,
eleven legacy classes and 18,915 address keys. The raw RPC representation
still differed at four classes. The live comparisons used the representation
selected by the class tree.

Each replay repeated the archive check at Ethereum block 26,730,172.
The finalized Ethereum head changed twice during verification.

| Starknet block numbers | Finalized Ethereum block | Calls |
| --- | ---: | ---: |
| 20,216,429 · 20,216,482 · 20,216,624 | 26,739,801 | 13 |
| 20,216,734 · 20,216,797 · 20,217,010 | 26,739,832 | 67 |
| 20,217,068 · 20,217,359 | 26,739,864 | 66 |

All 146 VM frames matched the transaction context for their call. The checked VM
and Lean steps totalled 7,102,335, with 1,460 validator rows, 91 contract
syscall entries, two library syscall entries and four deployment calls.
The 143 returned and three legacy frames leave failed returns, empty
builtin lists and replacements unobserved. Volume still needs at least
92 further distinct heights and 9,854 calls.

The run used proposed values at 6,754 missing ordinary builtin outputs.
The [separate completion test](os-records.md#does-the-upstream-vm-accept-the-same-execution-after-filling-the-outputs)
checked the effect on the VM trace. No saved report can satisfy a gate
in a later run. Do not infer owner approval or deployed execution from
the observations.

To repeat the measurement, prepare the cache above, unpack the one gzip
wrapper as described in the [offline check](os-replay.md#offline-check)
and substitute this list for the live command's `--pie` argument.

```sh
data=conformance/starknet-host
set -- "$data/os-20216429.zip" "$data/os-20216482.zip" "$data/os-20216624.zip" \
       "$data/os-20216734.zip" "$data/os-20216797.zip" "$data/os-20217010.zip" \
       "$data/os-20217068.zip" "$work/os-20217359.zip"
"$os_python" -I tools/os_qualify.py --cache "$cache" \
  --oracle "$oracle" --archived-compilers "$directory" --runner "$runner" \
  --eth "$eth" --starknet "$url" --report "$work/live-eight.json" --pie "$@"
```

## Earlier live measurement at 2a2f652

The [saved JSON](../../conformance/starknet-host/os-qualify-2a2f652.json)
records one run of [the earlier checker](https://github.com/teddyjfpender/hairy-cairo/tree/2a2f652b95fa33dcdb61c9d9794aa6b3738628b3)
on the single archive for 20,217,068. The 8,455 inputs retained the same
fingerprint. All public gates passed, including 1,500 header and state
transitions, 4,065 transactions, 154 Sierra rebuilds, ten archived compiler
comparisons and 18,915 contract boundary keys. The run checked the Core
getters at Ethereum blocks 26,730,172 and 26,739,674, the latter finalized
at measurement time, and checked the verifier route at that finalized head.

The archive passed the replay gate with 358,669 VM and Lean steps,
eight returned calls and 80 builtin checks. Lean used 314 proposed builtin
outputs. The volume and branch gates both failed. The command returned
exit code 1 with `vm_qualified=false`.

That run predates the constructor-first inventory, per-frame V3 checks,
full register comparison after builtin completion, and subsequent changes
to deployment and stored-pointer checks. Keep its input fingerprint and
results separate from new runs. The checker never consumes a saved report
as evidence.

## Interpret the JSON

Standard output carries one `hc.os.qualify.v1` record. Progress goes to
standard error. The optional report file must be new. Check the exit code,
`status`, `mode`, and the individual `gates`. Operational failures report
the stage and exception type without recording endpoint errors.

| Status | Exit | Meaning |
| --- | ---: | --- |
| `public_checkpoint` | 0 | All public checks passed. VM, volume and branches are `not_run`. |
| `vm_sample_passed` | 0 | Public checks, live verification, volume and branch gates all passed for this sample. |
| `failed` | 1 | A required check failed or a measurement fell below target. Unrun checks stay `not_run`. |

The volume gate requires 100 disjoint block heights and 10,000 verified
calls. The [branch gate](os-corpus.md#require-observed-branches-separately-from-volume)
independently requires returned, failed, legacy and empty-slot calls,
contract and library syscalls, deployments and replacements. The pinned
RPC interval has no empty-slot calls or class replacements. A small pilot
can yield useful checked evidence while failing both targets. Successful
public stages never set `vm_qualified` on their own. The report leaves
owner review, deployment correspondence and finished-call premises open.

[header]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/output.cairo#L157-L173
[direct]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/os_utils.cairo#L121-L177
[txinfo]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/common/new_syscalls.cairo#L35-L106
