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
The earlier live measurement at `a333149` predates this additional binding
and the constructor-first ordering of Deploy Account traces.

## Transaction information in the included PIE

The [offline check](../../tools/test_os_tx_info.py) exercises this observer
on all eight dispatches in the [included execution](os-replay.md#december-replay)
at height 20,217,068. Both Invoke transactions had two signature words,
nine resource-bound words and empty paymaster, deployment and proof-fact
spans. Synthetic memory tests cover a computed deployment address and
nonempty proof facts. These controls give no deployed VM observations.

The [fixture](../../conformance/starknet-host/os-tx-info.json) contains the
block with receipts, its traces, state update and the ten preceding headers
needed for the block-hash contract. It includes two 46-node contract proofs
for the senders at the old and new heights, in transaction order. The test
recomputes all four commitments and checks both account classes against the
validation and execution calls. Each nonce equals the transaction nonce
before the block and that nonce plus one afterwards.

```sh
"$os_python" -I tools/test_os_tx_info.py --runner "$runner"
```

Omitting `--runner` skips the VM comparison. The offline test ties the
headers to this pinned archive. The combined public checks above independently
link those headers to Core. Comparing signature words does not verify a
signature. This test contributes no additional replay volume.

A separate secure VM replay check against locally regenerated archives
matched the new observer on 4, 9 and 8 frames at 20,216,429, 20,216,734
and 20,217,068, respectively. Those checks covered five Invoke transactions
and included the local header, block commitments, class tables and dispatch
comparisons. They did not rerun Lean or the live chain checks. The last
height overlaps the included execution. These counts do not qualify any
additional heights or exercise a Deploy Account transaction.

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
