# Replaying OS builtin pointers on recorded Starknet blocks

## December replay

Ten local executions match the pinned OS program. Lean checked every
transition in the original sparse images. The reference completions
also reproduced the same register traces. The two readers agreed on
242 frames and 2,420 validation rows. Rejections count changes to recorded
observations in the checker controls. They do not count rejected proofs.

| Block | Steps | Calls | Rejections | Ordinary records | Observed outputs | Proposed fills |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [20,216,429](../../conformance/starknet-host/os-20216429.json) | 240,266 | 4 | 149 | 11,059 | 835 | 224 |
| [20,216,482](../../conformance/starknet-host/os-20216482.json) | 351,310 | 7 | 245 | 17,497 | 1,200 | 296 |
| [20,216,537](../../conformance/starknet-host/os-20216537.json) | 2,059,899 | 88 | 2,837 | 116,868 | 7,079 | 666 |
| [20,216,624](../../conformance/starknet-host/os-20216624.json) | 179,202 | 2 | 87 | 7,520 | 664 | 152 |
| [20,216,734](../../conformance/starknet-host/os-20216734.json) | 568,052 | 9 | 305 | 31,037 | 1,491 | 290 |
| [20,216,797](../../conformance/starknet-host/os-20216797.json) | 1,094,232 | 9 | 317 | 61,097 | 1,736 | 438 |
| [20,216,963](../../conformance/starknet-host/os-20216963.json) | 331,416 | 8 | 273 | 14,820 | 1,145 | 354 |
| [20,217,010](../../conformance/starknet-host/os-20217010.json) | 1,989,722 | 49 | 1,595 | 136,682 | 5,009 | 4,038 |
| [20,217,068](../../conformance/starknet-host/os-20217068.json) | 358,669 | 8 | 279 | 17,832 | 1,451 | 314 |
| [20,217,359](../../conformance/starknet-host/os-20217359.json) | 2,320,882 | 58 | 1,889 | 126,647 | 5,302 | 1,002 |
| Total | 9,493,650 | 242 | 7,976 | 541,059 | 25,912 | 7,774 |

The 21 transactions include 239 returning Cairo 1 frames and three legacy
frames. Blocks 20,216,797 and 20,217,010 each enter one library syscall.
No frame demonstrated a failed return or an empty builtin list. No
replacement was observed. Only [one block](#checking-modular-data) had
nonempty modular segments. The ordinary output columns exclude them.

### Example with a complete trace comparison

The [included archive](../../conformance/starknet-host/os-20217068.zip) was generated
locally from public RPC data for mainnet block 20,217,068 with the [pinned VM
build](os-generate.md#build-with-cairo-vm-execution). Its program hash matches the
December 28 checkpoint. This is a new execution. The memory of the proof submitted
to Ethereum is unavailable. The two transactions ran with direct output flags
`use_kzg_da = 0` and `full_output = 1`. The configuration hash, both block hashes,
heights and global roots match the checked headers.

The [measurements](../../conformance/starknet-host/os-20217068.json) include
358,669 checked transitions, eight returning calls, 80 validator rows and 279
rejected observation changes. The class checks covered four code regions and
6,520 contract steps. The independent dispatch comparison matched 124 calldata
and ten return words. Of 17,832 ordinary records, 1,451 output cells were
observed and checked. The proposed completion supplied 314 missing outputs.
Strict mode refuses this archive. Neither modular segment has rows.

Blocks 20,217,068 and 20,217,359 use the original VM host. Seven use
the [Sierra 1.10 adapter](os-generate.md#sierra-1100-and-the-pinned-host-compiler).
For 20,216,963 the originating generator build is unknown. Its bytes,
program, runner and replay results are pinned. The two new samples at
20,216,537 and 20,216,963 were checked against the offline class and
dispatch inventory. Their corpus fields record zero live RPC providers.
The [public qualification](os-qualify.md) is a separate measurement. The reverted Invoke
at 20,216,624 had two observed returning frames. The receipt status cannot
supply a failed contract frame or an execution subtree.

### Stored pointers and memory addresses

The [VM relocation rule](https://github.com/lambdaclass/cairo-vm/blob/v3.2.0/vm/src/types/relocatable.rs#L375-L392)
adds the segment base to a stored offset. A pointer value can lie beyond
the last populated address. The Lean reader permits this only for a value
referring to the final extra segment, with a checked 64-bit sum. That
location cannot overlap a subsequent segment. The reader never extends the
image or populates a cell at that location. The segmented reader counts
these values separately and requires the Lean count to agree. Cell addresses,
instruction locations, frame extents and earlier segments retain their bounds.

At 20,217,359 both readers counted 14 stored values six cells past the end
of the final segment. No write to those locations was needed or accepted.

### How the replay counts deployment

The counter follows calls into [`deploy_contract`](https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/deploy_contract.cairo)
at PC 9,010. In the December program the call sites are 10,168 for the
modern syscall, 14,216 for account deployment and 15,343 for the legacy
syscall. The latter two move back 13 words in the historical program.
The reader checks the relative instruction, the next row, new AP and FP,
saved FP and return address. It reports the originating paths separately.
An entry at 10,072 records a modern syscall attempt. Counting just that
entry missed both the deploy-account call at 20,216,482 and the legacy
call at 20,216,734. The replay also found two legacy deployment calls
at 20,217,359. Reaching the common routine alone cannot establish a
successful deployment or persistence after a revert.

### Offline check

The test checks the digest of the gzip wrapper for 20,217,359 and of
the unwrapped ZIP. For manual use, run
`gzip -dc conformance/starknet-host/os-20217359.zip.gz > "$work/os-20217359.zip"`.
The other nine ZIPs need no unpacking.

Run the offline regression from the repository root with the VM runner and
built CLI. Without both options it checks only the static files. With both
it evaluates the Lean trace and records, compares the results with the pin,
and separately requires the strict run to fail at a missing output. Replay
does not contact a node. Repeat the [corpus check](os-corpus.md#generate-and-check-execution-artifacts)
to compare RPC entries, class regions, transaction contexts and boundary roots.

```sh
"$work/env/bin/python" -I tools/test_os_december.py --hc "$hc" --runner "$runner"
```

## Historical comparison

The two disjoint runs covered **36 historical mainnet blocks, 712 executed calls and 7,120
pointer checks**. Both runs passed. The OS is the September 29, 2026 program. It differs from
the December 28 program in [the candidate audit](os-assumptions.md). These results add
[issue 111](https://github.com/teddyjfpender/hairy-cairo/issues/111) A3 evidence for shared code.
All six assumptions remain open for the deployed system.

[Record checks](os-records.md) compare complete inputs and every observed output with cairo-lang.

## Inputs and provenance

The [pinned manifest](https://github.com/starknet-innovation/stwo-zig/blob/98a1d626598796a51f50ee7f51bde892068d25e7/vectors/starknet/mainnet/manifest.json)
identifies the producer as SNOS at `38cabc9`, sequencer APOLLO-0.14.3-RC.15,
`all_cairo`, full output, KZG DA off. These PIEs are local OS runs over recorded inputs.
The [checker](../../tools/check_os_replay.py) pins the SHA-256 of each zip, recomputes the program
hash from the stripped header and words, and checks both boundary block hashes and state roots
against the Starknet mainnet RPC when requested. The earlier boundary is the block immediately
before the first processed height. The checks here used `https://mainnet.nodes.starknet.org/rpc/v0_10`.

Two Ethereum archive providers returned
`0x046f93875b62cb80d59a129df06e3274fcc731dbb90fb301716d5fecb43bdaf8` for
`programHash()` at the [Core proxy](https://docs.starknet.io/learn/cheatsheets/chain-info#important-addresses)
at [26,083,188](https://etherscan.io/block/26083188) and
[26,084,000](https://etherscan.io/block/26084000). These observations bracket the sample.
We trust the providers. A getter at two heights does not prove uninterrupted registration,
identify which public proof covered a block or authenticate these particular PIEs.

All 246 words across 13 [pinned code fragments](../../conformance/starknet-host/os-words.json)
match all four pinned historical archives after accounting for the 13-word shift of `main`. The two relative
immediates in the exit fragment change by 13 to preserve their targets. The check compares
each word, including both adjusted immediates. No full-program equivalence follows.

## What was checked

The [optional VM binary](../../bench/host/runner/src/bin/os-replay.rs) uses cairo-vm 3.2.0
with secure PIE replay, the recorded step budget and an exact trace-length check. The
checker reads the original segmented memory separately. It never accepts a supplied list of
calls. A transfer from OS code into another segment must start at a known dispatch PC.
Every return must pair with the appropriate update and ten count checks before the next call.
The checker compares the executed name and width initializer, parameter addresses, Cairo 1
input wrapper, selection length, update suffix and the registers after its 188 steps with the
[compiled instruction proofs](os-assumptions.md#compiled-proofs-and-remaining-inputs).
It reconstructs the [reservation schedule](../../spec/HairyCairoSpec/Trust/OsComposition.lean)
starting after the length cell. It rejects overlapping or out-of-order updates and bounds
aggregate OS usage per tracked segment. The trace gives gaps in cells. Attributing them to
particular OS operations is still open.

| Condition | Checked observations | Outside this test |
| --- | --- | --- |
| O1 | Check the eleven-slot header, segment indices and lengths, and the closing sources for all tracked outputs and both modular pointers. The VM checks its final stack. | Public verifier inputs and mapping of a task to an outer proof |
| O2 | Resolve the selector in the relevant class table, check offset, entered PC and ordered builtin list, then compare both frame slots with the vectors supplied to validation. For Cairo 0 the incoming slots follow the syscall pointer in the context. | Binding to an independently certified class, hostile metadata on every path |
| O3 | Pair the update and each executed validation instruction with the old and new vectors, instance width and actual bounded count cell. Check all ten selectable kinds, including omitted slots and zero advances. | Returns or alternate paths absent from the trace |
| O4 | Require exact range-check continuity and count whole, nonnegative OS instances in the five other ordinary segments and both modular segments, including first and last gaps. Bound each gap and the total per segment below 2^64. | Which particular OS instructions consumed each gap |
| O5 | Check every count location against the update pointer and the observed prefix. Require distinct count addresses, a small net displacement and every range-check cell present and below 2^128. These last checks are stronger than the abstract field conditions. | Access control, arbitrary aliasing and monotonicity of every intermediate OS pointer |
| O6 | Compare actual relocation arguments, original task-range start, returned pointer, inequality inputs, computed difference and the first cell. Require the closing instructions in order. | Unexecuted paths, other bootloaders or verifier configurations |

Each negative control changes an observation after a clean replay. The expected rule must reject
that change. The checks cover both boundaries, both selected slots, each count, the segment
identity at each tracked handoff, a count location outside the prefix and the split length.
These are local checks of the replay rules. They do not modify a proof or rerun the VM on invalid memory.

## Measurements

| Starknet heights | VM steps | Calls | Checked advances | Selected builtin slots | Range-check split / stop | Rejected mutations |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 15,627,902–904 | 1,224,007 | 16 | 160 | 43 | 62,085 / 66,022 | 557 |
| 15,627,905–907 | 785,807 | 10 | 100 | 26 | 37,082 / 40,370 | 355 |
| 15,627,902–907 | 1,580,295 | 26 | 260 | 69 | 76,097 / 83,322 | 889 |
| 15,630,654–683 | 13,370,386 | 686 | 6,860 | 1,572 | 577,399 / 706,798 | 21,003 |

The first three rows include two extra modular handoff controls per call.
The 30-block row predates those controls. The original disjoint runs rejected
21,840 changes under the earlier control set.
The first two rows replay the third row's blocks in separate memories. The roots compose and
the ordered lists of class hashes, entry types, selectors, offsets, outcomes, slot names and
advances agree. Only the last two rows count toward the 36 blocks. Together they had
565 contract-call and 10 library-call syscall dispatches. All 712 entries returned successfully.
There was no recorded Cairo 0 entry, entry without builtins, panic, deployment or class
replacement in this sample. The offline tests exercise the legacy fallback and panic slot
conventions on constructed frames. Reverted transactions, early exits and out-of-gas paths
need additional traces.

The 30-block run alone had 49,209 Pedersen, 6,877 Poseidon and 144 bitwise instances in
OS gaps. Contracts advanced by 44,430 RangeCheck96 instances. Each modular slot was selected six times.
The aggregate pointer advances included 66 AddMod and 10,455 MulMod instances.
These are pointer counts only. They do not establish `BatchContract`, including the referenced
limbs and rows beyond a call's end. **AddMod and MulMod remain excluded.** The VM feature
enables replay of their slots. It changes no Hairy Cairo trust policy.

## Reproduction

Use the Python environment from [the snapshot build](os-assumptions.md#reproduce-the-comparison).
Run from the repository root. The 30-block PIE needs several GiB of memory for secure replay.
The Rust binary and the input files are local. Only the explicit RPC options query the network.

```sh
python3 -I tools/test_os_replay.py
cargo build --release --locked --manifest-path bench/host/runner/Cargo.toml \
  --target-dir build/os-replay --features os-replay --bin os-replay
runner=build/os-replay/release/os-replay
base=https://raw.githubusercontent.com/starknet-innovation/stwo-zig/98a1d626598796a51f50ee7f51bde892068d25e7/vectors/starknet/mainnet/pies/leaves
for pair in 15627902-15627904 15627905-15627907 15627902-15627907 15630654-15630683
do
  curl -fsSL "$base/$pair.zip" -o "$work/$pair.zip"
done
"$work/env/bin/python" -I tools/check_os_replay.py --runner "$runner" --historical \
  --eth https://eth.drpc.org --eth https://eth-mainnet.public.blastapi.io \
  --starknet https://mainnet.nodes.starknet.org/rpc/v0_10 --compare-split \
  "$work/15627902-15627904.zip" "$work/15627905-15627907.zip" "$work/15627902-15627907.zip"
"$work/env/bin/python" -I tools/check_os_replay.py --runner "$runner" --historical \
  --eth https://eth.drpc.org --starknet https://mainnet.nodes.starknet.org/rpc/v0_10 \
  "$work/15630654-15630683.zip"
```

Without `--historical` the checker requires the exact December 28 OS hash, pinned fragments
and a nonempty sequence of contract invocations. That mode still needs a matching block PIE.
The dated hash check is independent of the Starknet boundary checks. Neither substitutes for
a proof of OS behavior or the independent reviews.

### Check each CPU transition in Lean

Build the checker modules once and add `--lean` to a replay. For example, using the
same runner, environment and files as above, from the repository root:

```sh
(cd checker && lake build --wfail HairyCairoChecker.Starknet.OsObserved)
python3 -I tools/test_os_trace.py
"$work/env/bin/python" -I tools/check_os_replay.py --historical --lean \
  --runner "$runner" "$work/15627905-15627907.zip"
```

The checker runs `lake --wfail exe hc-os-trace` in `checker/`. This compiles the
[reader](../../tools/check_os_trace.lean) and its imports on the first run. The small
controls also exercise the interpreted reader. Both use the same Lean source.
The reader relocates the original memory records,
keeps holes absent and decodes the complete register stream. It checks the first
frame and includes the transition from the last instruction to the return segments.
The [soundness lemma](../../checker/HairyCairoChecker/Starknet/OsTrace.lean) gives
`Casm.Trace` from successful evaluation. Its window lemma extracts a `RunIn` when the
selected PCs stay in the claimed code region. The file parser, VM and invocation
of Lean remain part of the evidence pipeline. The run evaluates the decision
procedure, without generating a kernel proof term for the input file. The three-block
sample starting at 15,627,905 passed all 785,807 transitions. No input from that
sample establishes a December program execution or the deployed verifier's rules.

The [schedule reader](../../checker/HairyCairoChecker/Starknet/OsObserved.lean) also
scans every transition across the program boundary, pairs each call with its update
and reads ten validation frames. It reconstructs ABI ports from the ordered names
and actual vectors, checks the closing frames and the range and segment handoffs.
Lean and the segmented reader matched all ten calls in the three-block run.
The comparison requires the same execution order, entry index, duration, actual
PC/AP/FP triples on both sides, input/output vector addresses, count base and ten
triples of input pointer, output pointer and count per call. That is 41 numbers
per window. The segmented reader obtains the last 30 from the executed validator
frames. Lean reads them through the recovered vectors and count array. The
`lean_frames_sha256` field commits to the compared `OS_FRAME` lines with a
single space between fields, decimal numbers and a final LF per frame. The
unrelocated checks still enforce segment identities at adjacent boundaries.
`rangeChain` proves the range predicate from the Boolean result for those data.
`segmentChain` requires the whole-instance premise for the chosen kind, including
for modular builtins. That premise is never evaluated using dummy functions.
The check does not prove that all possible executions take one of the observed
paths or that each recovered port equals the Sierra parameter of a certified class.
For the separate check of entry metadata and executed class words, see
[the corpus protocol](os-corpus.md).

The `OsObserved.sound` theorem connects an interval of that trace to
`Certified.sound_in_chain` on [one total memory](os-records.md#a-separate-total-memory-for-the-class-theorem).
It requires a certified class, a valid call index and `Is`, admission and frame fit,
the loaded public cells, the start and first halt of the interval, the growth bound,
prices, the reported result and a conforming host.

The [window checker](../../checker/HairyCairoChecker/Starknet/OsWindows.lean)
recovers the two actual trace indices for each frame and checks the whole
partition independently of the frame parser. `ordered` proves strict separation.
`coverage` proves that a row is outside the program region exactly when it
belongs to a recorded window. `valid` relates every member to its dispatch,
entry, caller frame, first return and address-growth bound. The reader
requires both the Python and Lean counts to match and uses the same fixed-length
runner output file for both, mapping it read-only on the Python side.

`OsObserved.checkedCall` uses these results for a selected visit. The caller no
longer supplies the step interval, first-return proof, initial registers or
growth inequality separately. The class certificate, ABI and port identity,
frame fit, loaded cells, halt address, price table, observation and host
conformance remain explicit. This checks excursions on a supplied relocated trace.
Identifying them with every required semantic invocation on all accepted runs
is a separate obligation. The command leaves
`lean_memory.finished_call_premises` open even on a successful verification.

### December dispatch and the class boundary

For main PC 16,090 the reader checks the [compiled dispatch](os-dispatch.md)
on **every** window. It checks the initial table, the closing rows and
the handoffs as well as the instructions for the Cairo 1 selector or
the Cairo 0 context. The Python driver requires the exact dispatch count
and a second acknowledgement on total memory when using reference records.
The September program uses its own offsets and does not take this path.

For one trace and memory, the checks determine the windows and the observed
schedule, including the OS gaps. The disjoint budget accounts for selector,
contract, return and validation steps. With a matching compiled entry,
`OsDispatchAbi.checkedCall` derives `Is` for a Cairo 1 window. A replay
does not by itself provide that certified entry or the remaining placement,
price, outcome and host premises.

To check the pinned two-call and nine-call samples and change registers
and program words one at a time, run the following from the repository root.

```sh
(cd checker && lake --wfail build hc-os-trace)
python3 -I tools/test_os_dispatch.py --runner "$runner" --checker checker/.lake/build/bin/hc-os-trace
```

### Replay memory use

The segmented reader maps the runner trace read-only, streams the PIE memory
and bounds the dense address index by the observed file size. A large stored
pointer cannot cause a dense allocation. These are peak resident sizes in KiB
for the Python process, measured with `getrusage(RUSAGE_SELF)` on Linux in
separate processes, with the same VM binary and without Lean or live RPC.
The sorted replay summaries were byte-identical for each pair.

| Heights | Steps | Before | After |
| --- | ---: | ---: | ---: |
| 15,627,905–907 | 785,807 | 159,992 | 115,204 |
| 20,216,537 | 2,059,899 | 258,384 | 170,672 |

The separate Rust runner peaked at about 254,000 and 548,000 KiB
respectively. These two examples measure neither throughput nor the total
memory of a qualification job.

## One JSON report from hc

Use a trusted checkout, environment and runner. The `os` subcommand runs the
Python tools in the explicitly selected checkout. It never downloads a runner.
From that checkout, with the files from the reproduction above:

```sh
hc os inspect --repo .
hc os inspect --repo . --python "$work/env/bin/python" --eth https://eth.drpc.org --finalized
hc os inspect --repo . --python "$work/env/bin/python" --historical "$work/15627905-15627907.zip"
hc os replay --repo . --python "$work/env/bin/python" --runner "$runner" \
  --historical --check-assumptions "$work/15627905-15627907.zip"
hc os verify --repo . --python "$work/env/bin/python" --runner "$runner" \
  --historical --report "$work/os.json" "$work/15627905-15627907.zip"
```

Without a PIE, inspect compares the checked-in word fragments with the Lean
declarations and prints the pin. The optional [finalized comparison](#upgrade-check)
reopens the review on a changed verifier route. A failed request leaves status unknown.
With a PIE, inspect also compares its header, declared steps, code sites and
program hash. Remove `--historical` for the December hash. It is required by
default. `--require-pinned-program` makes that requirement explicit and
conflicts with `--historical`.

Replay adds secure execution and all six sets of pointer checks. Verify also
runs the Lean trace and schedule check, the [numeric checks](os-records.md)
and the [batch checker](../../tools/check_os_batch.lean). Use
`--require-complete` to reject missing numeric output lanes. The report is
written after all requested checks pass, and an existing path fails. CI should
check the exit status and use a fresh output path. Only the separate
[volume gate](os-corpus.md) counts distinct heights and checks class words
against RPC. No subcommand changes the trust policy, proves public binding,
certifies a deployed verifier or records owner approval.

### Checking modular data

In the [December replay at 20,217,010](../../conformance/starknet-host/os-20217010.json),
both readers matched 2,419 AddMod rows in 45 batches and 2,286 MulMod rows
in 45 batches. The longest batches had 153 and 139 rows respectively. Both
selected ports belong to call index 7 (zero-based), which returned. Neither
slice continued a previous batch or needed rows beyond the stop. All rows
were inside the selected call. A returned outer call does not identify the
exit taken by an individual circuit. These observations leave both builtins
outside finished-call certification.

The [batch projection](../../tools/check_os_batch.py) takes the two full segments,
the offset triples and the four-limb operands from the same PIE. Ordinary invocations
reject an empty pair of segments. An integrated verification of a run with no
modular activity reports zero rows. Such a run gives no nonempty batch evidence.

```sh
(cd spec && lake build --wfail HairyCairoSpec.Trust.OsBatchFailure)
(cd checker && lake --wfail exe hc-os-batch --self-test)
python3 -I tools/check_os_batch.py --historical "$work/15630654-15630683.zip"
```

Lean and the arithmetic reader agreed on 66 AddMod rows in 66 batches and
10,455 MulMod rows in 190 batches, the longest with 324 rows. The projection
used 118,886 observed cells. This is a standalone check on the 30-block run.
For a combined check add `--runner "$runner"` to the last command or run
`hc os verify`. The replay and batch projections must have the same SHA-256.
The checker intersects each selected or advanced modular pointer slice with the
complete validated segment. Each call reports how many batches start there,
whether the first row continues an earlier batch and how many further rows the
last header requires. A zero advance supplies no batch. Non-selected pointers
[may advance](https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/builtins.cairo#L113-L124).
The report separates these rows and the rows outside call updates from
actual advances of selected ports. An exit label describes the outer call.

This does not show that every selected slot in every deployed call is backed
by the verified batch, or demonstrate a successful or failing circuit invocation.

For a trace checked with `--lean`, [modularChain](../../checker/HairyCairoChecker/Starknet/OsObserved.lean)
uses the segment endpoints from the recovered schedule, the very same field-addressed
memory as the CPU, and the full [batch predicate](../../spec/HairyCairoSpec/Trust/OsBatch.lean).
A checked header can refer beyond the end of a call's slice. Missing referenced
cells fail.

[OsCircuits](../../checker/HairyCairoChecker/Starknet/OsCircuits.lean) relates
the resulting contracts to one indexed visit on that same total memory.

* `atPointer` uses the range and pointer chains to locate an aligned whole
  record in the call's interval. It applies the full segment contract there.
* `success` supplies both batch contracts to `Circuit.evaluated` when both
  header addresses lie within that visit. It recovers the output and each
  declared gate equation. It requires both locations even for an empty table.
* `failed` supplies the extra multiplication header and the three RangeCheck96
  contracts used by `Circuit.failed_gate`. The failure token and strict comparison
  are separate premises.

The two implications require a loaded descriptor, its bounds, the actual
Sierra branch relations, modulus conditions and the indicated locations.
An enclosing call can succeed while a circuit takes its failure branch.
A movement of either pointer supplies no evidence of that choice. The
finished-call checker still excludes the circuit uses and no receipt type
or trust policy changes.

The three-block sample at 15,627,905 passed with 522 proposed output cells
(466 Poseidon and 56 bitwise). All 785,807 CPU transitions, the ten calls
and their 100 advances passed on this completion as well as the sparse input.
Neither modular segment had a row in this sample. The expected reference table
digest is pinned in the [command regression](../../tools/test_os_command.py).

Run this end-to-end regression after building the CLI and the Lean modules.
It exercises the three commands, rejects the wrong profile, compares the
two JSON outputs and checks that empty modular segments have zero rows.

```sh
"$work/env/bin/python" -I tools/test_os_command.py --hc rs/target/release/hc \
  --runner "$runner" --pie "$work/15627905-15627907.zip"
```

## Upgrade check

Use the pinned Cairo environment for `--finalized`, including PyCryptodome.
[The check](../../tools/os_upgrade.py) reads every provider's finalized Core
getters and takes the lowest finalized height as the common observation point.
Providers ahead of that height must return the same canonical block hash there.
It uses EIP-1898 canonical block references for all configuration, code and
storage reads. A mismatch, missing response or provider disagreement stops
the command before report creation. There is no fallback to a newer block.

At Ethereum block 26,739,295
(`0x6d627f6b923f23700619f506d276644e99b15bee0ce7f9048fc91d91bd04ca96`),
both dRPC and PublicNode independently returned the same results for six getters, 17 storage positions, 19 distinct
runtime addresses and 1,182 bootloader words. This includes the Core config,
verifier pointer, both proxy hops, the selected CPU at index seven and twelve
CPU dependencies. The page registry is shared. The same loader words must
reconstruct the registered historical public page.

Recheck on each candidate or configuration change. If any value changes,
identify the first affected Ethereum block, capture new transactions and
source builds, and rerun the loader, class and execution checks for the
affected interval. Preserve the old profile for historical reproduction.
A matching sample cannot rule out an intervening change or authenticate
consensus. It confers no approval.
