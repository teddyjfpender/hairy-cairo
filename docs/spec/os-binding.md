# Five task outputs, one SHARP registration and three Starknet Core updates

**O1, evidence for the outer proof.** Three of the five public outputs match successive
Starknet Core updates spanning 4,500 blocks. All three select the prefixed aggregator.
The last update set Core's state at the [December 28 checkpoint](os-assumptions.md#what-the-deployment-evidence-establishes).
This resolves the identity of the outer loader, its configuration and its public builtin intervals for this
example. The unresolved question is how an inner OS execution obtained its own intervals. No owner decision
or independent review follows from this check.

| Ethereum mainnet | Observation |
| --- | --- |
| [26,729,872, pages][pages] | The memory registry received all five continuous output pages in one batch, 152 words in total. |
| [26,729,873, registration][registration] | Successful `verifyProofAndRegister` call through the SHARP proxy. CPU ID 7, `recursive_large_output`, 2^22 steps. Five unpacked tasks. |
| [26,729,886, task 2][update2] | Core received 32 words covering 20,213,428 → 20,214,928. |
| [26,729,888, task 3][update3] | Core received 30 words covering 20,214,928 → 20,216,428. |
| [26,729,890, task 5][update] | Core received 22 words covering 20,216,428 → 20,217,928. |
| [26,730,172, checkpoint][checkpoint] | Core still reported 20,217,928 and the same state root, block hash, OS, aggregator, config and registry. |

The [pinned inputs](../../conformance/starknet-host/os-binding.json) include the five signed
transaction envelopes, task metadata, auxiliary input, the last Core output, addresses and
runtime digests. The [checker](../../tools/check_os_binding.py) pins transaction and block hashes
for the page batch and two earlier updates in `PAGES` and `EARLIER`. The remaining two pairs
are in the JSON file. For each transaction it restores the four-byte selector and 32-byte words,
serializes the signed transaction with `eth-account` and compares its Keccak-256 digest with the
expected transaction hash. The page batch and registration use type 2, the updates type 3.
This binds the offline calldata to those transaction IDs. The separate receipt check below
verifies inclusion. Neither step verifies signatures or execution. Blob sidecars are outside
the transaction envelope.

With an archive, the checker repeats the same checks on fresh responses. It uses canonical block hashes for state
queries, verifies transactions and receipts against selected blocks and rejects removed,
reordered or cross-transaction logs. Both archive services in the
[OS snapshot](../../conformance/starknet-host/os-snapshot.json) returned matching observations.
These are observations of block-end state. This RPC comparison trusts provider responses. A separate
[offline check](#state-proofs-at-the-pinned-blocks) authenticates selected storage and code hashes
against the pinned headers. None of these checks validates Ethereum consensus, replays the EVM transactions,
checks the blob proofs or reruns the STARK verifier.

### State proofs at the pinned blocks

The [inclusion checker](../../tools/check_os_inclusion.py) verifies
[398 unique trie nodes and 20 headers](../../conformance/starknet-host/os-inclusion.json) offline.
It hashes the RLP headers, matches the five transaction block hashes and follows all 18 parent
links from block 26,729,890 back to 26,729,872. Block 26,730,172 is a separate trusted checkpoint.
The witness omits the intervening blocks after the last update. Its trust anchors are these
block hashes, without a proof of finality.

For each requested address, the checker follows the [account trie](https://ethereum.org/developers/docs/data-structures-and-encoding/patricia-merkle-trie/)
from the header's state root. It compares the account's code hash and follows the authenticated
storage root to each named location. All 32 account proofs and 111 storage reads matched.
Five reads establish absence, corresponding to unset registry entries. The remaining 106
establish values. The checker derives its expectations from the signed calls and contract
pins. It ignores the values reported separately by [`eth_getProof`](https://eips.ethereum.org/EIPS/eip-1186).

| Block ends | Authenticated storage |
| --- | --- |
| 26,729,872 | Five continuous page facts present. All five local GPS entries absent. |
| 26,729,873 | Five GPS entries present, all six page facts, the loader and page registry addresses, the CPU array length and selected CPU, all twelve CPU references and the two SHARP proxy destinations. Core still has the state immediately before the first of the three updates. |
| Each update and its parent | Core implementation, verifier, OS, prefixed aggregator, config, root, height and block hash. Both SHARP proxy destinations are checked at the update block. |
| 26,730,172 | The same Core and SHARP locations at the checkpoint. |

The registration proofs cover the code hashes of all eight direct contracts and eleven
additional CPU dependencies. The page registry is shared. The Solidity comparison checks
the two proxy constants, named Core storage tags, state struct order, and slot zero for the
fact mapping in both registries. These observations concern stored values at each block end.
Separating an individual call's effect from all other activity in the block would still
require execution evidence.

### Transaction and receipt inclusion

The [receipt checker](../../tools/check_os_receipts.py) rebuilds the transaction and receipt
tries from all 2,233 transaction and receipt pairs across the five blocks. All ten roots matched
the headers above. The [compact paths](../../conformance/starknet-host/os-receipts.json) allow
offline checking of the five selected pairs without storing unrelated transactions.

| Block | Transactions | Selected index, zero-based | Receipt logs |
| ---: | ---: | ---: | ---: |
| 26,729,872 | 298 | 44 | 5 |
| 26,729,873 | 1,051 | 32 | 6 |
| 26,729,886 | 214 | 22 | 3 |
| 26,729,888 | 189 | 28 | 3 |
| 26,729,890 | 481 | 87 | 2 |

For each index, the checker inserts the signed transaction bytes from the binding fixture into
the transaction leaf and follows the same RLP index under both roots. It checks each
[typed receipt](https://eips.ethereum.org/EIPS/eip-2718) for the matching type and success.
Of 19 authenticated logs, the event checks compare five continuous pages, the main page, five
GPS page hashes, three Core transitions and three Core updates. Two other logs fall outside
this comparison. The eight contract creation transactions remain separate archive observations.

## Connecting the public outputs to Core

The [page batch][pages] precedes registration by one block. For each entry the checker
compares the start, length, field prime and challenges with the selected CPU inputs,
recomputes Keccak-256 of the values and multiplies `z − address − α × value` over the page
modulo the Cairo prime. It then checks each continuous-page fact, including the start address,
against the emitted event and the memory registry. The registration adds the regular main
page. Together they account for 1,370 public memory cells before padding.

| Unpacked task | First value address | Output words | Relation to this Core |
| ---: | ---: | ---: | --- |
| 1 | 3,286,806 | 26 | Different program identifier |
| 2 | 3,286,834 | 32 | Exact calldata match, prefixed aggregator |
| 3 | 3,286,868 | 30 | Exact calldata match, prefixed aggregator |
| 4 | 3,286,900 | 42 | Different program identifier |
| 5 | 3,286,944 | 22 | Exact calldata match, prefixed aggregator |

For all five tasks the GPS local fact lookup changed from false at the page block to true
at the registration block. The checker requires a unique program-and-output match for each
Core update. For tasks 2, 3 and 5 the previous root, height and block hash agree with Core
at the update's Ethereum parent block. The new triple agrees with both the event and Core
at block end. The triples also connect across successive updates. Each update supplies two
blob commitments. The checker compares their versioned SHA-256 hashes in order with the
transaction, checks proof lengths and message extents and leaves KZG evaluation unverified.

### Direct OS and aggregator branches

Core uses output word 6 to select the program in the registry key. Zero selects the registered
OS. A nonzero value must equal the registered OS and selects the configured aggregator.
Each observed Core call has a nonzero marker. Holding each output digest fixed and substituting
the OS hash or the unprefixed aggregator hash gives six negative GPS local lookups at the
registration block. These controls test the program identifier. A zero-marker output would
have different bytes and its own digest. Only synthetic controls exercise that branch.
Either registry-key branch leaves open how the outer loader obtained the result.

### Checking the last update

1. The Core implementation's `Starknet.sol` lines 315–344 and 479–503 check the configuration,
   determine the program, and query the registry. Word 6 of the output (zero-based) is the
   pinned OS hash. Its presence selects the **prefixed aggregator** hash as the program identifier.
   We independently compute Keccak-256 of the 22 big-endian 32-byte words. It equals the emitted
   `LogStateTransitionFact` value `0xfd3f7cdcd4f31e58a2103b93d0524a5136661606cb32a192f3fcde70719dcbb5`.
   The output's new root, height and block hash match `LogStateUpdate`.
2. GPS `GpsOutputParser.sol` lines 183–223 bind program and output. All five trees here are single
   pages. Each public page start, length and hash agrees with its metadata and event. Task 5 has
   size 24 including the header, the same prefixed aggregator identifier and that exact 22-word
   output digest. The checker rejects any other tree shape.
3. Keccak-256 of the two words (prefixed program hash, output digest) gives the registry key
   `0x3116abdeba8020280e8fdf2e7e6d2057de12b60e4793a2439b2f52af45986635`.
   The selected GPS contract's `localIsValid` was false at the parent block and true at registration
   block end. The proxy's `isValid` returned true at the Core update and checkpoint. This distinguishes
   a local registration from reliance solely on an older registry via referral.

Core resolves the verifier from the storage slot given by Keccak-256 of
`STARKNET_1.0_INIT_VERIFIER_ADDRESS` (`NamedStorage8.sol` lines 148–152). SHARP's
`implementation()` is a call proxy. Its `callProxyImplementation()` selects the GPS
registry queried by `BaseCallProxy.sol` lines 93–114. The fallback for submissions can route by
operator. The GPS event emitter and local registry are checked separately. For this GPS version,
storage slots 3, 4 and 5 hold the loader contract, memory page contract and CPU array respectively.
We read the element at index 7, check its layout and read the config getter from GPS.

### Deployment and verifier dependencies

The checker verifies the eight direct deployment transactions in the same chain as the
registration. It hashes each signed transaction, checks its inclusion and successful receipt,
matches the created address and hashes the complete creation input. The archive supplies
inclusion and receipt data. The Sourcify step below independently splits that same input at
the end of the locally compiled creation program. In particular the [GPS deployment][gps-create]
specifies the loader, memory registry, eight CPU addresses and config hash. Its last CPU is the
[selected verifier][cpu-create]. That verifier's constructor also names the same memory registry.

The checker compares the compiler's storage layout with the slots read at registration. For the
CPU it binds all twelve addresses, including the entries of `auxPolynomials`, and compares the
runtime digests at each destination. The [pin](../../conformance/starknet-host/os-binding.json)
records them in `cpu_contracts`.

| CPU storage slots | Constructor source | Role |
| --- | --- | --- |
| 0 | `oodsContract` | Out-of-domain sample check |
| 1–2 | `auxPolynomials[1:3]` | Pedersen point coordinates |
| 3–5 | `auxPolynomials[3:6]` | Poseidon full round keys |
| 6–7 | `auxPolynomials[6:8]` | Poseidon partial round keys |
| 8 | `auxPolynomials[0]` | CPU constraint polynomial |
| 9 | `memoryPageFactRegistry_` | Same memory registry as GPS |
| 10–11 | Two statement contract arguments | Merkle and FRI statements |

The constructor's two immutable parameters are 96 and 30 for `numSecurityBits` and
`minProofOfWorkBits`. These are configuration values. The comparison establishes no
soundness estimate or semantic equivalence between the deployed code and Lean.

### Pedersen and Poseidon periodic columns

The [column check](../../tools/check_os_columns.py) compares all 1,144 coefficients in
the seven column programs selected by CPU slots 1–7. It reads the [Cairo formulas][columns]
at the loader revision and rebuilds the corresponding Solidity contracts. Both versions
use Horner's method. The Solidity compiler's syntax tree groups several operations in
one nested expression. The check reads the innermost operation first within each group,
checks the field modulus and final reduction, and compares every literal in execution order.
Each addition fits in 256 bits since its operands are a reduced product and a field element.

| CPU slots | Coefficients per program | Sourcify match IDs |
| --- | --- | --- |
| 1 and 2 | 512 each | 46828867, 46828526 |
| 3 through 5 | 8 each | 46829388, 46829414, 46828073 |
| 6 and 7 | 64 and 32 | 46827743, 46828948 |

At the registration block, all 28 calls to `compute` at 0, 1, 2 and the field prime minus
one agreed with the corresponding Cairo formula. The Cairo reference is named
`recursive_with_poseidon`. Only these seven tables are compared with the selected
`recursive_large_output` layout. Their agreement does not establish equivalence of layouts,
the constraints consuming the columns, Lean's `AirFns` or an inner task's builtin layout.

## What the proof exposes

`GpsStatementVerifier.sol` lines 84–151 and 172–328 and `MemoryPageFactRegistry.sol` lines 52–140
specify the page construction. We reconstructed all **1,218 address/value pairs** in order. These
include 1,182 program words at address 1, two frame cells, eleven inputs at 1,185 and eleven returned
pointers at 3,286,791, the config, task count and ten task header words. The main page hash
`0xcc1ed4de5262dc43a96f3895fc07167f68ddefb66bbbb9f3853d6f6811e2bdc0`,
length and cumulative product agree with the auxiliary input. The regular-page event includes the
same hash and product and the recomputed page fact. The padding pair is the first program cell.
The checker also checks separation of the program, initial and final frame cells and selected
builtin intervals for this sample.

| Public builtin | Base | Exclusive stop | Whole instances used | Exclusive capacity end |
| --- | ---: | ---: | ---: | ---: |
| Output | 3,286,802 | 3,286,966 | 164 | 3,286,966 |
| Pedersen | 3,286,966 | 3,292,156 | 1,730 | 3,385,270 |
| Range check | 3,385,270 | 3,531,800 | 146,530 | 3,909,558 |
| Bitwise | 3,909,558 | 5,000,218 | 218,132 | 6,530,998 |
| Poseidon | 6,530,998 | 6,715,888 | 30,815 | 9,676,726 |

The output begins at the final execution pointer. Its stop is the first Pedersen address.
For each remaining builtin the computed capacity end is the base plus the instance width
times the step count divided by the ratio. Each next public base equals this end, including
the unused tail. Poseidon has no next public base, so the last end is a calculation alone.
These extra checks distinguish an interval used by the program from capacity available in
this layout. The unused tails cannot extend a task's checked interval.

The trace has 16 rows per step and the public memory stride is 16. The six pages thus leave
4,192,934 padding cells out of 4,194,304 slots (`CpuVerifier.sol` lines 220–261).
The arithmetic bound `initial_fp + steps × 2^16 < 2^64` also holds for these inputs.
Applying it to other frames still requires a bound on their growth.

The public memory offset is 21 and the selection mask is `0x97`. The other six inputs and returns are
zero, including EC-op, RangeCheck96, AddMod and MulMod. Absence from this **outer** layout tells us
nothing about those builtins in an inner run.

The CPU's `CpuVerifier.sol` lines 135–159 bound the log step count below 50 and check the layout
and PCs. Its `LayoutSpecific.sol` lines 45–118 require output stop below 2^64. For the other selected
builtins they check the start below 2^64, order and the maximum advance from the step budget.
The compiler comparison reads all 23 public input offsets through the first page size,
the layout code, CPU height, public memory stride and number of range-check limbs.
It follows each of the four calls to `validateBuiltinPointers` in the syntax tree and compares
its start and stop indices, width and step ratio with the table used by the checker.
The latter tests alone do not imply an absolute 64-bit stop or whole-instance alignment. The checker
additionally verifies both properties on these actual values. These observations give no universal
address-separation result, per-call frame bound or proof about unread cells, partial instances or
the identity of the functions in `AirFns`.

## Matching the deployed program

We compiled the [outer loader][loader] in proof mode from cairo-lang revision
`d435ed7003919b3842a48fc07bbb06a08ed9bbad` using compiler 0.14.3a3. Every word matched
`getCompiledProgram()`. Compiling the outer source in the OS dependency revision `8262bd97`
gave 1,166 words instead. Keep the sources of the two builds distinct.

The [config calculation][config] yielded
`0x0634a34e6f4cea613644bdda8cf9a4b0ed0a255d67c745ab43419f7df036c65c`,
the GPS getter value. We rebuilt both simple loader variants and the circuit applicative loader,
then computed the list hashes, circuit commitment and final four-element fold. The verifier hashes
and circuit registry are [published inputs][inputs]. Their provenance, individual circuit builds and
soundness remain separate questions.

The tool compares the [Lean instruction lists](../../spec/HairyCairoSpec/Trust/OsLoader.lean)
against program words 752–756 and 769–784 before relocation. The [simple loader][simple] checks the
additional length by 64 bit equations. The [outer loader][outer] calls it and then processes outputs,
which may consume further builtins. Thus the simple loader's returned pointer needs its own bound
inside the public interval. Direct substitution of the public stop is unjustified.

The [table proof](../../spec/HairyCairoSpec/Trust/OsLoaderTables.lean) covers the 22
consecutive assertions at words 679–722. A run through that block with a bounded frame gives
the eleven encoded names at FP + 12 and widths at FP + 23. `slot_of_name` matches a loader
row to the OS by name, proving the width required by `OsTaskRange.Slot`. The pre- and
post-execution vectors and actual use of this size pointer still require evidence.
The checker compares the compiled order of all four loader variants with the OS main ABI.

| Builtin | Loader index | OS validator index | Cells | Active in this outer proof |
| --- | ---: | ---: | ---: | --- |
| Output | 0 | — | 1 | Yes |
| Pedersen | 1 | 0 | 3 | Yes |
| Range check | 2 | 1 | 1 | Yes |
| ECDSA | 3 | 2 | 2 | No |
| Bitwise | 4 | 3 | 5 | Yes |
| EC-op | 5 | 4 | 7 | No |
| Keccak | 6 | — | 16 | No |
| Poseidon | 7 | 5 | 6 | Yes |
| Segment arena | — | 6 | 3 | No |
| Range check 96 | 8 | 7 | 1 | No |
| AddMod | 9 | 8 | 7 | No |
| MulMod | 10 | 9 | 7 | No |

The last two widths cover headers only. They give no bound on indirect arrays or batch
progress and do not discharge either modular arithmetic contract.

### Where the loader checks a direct task

The [loader selector proof](../../spec/HairyCairoSpec/Trust/OsLoaderSelect.lean) follows
the actual six-argument helper in the outer image. Its previous-pointer argument accounts
for the extra check on omitted builtins. The separate OS selector has five arguments.

| Outer words | Result from the executed instructions |
| --- | --- |
| 6–40 | The helper processes each row once. A selected row pairs its name and pointer. An omitted row has the previous pointer. The branch bit follows from its field equation. |
| 41–57 and 621–630 | The wrapper computes the selected argument address and checks the final count. For a task declaring eleven builtins, `enter` derives all eleven argument cells, the saved frame and the return to word 631. Starting at 621 takes exactly 200 steps through the absolute call. |
| 631–645 | `result` recovers the returned cells from the actual allocation pointer using `get_ap`. It checks the declared number of selected slots again. |
| 646–655 and 58–84 | `verified` follows the same return vector into the eleven-row validator. For a full task it proves each pointer correspondence, derives the validator execution required by `OsTaskRange.Check`, and reaches 656 after 389 steps counted from 631. |
| 656–662, 801–806 and 785–800 | On the continuing branch, `next_task` follows 19 steps into the following load at word 587. The caller receives the post-task vector, the loader's own cursor after eleven checks and the name and width arguments from its parent. |
| 612 | `carry` copies the previous vector's range endpoint to the range slot of the next task. The preceding program hash computation is outside the cut. |

### Linking that call to the ordinary OS

The [joined proof](../../spec/HairyCairoSpec/Trust/OsLoaderLink.lean) uses one memory for the
loader and OS. Its `Direct` premise locates the fragments at disjoint bases, identifies the
caller and the initializer's name and width addresses, binds the absolute target to OS word
16,090 and supplies consecutive runs. In particular the body reaches OS word 16,148 in
the same frame. It may call other programs on the way. The stack bounds are explicit.

For loader base `b`, caller frame `f`, allocation pointer `a` at word 621 and allocation
pointer `z` at the OS closing cut, `linked` then proves the following.

* Both OS registers AP and FP start at `a + 154`. The actual range input comes from
  `f + 9`, the third slot of the caller's argument vector.
* [The executed return](../../spec/HairyCairoSpec/Trust/OsExit.lean) restores FP to `f`,
  AP to `z + 21` and PC to `b + 631`. The range output at `z + 12` is the same endpoint
  used in O6 and in the loader's eleven-row validator.
* The other seven modeled kinds have matching input cells, returned cells and widths.
  For AddMod and MulMod these are header facts only.

With the saved loop frame, a nonzero decremented count and a run through the next load
to word 612, `handoff` derives the two separate range pointers. At the next task frame
`z + 346`, the loader cursor at FP − 7 includes the eleven validation cells. The new task
input at FP + 9 equals the preceding OS endpoint. When the new task is also a linked OS
execution, `adjacent` gives the equality required between consecutive task intervals.
This addresses one continuing edge. It does not identify the first or last task in a proof.

For a simple-loader invocation with exactly **one** direct OS task, `OsLoaderLink.single`
constructs the range schedule itself. The count is read at the simple loader's output
pointer. No inference from the number of unpacked pages is involved.

| Words | One-task derivation |
| --- | --- |
| 670, 723–745 and 785–800 | `first_task` follows the setup, saved calls and branch to reach the load in 27 steps from 723. Its first vector, range cursor, names and widths come from the simple loader frame. |
| 612 | `first_input` binds the OS input to the provisional split in that frame. |
| 656–664, 785–807 and 746–751 | `single_end` follows the empty recursive branch and both returns. The relocation equates the initial split to the loader's post-validation cursor. It supplies both values entering the 64-bit check. |

Thus the first OS pointer equals the pre-validation loader cursor plus eleven. The executed
bit check and the public range guarantee then yield the range contract for this OS task.
The remaining premises include the loader and OS instruction fragments and runs, bounded
frames, count one, range consumption of the program load, pre- and post-processing and
a total budget for non-task checks.

For any **positive count of direct, full-width OS tasks**, the
[schedule proof](../../spec/HairyCairoSpec/Trust/OsLoaderSchedule.lean) derives the loop
frames, each handoff and the entire return chain. It uses the count at the output pointer,
bounded task frames, instruction fragments, program load runs and charges, each OS body
and the loader continuations. [First-exit uniqueness](../../spec/HairyCairoSpec/Trust/OsLoaderRun.lean)
joins these local runs into [one ordered timeline](os-loader-run.md#where-each-task-runs).
From word 670 through the last loader exit, `n` tasks take at least `608*n + 8` steps.
The range guarantee still requires the enclosing range interval and charge budget.

Given a complete loader schedule, `task_range` needs only the index and matching vector
addresses to identify the scheduled pair with these two endpoints. The resulting
`range_chain` also needs the OS split, final pointer, updates, handoffs and ABI bindings.
The public output pages do not provide these private frames, the schedule or evidence
that a particular direct task actually ran this OS. Only selected code fragments and
the call target are constrained here. The full program identity remains a separate check.

### One combined CPU trace for block 20,217,068

The [December PIE](os-replay.md#december-replay) provides an execution of the pinned
OS. The [loader check](../../tools/check_os_loader_cut.py) creates a local caller for it.
The caller starts at word 665 of the deployed outer image, where the simple loader
begins. A single task uses all eleven declared builtins. The caller's own program load
uses the Pedersen branch. Its local program commitment is therefore different from
the Blake identifier independently used to match the OS to the checkpoint.

The caller executes in cairo-lang without running hints. The checker supplies the
segment addresses, selector bits, whole-instance counts, 64-bit decomposition witnesses
and all 16,390 Pedersen instances using the library function. A fresh upstream VM run
produces the OS register trace. The checker relocates every recorded OS memory cell,
including pointers into the program and the extra data segment, into the same memory
as the caller. The two empty return segments resolve to the actual saved FP and PC.
Overlapping assignments must agree.

The [recorded observation](../../conformance/starknet-host/os-loader-joined.json) covers
**491,128 consecutive CPU transitions**. Of these, 132,459 belong to the loader and
358,669 to the OS. The checker inserts the body between the two caller portions and
passes the entire trace and 565,802 sparse cells to `hc-os-trace`. The Lean executable
checks each transition, including the call and return. It also
[recovers the task cuts and checks the range interval](os-loader-run.md#what-the-executable-checks)
in this same memory. The separate [OS replay](os-replay.md#december-replay) checks
call windows, builtin rules and the proposed completion of the OS memory.

The combined trace enters the OS at step 131,453, enters its closing code at 490,097,
resumes the caller at 490,122 and reaches the 64-bit check at 490,534. Indices start
at zero. All 16,496 cells in the local range interval are present and below 2^128.

| Use | Local half-open interval | Cells |
| --- | --- | ---: |
| Loader's validation | [569,025, 569,036) | 11 |
| OS before the transaction range | [569,036, 584,979) | 15,943 |
| Transaction range | [584,979, 585,521) | 542 |

The first OS cell contains 542. The pointer at the start of the transaction range
comes from the OS frame. The interpreter checks its relation to the input, the return
and the value at the first OS cell. For the caller, 242 pinned instruction words
support the Lean fragment proofs. A further 118 words support the concrete VM run.

The [paired replay](os-loader-run.md#two-calls-in-one-execution) repeats this same
OS execution in a second stack inside one loader loop. The 981,598 checked
transitions include the handoff to the next invocation and the two loop returns.
The separate result measures a repeated local task, with the original block and
the original OS program.

This experiment uses a locally chosen relocation, task count, caller and program
hash function. It supplies an example of the direct path and leaves the actual SHARP
schedule, inner layout, recursive layers, missing OS builtin outputs and deployment
correspondence open. The public marker on each Core update selects the aggregator.

### Exercising those instructions on recorded boundaries

The [VM check](../../tools/check_os_loader_cut.py) runs short pieces of the loader in
cairo-lang. They take 22 steps for table initialization, 200 through the call, 389 from
the task return through validation and 19 to enter a local successor's load. A separate
step at word 612 checks the new task's range input, for a total of 631 steps. The test
skips the successor's program load. It uses the pinned words without running program
hints, supplies selector bits, candidate pointers and quotients as local witnesses, and
checks both selection passes, the saved frames, return PCs and all eleven validator visits.

Each test uses **a locally constructed caller**. The checker streams a pinned historical
[OS PIE](os-replay.md#reproduction), compares every program word, checks its program hash,
reads all eleven input and return cells and matches the two return placeholders. It relocates
those boundary cells into the caller, uses the recorded main offset and resumes at the saved
return PC. The body is checked in the separate OS replay. The test does not connect the
historical program to the December proof, reproduce a complete bootloader run or model the
actual deployment's choice of layout.

| Historical blocks | Range-check cells used by the OS | AddMod headers | MulMod headers | Loader checks |
| --- | ---: | ---: | ---: | ---: |
| 15,627,902–15,627,904 | 66,022 | 0 | 0 | 11 |
| 15,627,905–15,627,907 | 40,370 | 0 | 0 | 11 |
| 15,627,902–15,627,907 | 83,322 | 0 | 0 | 11 |
| 15,630,654–15,630,683 | 706,798 | 66 | 10,455 | 11 |

The six-block sample overlaps both shorter samples. No counts should be added across the
four rows. The final row exercises both modular header advances in the local caller. Its
range consumption alone exceeds the entire observed outer use of 146,530. Separate synthetic
frames exercise every one of the 2,048 ordered subsets, including the empty set. These are
selector tests and make no assertion about which task headers a full pipeline permits.

The optional `--simple` comparison runs the complete local caller on each of these four
historical boundaries. Each spends 132,355 loader steps and 16,377 Pedersen instances.
These four comparisons omit the OS body. Only the December comparison above includes
the body and checks the combined CPU trace.

The [direct task proof](../../spec/HairyCairoSpec/Trust/OsTaskRange.lean) also uses words 58–84,
the [same validator](../../spec/HairyCairoSpec/Trust/OsValidate.lean) as the OS. The loader checks
**eleven** rows with range checks at index 2. The OS checks ten with range checks at index 1.
From the actual validator frames, relocation and handoffs, a bound on non-task consumption,
the executed bit check and the public range guarantee, Lean derives disjoint reservations,
the task count bound and the range guarantee for each direct task. Here that would allow
at most ⌊146,530 / 11⌋ = 13,320 direct tasks. If every direct task also supplies the
ordinary OS closing evidence, [each uses at least one more cell](os-loader-run.md#where-each-task-runs).
In that case the same interval would allow at most ⌊146,530 / 12⌋ = 12,210 such tasks,
even before subtracting the cost of program loads. The observed aggregator need not
meet that additional condition. Other builtin slices require the matching slots,
widths, bounded whole-instance gaps and the AIR and address premises.

In particular the five unpacked outputs do **not** imply five direct executions in this memory.
[Recursive unpacking][unpack] and the [circuit applicative path][applicative] can expose an
aggregator result without exposing the OS stack or task pointers. The public data cannot recover
which calls ran, the inner task endpoints or the O2–O6 witnesses. Bind each layer to its execution
and prove the pointer handoffs before using the [task lemmas](../../spec/HairyCairoSpec/Trust/OsTasks.lean).

## Reproduction

Use the Python environment from the [OS rebuild](os-assumptions.md#reproduce-the-comparison),
which includes `eth-account` 0.13.7. The options can be run separately. `--task-facts` checks
all five transaction hashes, all 152 output words, page hashes and products, five GPS keys,
the three Core calls and their boundary continuity offline. It also prints the outer intervals.
The main page needs the complete program from either `--cairo-lang` or `--rpc`.
The `--rpc` option queries historical receipts, registrations and contract state.
Combining the source and RPC options also compares all loader words directly.

```sh
git clone https://github.com/starkware-libs/cairo-lang.git "$work/cairo"
"$work/env/bin/python" -I tools/check_os_binding.py --task-facts
"$work/env/bin/python" -I tools/check_os_binding.py --cairo-lang "$work/cairo" \
  --rpc https://eth.drpc.org --rpc https://eth-mainnet.public.blastapi.io
"$work/env/bin/python" -I tools/test_os_binding.py
```

For the state and receipt proofs, install the two additional packages into that environment.
Both inclusion checks run offline by default. Regeneration needs providers with historical
`eth_getProof` and `eth_getBlockReceipts` support respectively. The commands write the fresh
data outside the repository.

```sh
"$work/env/bin/python" -m pip install trie==3.1.0 sortedcontainers==2.4.0
"$work/env/bin/python" -I tools/check_os_inclusion.py
"$work/env/bin/python" -I tools/check_os_receipts.py
"$work/env/bin/python" -I tools/test_os_binding.py
"$work/env/bin/python" -I tools/check_os_inclusion.py --rpc https://eth-mainnet.public.blastapi.io \
  --write "$work/os-inclusion.json"
cmp conformance/starknet-host/os-inclusion.json "$work/os-inclusion.json"
"$work/env/bin/python" -I tools/check_os_receipts.py --rpc https://eth.drpc.org \
  --write "$work/os-receipts.json"
cmp conformance/starknet-host/os-receipts.json "$work/os-receipts.json"
```

For the combined December replay, use the [VM runner](os-replay.md#reproduction)
and built Lean checker. This command runs offline, checks the memory and trace digests
and tests seven changes to the task count, instruction image, range cells or closing frame.

```sh
(cd checker && lake --wfail build hc-os-trace)
"$work/env/bin/python" -I tools/check_os_loader_cut.py --runner "$runner" \
  --checker checker/.lake/build/bin/hc-os-trace --controls
```

Add `--twice` to reproduce the two-task record and the extra control that omits
one task from the count.

With the four [historical archives](os-replay.md#reproduction) in `$work`, run the
boundary checks and synthetic subset controls together or individually.

```sh
"$work/env/bin/python" -I tools/check_os_loader_cut.py --subsets --simple \
  "$work/15627902-15627904.zip" "$work/15627905-15627907.zip" \
  "$work/15627902-15627907.zip" "$work/15630654-15630683.zip"
```

The separate Solidity comparison uses [Sourcify](https://sourcify.dev/) standard JSON records.
In the order below, the corresponding match IDs are 2136712, 55283230, 2350536, 17842180,
57513847, 57513447, 27210552 and 2837391. These are source records, not expert reviews.

| Contract source | Deployed address |
| --- | --- |
| core · Proxy | [`0xc662c410C0ECf747543f5bA90660f6ABeBD9C8c4`](https://sourcify.dev/server/v2/contract/1/0xc662c410C0ECf747543f5bA90660f6ABeBD9C8c4?fields=all) |
| impl · Starknet | [`0x73352c6228ec1dcf737973db9822bb8e8a465c99`](https://sourcify.dev/server/v2/contract/1/0x73352c6228ec1dcf737973db9822bb8e8a465c99?fields=all) |
| proxy · Proxy | [`0x47312450b3ac8b5b8e247a6bb6d523e7605bdb60`](https://sourcify.dev/server/v2/contract/1/0x47312450b3ac8b5b8e247a6bb6d523e7605bdb60?fields=all) |
| callproxy · CallProxy | [`0x3597c5cbcbcb30079a0bd2a68cde5f98272f9feb`](https://sourcify.dev/server/v2/contract/1/0x3597c5cbcbcb30079a0bd2a68cde5f98272f9feb?fields=all) |
| gps · GpsStatementVerifier | [`0x91c57b64738b80f4494d83b485ad3f9c0f95e2a3`](https://sourcify.dev/server/v2/contract/1/0x91c57b64738b80f4494d83b485ad3f9c0f95e2a3?fields=all) |
| boot · CairoBootloaderProgram | [`0x8ad2429dbd77ece844ed28222b26798a9449c2f3`](https://sourcify.dev/server/v2/contract/1/0x8ad2429dbd77ece844ed28222b26798a9449c2f3?fields=all) |
| cpu · CpuFrilessVerifier | [`0xbe0f8f150fd10798524b4de80ed75751658caef3`](https://sourcify.dev/server/v2/contract/1/0xbe0f8f150fd10798524b4de80ed75751658caef3?fields=all) |
| page · MemoryPageFactRegistry | [`0xe583bcde0160b637330b27a3ea1f3c02ba2ec460`](https://sourcify.dev/server/v2/contract/1/0xe583bcde0160b637330b27a3ea1f3c02ba2ec460?fields=all) |

We recompiled all eight with `solc` 0.6.12 or 0.8.24. The check pins the standard JSON inputs,
creation input digests and exact runtime code digests at registration. It locates the single copy
of the compiled runtime inside each creation program, including proxies with trailing data.
Both images use the same 32-byte IPFS digest from the deployed metadata trailer. The check
resolves immutable IDs from the compiler's syntax tree. It supplies each runtime `PUSH32`
operand from the decoded constructor values, the created address or the expected false flag.
It compares all remaining bytes, including the empty immutable operands in creation code.
The metadata substitution leaves source identity open. This check does not execute constructors
or independently recompile all downstream contracts.

For this optional step use local compiler binaries named `0.6.12` and `0.8.24` in `$work/solc`.
The Linux x86-64 [official builds](https://github.com/ethereum/solc-bin/tree/gh-pages/linux-amd64)
used here had SHA-256 digests `f6cb519b01dabc61cab4c184a3db11aa591d18151e362fcae850e42cffdfb09a`
and `fb03a29a517452b9f12bcf459ef37d0a543765bb3bbc911e70a87d6a37c30d5f` respectively.
The following commands fetch just the source records and use the local binaries.

```sh
for address in $(python3 -I -c 'import json; print(*json.load(open("conformance/starknet-host/os-binding.json"))["addresses"].values())')
do
  curl -fsSL "https://sourcify.dev/server/v2/contract/1/$address?fields=all" -o "$work/solc/$address.json"
done
"$work/env/bin/python" -I tools/check_os_binding.py --solc-dir "$work/solc"
```

For the periodic columns, add seven source records to the same directory. The column
checker can also run with `--cairo-lang` alone to compare the Cairo formulas with the pin.

```sh
for address in $(python3 -I -c 'import json; print(*(v["address"] for v in json.load(open("conformance/starknet-host/os-binding.json"))["cpu_contracts"].values() if "column" in v))')
do
  curl -fsSL "https://sourcify.dev/server/v2/contract/1/$address?fields=all" -o "$work/solc/$address.json"
done
"$work/env/bin/python" -I tools/check_os_columns.py --cairo-lang "$work/cairo" \
  --solc-dir "$work/solc" --rpc https://eth.drpc.org
```

Recheck the entire route when a proxy target, code digest, loader config, selected layout or
program changes. The historical comparison intentionally rejects different metadata or task trees.
An unavailable archive or source is inconclusive.

[pages]: https://etherscan.io/tx/0x17b5c7bf0c6609011b663e2f5822dc0c1830e83f95429bb1ca7e693c223de191
[registration]: https://etherscan.io/tx/0x5c257f606ce8a19196a0f7e4fffde959476df4c20de674dbd3acb8f44d255431
[update2]: https://etherscan.io/tx/0xdd0a61c32ec1de0761648e23575e0c1d0140673408321246428a79cb17fd10db
[update3]: https://etherscan.io/tx/0xdf79788f7bb4a22e6ebddcc34f61a7186756a8370c55faadf720176918c6981b
[update]: https://etherscan.io/tx/0x20da9a56bfd98bf936ff217076186dcb1542fbea80fa3bbb5d6e560bace261a9
[checkpoint]: https://etherscan.io/block/26730172
[gps-create]: https://etherscan.io/tx/0x4ea1492fde2394cb86630542ac96b58d95c55396fcb262a3d1891ddc404754a6
[cpu-create]: https://etherscan.io/tx/0x6e985bab7effd59c6c2237a7e64362b52dfca6f6d79756cd5942fd5012190c33
[columns]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/stark_verifier/air/layouts/recursive_with_poseidon/periodic_columns.cairo
[loader]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/bootloader/bootloader.cairo#L18-L35
[config]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/bootloader/run_bootloader.cairo#L262-L298
[inputs]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/README.md
[simple]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/simple_bootloader/run_simple_bootloader.cairo#L121-L168
[outer]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/bootloader/run_bootloader.cairo#L116-L186
[unpack]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/bootloader/run_bootloader.cairo#L395-L492
[applicative]: https://github.com/starkware-libs/cairo-lang/blob/d435ed7003919b3842a48fc07bbb06a08ed9bbad/src/starkware/cairo/bootloaders/circuit_applicative_bootloader/circuit_applicative_bootloader.cairo#L110-L203
