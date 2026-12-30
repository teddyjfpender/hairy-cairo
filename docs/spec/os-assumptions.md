# Starknet OS assumptions in the December 28 candidate

**Keep O1–O6 open for owner review.** This is a technical audit of
[#163][rc] at [62a12344][candidate] against [issue 111][issue] and the [candidate assumptions][assumptions].
It gives no approval or independent expert certification. Review of the v0.2.0 list does not extend to this candidate.

We reproduced the OS and aggregator program hashes registered at the time of the PR. Neither of the two OS fixtures
cited in the original trust chapter matches the registered OS hash. The rebuild below identifies matching code.
It leaves open whether **every accepted run** of that program supplies the premises in Lean. There is no finding
here that a deployed check fails.

The [compiled proofs](#compiled-proofs-and-remaining-inputs) now reduce each assumption to
specific execution and correspondence obligations. We [matched an outer proof registration
to the December state update](os-binding.md) and [replayed 36 historical blocks](os-replay.md).
Those blocks use an earlier OS. [Ten local executions](os-replay.md#december-replay)
match the pinned December program and the cached boundary roots. The December registration exposes the outer proof and its outputs. The inner OS frames remain unknown.

See also the [December block and class inventory](os-corpus.md), [Sierra identities](os-class-identity.md),
[class rebuild differences](os-class-rebuild.md) and [historical builtin value checks](os-records.md).

The [December dispatch proof](os-dispatch.md) fixes the observed schedule
for a checked trace. It covers both context paths and charges each call
and its ten validation rows exactly once. The typed signature comparison
is available for Cairo 1. Its six-call fixture includes a panic, separately
from the successful December frames. Keep the distinction between this
conditional theorem and a proof covering every execution accepted by the
deployed verifier.

## What the deployment evidence establishes

At 16:59:59 UTC on December 28, 2026, Ethereum mainnet [block 26,730,172][block] immediately preceded the
17:00 UTC PR. We queried the [Starknet Core proxy][addresses] at
`0xc662c410C0ECf747543f5bA90660f6ABeBD9C8c4`. Both archive endpoints in the
[snapshot](../../conformance/starknet-host/os-snapshot.json) returned the same block hash,
implementation and [registered program hashes][protocol]. The reads used the block hash with
`requireCanonical=true`. We rely on the providers for chain state.

| Source or getter | Value at this block | Comparison |
| --- | --- | --- |
| `implementation()` | `0x73352c6228ec1dcf737973db9822bb8e8a465c99` | Recorded to detect proxy changes |
| `programHash()` | `0x01420d23187254d4dcf4006fa6ad997b0728f845416bcfd1478c7e8f804fb429` | Rebuilt OS, 16,376 words, main at 16,090 |
| `aggregatorProgramHash()` | `0x02526c12112a2d7f57f7ae74af7be1fe1b2766e4c34b0c88ceda16b70ed2d6c2` | Rebuilt aggregator with prefix, 3,186 words, main at 3,083 |
| [Fork 86afb1a5][fork], OS fixture | `0x60ad33489d71be515b7cb0bbbf368dc97ccf037e0120affc70fd065b0604d36` | Different |
| [Public 4e8183bc][old], OS fixture | `0x5e626fc37ac2ed8d00c239f934c4e789443c0f866182a0760044d0b96b029a7` | Different |

We built [APOLLO-0.14.4-RC.17][fixture] at `1e9fb7a3c3aca31105a997a0f41e9928db913bc8` with
[its cairo-lang 0.14.3a3 dependency][requirements]. This is the source used for OS links below. The fork originally
used 0.14.1a0. Both versions have the same [advance check][validate]. We used the [upstream flags][compile],
[program header and words][hash] and [aggregator prefix][prefix]. The raw aggregator hash alone differs.
The hashes do not identify a unique Git revision, compiler, hints, debug map, bootloader, proof layout or verifier.
Both providers returned the same three values again at finalized block 26,735,961. The observation is
specific to those two heights. The check does not continuously monitor upgrades.

The [ten-transfer PIE from the same tag][pie] is a useful negative control. Its program hash
`0x0602b02cff498684fae3d66016137978fdad45a5036878a57257689d4f3f6ccb` and 30 output words
match [its own proof facts][facts]. Its program differs from the registered OS. The rebuild checks
this distinction. It cannot substitute for recorded mainnet blocks in A3.

### Reproduce the comparison

From the Hairy Cairo root, with Python 3.12, Git and uv, use a fresh directory outside the checkout.
The script compiles a Git archive of the pinned revision, regardless of the working tree. The archive RPC
comparison can run separately with standard Python. The offline checks run [snapshot](../../tools/test_os_snapshot.py), [registration](../../tools/test_os_binding.py)
and [replay](../../tools/test_os_replay.py) controls. The rebuild, archive calls and VM replay are separate.

```sh
work=$(mktemp -d)
git clone --depth 1 --branch APOLLO-0.14.4-RC.17 https://github.com/starkware-libs/sequencer.git "$work/seq"
uv venv --python 3.12 "$work/env"
uv pip install --python "$work/env/bin/python" -c "$work/seq/scripts/requirements.txt" 'cairo-lang==0.14.3a3'
"$work/env/bin/python" -I tools/check_os_snapshot.py --sequencer "$work/seq"
python3 -I tools/check_os_snapshot.py --rpc https://eth.drpc.org --rpc https://eth-mainnet.public.blastapi.io --finalized
```

[The check](../../tools/check_os_snapshot.py) compares each result to the same fixed observation. With
`--finalized` it also compares all three getters at a finalized block. On a change, reopen the review and retain the
old evidence. A failed read is inconclusive. Check the loader, verifier and configuration separately even if these
three values agree. A contract's compiled class hash in an `hc` report identifies a different artifact.

## From the hypotheses to a call

Use one memory and index **executed calls** in OS order. Write `B` for the received range-check pointer,
`T` for the start of contract checks, `E` for the returned pointer, and `Pᵢ, Qᵢ` for one call's endpoints.
`cᵢ` is the value in a designated count cell. Equations in Cairo are in the field until the proof derives integer bounds.

The exact fields are in [OsChain and OsSegmentChain][chains]. Besides O1–O6, the theorem needs
`calls : n ≤ 2^64`, `whole_address` (range-check stop below 2^64), and `whole_values` (each **present** value
between base and stop is below 2^128). For each other required segment it needs `base_address` below 2^64 and
`whole` for every prefix of whole instances ending by the stop. That structure does not assume a 64-bit stop.
The call bound is inclusive. The number of steps in one call has a separate bound.

| Premise | Exact use in Lean | Source and validation in the rebuilt program | Further evidence before approval |
| --- | --- | --- | --- |
| **O1. Endpoints** | `O1_received`, `O1_returned`, plus range-only `O1_order`. [`split_le`][rcproof] needs integer order to put the first cell inside the segment. [Other segment order][segproof] follows from the counts. | [OS entry][osentry] and [exit][osexit] consume and return pointers. The comment about the bootloader cannot establish public binding. The synthetic witness sets endpoints from the same run. | **First priority.** Bind the actual outer public input and each task to the selected code and its own interval. Otherwise the proof can concern a different part of memory. See the bootloader section. |
| **O2. Entry and return cells** | `O2_cells` relates the values at each **present** port to `before/after`. [`rangePorts`, `kindPorts`, `callOf`][ports] and [`Is`][rules] identify the function and registers. `call_cells` transfers the result to the ABI. | [Cairo 1][entry] selects inputs at word 6911, calls at 6918, derives the returned subset at 6923. For slot `j` of `m`, the cells are `fp − m − 6 + j` and `ap − m − 5 + j`. [Cairo 0][legacy] takes a context and returns its pointers before two data cells. The new tests change individual slots. | **First priority for dispatch.** Bind class, selector, offset, ordered list and frame to the checked CASM, on success and failure. [Hashing metadata][metadata] alone cannot establish the inferred ABI. A different slot leaves the actual argument unchecked. |
| **O3. Advance** | `O3_checked` gives `Qᵢ − Pᵢ = cᵢ`. `O3_counted` gives `Qᵢ − Pᵢ = cᵢ × width`. `advance_lt`, `count_lt` and `after_eq` use these equations. | Calls to [`update_builtin_ptrs`][update] at 6933 and 8921 reach validation via 1518. [The quotient][validate] equals the range-check cell at 1384. Zero is allowed. The six-call fixture changes count cells. | Check the complete set of executed returns, including Cairo 0, failed calls and omitted builtins. An absent port makes O2 vacuous for that builtin. O3 still applies. A missing check can admit a backward or partial advance. |
| **O4. Continuity** | `O4_first/next/last` connect `T` to `E`. In other segments `O4_short` bounds each OS gap by **strictly fewer** than 2^64 whole instances, including both ends. `walk`, `before_val` and `before_eq` accumulate the advances. | [Transactions][txs] carry the contract pointer. [Deferred syscalls][deferred] execute after the parent returns. The OS can consume [Pedersen][ped] and [bitwise][bits] while copying the contract range pointer. The compiled fixture uses zero own instances of these kinds. | Account for each gap across dispatch, nested calls, block transitions and finalization. Check alignment, bounded OS use and every handoff. A gap can detach a call from the checked interval. |
| **O5. Count cells** | `O5_forward` is a **net** offset `T = B + k`, `k < 2^64`. Both `O5_cells` fields put count addresses in the range-check prefix `[B,T)`. [`own_cells`][rcproof] uses the split to bound their values. | [OS reservation][osentry] separates a temporary transaction pointer. [Relocation][relocate] includes an equality assertion. The test harness chooses its own fixed layout. | **First priority.** Derive the net bound and address membership from the compiled OS on all paths. These fields alone assert neither exclusive access nor monotonicity of every intermediate pointer. A count outside the checked prefix would lose its bound. |
| **O6. Split** | `O6_moved` is `E ≠ B`. `O6_first` says `mem[B] = E − T`. O1 and `O6_moved` give `B < E`, so `whole_values` bounds that difference before any count is used. With O5, `split_le` gives `B ≤ T ≤ E`. | [OS exit][osexit] calls relocation at 16150 and [assert_not_equal][neq] at 16154, then asserts the length at 16156–16157. The equal branch imposes an impossible equation. `segment_needs_range` shows why even hashes depend on this step. | Strong local evidence. Prove all compiled exits enforce these checks with the same relocated endpoints. Without O1 or O5 the check can depend on the very cells it is meant to justify. No separate O6 exists for hashes. |

Offsets are program words before relocation. The comparison checks the pinned words, selected debug locations and relative call targets.
It does not prove reachability, complete paths or the meaning of every instruction.

### Compiled proofs and remaining inputs

These additions to #163 prove properties of the actual instruction sequences under
`Casm.RunIn`. The [snapshot check](../../tools/check_os_snapshot.py) compares 246 words
in 13 [fragments](../../conformance/starknet-host/os-words.json) with a clean OS build,
including every signed immediate used by these proofs. The [loader check](../../tools/check_os_binding.py)
checks 360 words in 25 fragments of the 1,182-word outer loader. Lean fragment proofs use
242 words and the local VM test pins 118 additional words. The loader and the OS share the
same 27-word validator. The comparison is external to Lean. Each proof assumes the code
is loaded at the stated base, adequate address and stack bounds, the indicated frame,
and execution to a state outside the specified region. A run can stop at the next contract.

| Condition | What follows in Lean | What must still be supplied |
| --- | --- | --- |
| O1 | [OsLoader.additional](../../spec/HairyCairoSpec/Trust/OsLoader.lean) derives the 64-bit check. [OsTaskRange.schedule, task_range and task_builtin](../../spec/HairyCairoSpec/Trust/OsTaskRange.lean) restrict outer facts to **direct** tasks. [OsComposition.delivered](../../spec/HairyCairoSpec/Trust/OsComposition.lean) follows the final non-range values into the eleven-slot task convention. [OsLoaderLink.single and adjacent](../../spec/HairyCairoSpec/Trust/OsLoaderLink.lean) connect a single direct task and a consecutive pair respectively. [OsLoaderTimeline.connected](../../spec/HairyCairoSpec/Trust/OsLoaderTimeline.lean) joins a nonempty sequence and locates its boundaries on a matching CPU trace. | Whole-segment and address facts, actual outer and inner frames, the concrete task schedule and its correspondence across recursive proofs. |
| O2 | [OsSelect](../../spec/HairyCairoSpec/Trust/OsSelect.lean) proves ordered selection and the length check. [OsNames](../../spec/HairyCairoSpec/Trust/OsNames.lean) proves the ten names distinct and derives port agreement. [OsInvocation.dispatch](../../spec/HairyCairoSpec/Trust/OsInvocation.lean) combines the Cairo 1 input and return paths in one memory. [OsLegacy](../../spec/HairyCairoSpec/Trust/OsLegacy.lean) proves construction of the Cairo 0 context. [OsLegacy.dispatch](../../spec/HairyCairoSpec/Trust/OsLegacyDispatch.lean) connects it to the legacy return and update. | The certified class and entry, slot names and offsets, actual contract execution connecting the two runs, and the expected return PC and frame. |
| O3 | [OsSelect.update](../../spec/HairyCairoSpec/Trust/OsSelect.lean) validates the same vector that received the chosen outputs. [OsValidate](../../spec/HairyCairoSpec/Trust/OsValidate.lean) derives the initialized widths, ten count equations and updated pointers. The suffix takes 188 steps. Selection plus the suffix takes `347 + s` for `s` selected slots. | Every executed call has the matching update, table and vectors, including on failure. An unselected pointer can advance by a checked number of instances. A zero advance is permitted. |
| O4 | [OsComposition.range_chain and segment_chain](../../spec/HairyCairoSpec/Trust/OsComposition.lean) use one ordered sequence of returns. They fold lists of whole OS uses, including both end gaps, and derive every per-gap bound from one aggregate bound per kind. | Extract the complete ordered sequence, identify actual vector handoffs and final uses, and justify all gap lengths and the aggregate budget from execution. The aggregate bound is sufficient and stronger than O4. |
| O5 | [OsComposition.separated](../../spec/HairyCairoSpec/Trust/OsComposition.lean) places distinct ten-cell blocks strictly after the length cell and before the split. It also gives the arithmetic for the call bound. [range_at and other_at](../../spec/HairyCairoSpec/Trust/OsValidate.lean) locate each count at its row. | Bind the executed cursors and relocation to the schedule below. Justify the final offset bound across transactions and syscalls. Disjoint reservations alone give no memory isolation. |
| O6 | [OsExit.exit_sound](../../spec/HairyCairoSpec/Trust/OsExit.lean) follows words 16148–16169 including calls to 284 and 14. It derives relocation equality, nonzero movement, the first-cell equation and the actual returned range pointer. | Every accepted exit must reach these instructions with the right main frame and external caller. The ordering argument still uses O1, O5 and the whole range facts. |

For the OS, write `g i` for the other checks in gap `i`. Set `k₀ = 1 + g 0` and
`kᵢ₊₁ = kᵢ + 10 + g (i+1)`. The update for call `i` starts at `B + kᵢ`.
The final cursor is `T = B + kₙ`. With `kₙ < 2^64` and an address bound on `B`,
the proof obtains integer addresses without using any count values. The closing
code supplies the length before the count values are used for segment bounds.
With zero calls the last contract pointer is T and there is one OS gap.

For example, instantiate `Updates.runs` with the `Checked` conclusions of
`OsInvocation.dispatch` and its port result with the class's `Slots`.
Use the same vectors, cursor, table and program base throughout. The resulting
`OsChain` and `OsSegmentChain` are the original hypotheses for [the checker][bridge].
No theorem extracts those runs from an arbitrary accepted proof. The [replays](os-replay.md)
check the observed schedule on the December program and an earlier program. The [outer
registration](os-binding.md) is a separate observation. It does not identify a replay as
the private execution used for registration.

### Bootloader composition

For an outer OS program, bind the endpoints to the public interval. A task can share an endpoint with
the outer program, but cannot assume the global interval. Instantiate its
`base` and `stop` with the task endpoints. The simple loader can consume builtin instances while it
[loads a program, hashes it and selects its pointers][task-in]. It [reads returned slots and validates
all advances][task-out] using its own checks. It [relocates the tasks' checks after its own and verifies
the total task advance with 64 bits][loader]. This is a different check from the OS's O6.

**Added after the candidate.** [OsTasks.lean](../../spec/HairyCairoSpec/Trust/OsTasks.lean) proves three implications.

1. `BitSteps.small` derives the bound for `n ≤ 64` from the recursive bit equations with final
   quotient zero. It needs no correctness assumption on the quotient hint.
2. `TaskChecks.own` uses this bound and a bounded net loader advance to locate its prefix inside the
   assumed outer `RcSegment`. Given the count cells, handoffs and at most 2^64 tasks,
   `task_range` derives order, the address bound and range validity for each task. It needs no first-cell
   length assertion from the loader.
3. `task_builtin` uses the prefix, an outer `OsSegmentChain` and an explicit outer stop below 2^64 to
   derive the small base and every whole-prefix fact for a task's other segment. The proof accounts for
   the loader's own whole instances. The additional stop bound needs verifier evidence.

`publicRange` assumes `RcSegment` directly between the loader's received and returned pointers.
It does not connect them to `r.base`, `r.stop` or verifier input. These lemmas supply the arithmetic
part of O1 **if** the real slots match those endpoints. Their inputs
are partially discharged by `OsTaskRange`. The [matched loader and configuration](os-binding.md)
use a different source revision from the [reference bootloader][old-loader]. The outer program
can consume further checks after the simple loader returns. The new proof allows checks both
before and after the simple loader. Its frames, budgets, relocation and task handoffs still need
to be derived for the path in question. Five unpacked outputs do not imply five direct tasks.
Apply the reasoning separately to each execution memory. The [applicative loader][applicative] connects
outputs to aggregator inputs. A recursive or aggregated proof does not turn several runs into one memory.

For a direct OS task with all eleven builtins, `OsLoaderLink.single` derives the range
schedule assuming a count of one and the indicated loader and OS runs, frame and budget
bounds. It follows the initial vector, task return and relocation through the final
check. On the continuing branch, `adjacent` relates one pair of linked task boundaries.
For an arbitrary nonempty list, [OsLoaderSchedule](../../spec/HairyCairoSpec/Trust/OsLoaderSchedule.lean)
specifies the shared code, frames and runs. [OsLoaderRun](../../spec/HairyCairoSpec/Trust/OsLoaderRun.lean)
connects each next entry to the preceding return. The [timeline](../../spec/HairyCairoSpec/Trust/OsLoaderTimeline.lean)
then gives one run from the initial loader row through the final bit check, including all
intermediate tasks. For `k ≥ 1` tasks the lower bound is `227 + 608 × (k − 1) + 389`
steps. The first term is the prefix through entry, and the last term covers the final task
and closing sequence. `Timeline.aligned` and `Timeline.visits` place task entries, closing rows and returns
on any sufficiently long CPU trace starting in the same registers and memory. The
timeline assumes the schedule's runs. Identifying the private tasks in a registered
recursive proof still requires separate evidence.

The [combined trace](os-binding.md#one-combined-cpu-trace-for-block-20217068)
checks a local example on one memory. A simple loader took 132,459 steps and the
OS took 358,669 steps on block 20,217,068. The example uses a Pedersen program load.
The [paired replay](os-loader-run.md#two-calls-in-one-execution) repeats the same body twice.
Lean checks all 981,598 steps and the shared range boundary. This adds no distinct December block.
Neither the commitment choice nor the direct task layout follows from the public registration.

### Which calls count

A receipt, a syscall request and an OS invocation are different events. A missing selector, a no-op and
insufficient entry gas can return [before the call][early]. Reverted invokes can run validation and skip
execution before fee charging, and a [reverted L1 handler][skips] can be skipped entirely. In contrast,
a Cairo 1 entry returning a failure flag still passes through the update **before** the revert branch.
[Version dispatch][dispatch] separates Cairo 0 from Cairo 1. A legacy invocation contributes to pointer
continuity even if there is no Hairy Cairo certificate for that class.

For a recorded test, enumerate invocations from the instruction trace. Save the program and class hashes,
entry table, branch taken, registers, pre/post pointer vectors, selected ports, count addresses and values,
OS advances, split, relocation and public or task bounds. Cross-check against independent memory and public
input. Include [library calls][library], nested reverts, out of gas before and after entry, [constructors][deploy],
account validation, fee transfers, L1 handlers, [class replacement][replace], reordered or missing builtins,
an entry with no builtin, Cairo 0, multi-block and multiple tasks. Track skipped paths separately.
Mutate one endpoint, slot, count, location, gap or split at a time. A copied witness cannot independently
validate its own endpoints.

## What the user can infer from a report

- [`OsChain.no_wrap` and `call_segment`][rcproof] bound the total advance by 2^192 and derive
  `T ≤ Pᵢ ≤ Qᵢ ≤ E < 2^64` and valid cells. [`rcAir_of_chain`][bridge] supplies [`RcAir`][rcair]
  for the cells selected by [`rcAbi`][abi]. For a standalone top-level program, the OS call chain is
  unnecessary. The whole interval and runner binding still matter.
- [`OsSegmentChain`][segproof] derives alignment and order for Pedersen (3 cells), Poseidon (6), bitwise (5),
  EC-op (7) and RangeCheck96 (1). [`Served`][served] quantifies over matching counts with
  `c × width < PRIME`. [`builtinAir_of_chain`][bridge] supplies [`BuiltinAir`][platform] for the
  input and output slots. [`AirFns`][functions] gives fixed functions for the hashes and EC-op.
  Their identity with the published algorithms needs separate evidence. Bitwise uses `bitwiseOutputs`
  and RangeCheck96 uses `Contract96`.
- [`rules_of_chain` and `Certified.sound_in_chain`][rules] require the range chain and other chains
  for the kinds taken and returned, including their whole-segment hypotheses. The selected call must
  match the entry and placement. Field addresses, `fp + steps × 2^16 < 2^64`, public cells including
  the return word, prices, a certified class, total memory, a run reaching the halt, its readout and
  conforming replies are still needed for the class conclusion. It gives `Settled ∧ Accepted` for that
  finished call. It does not establish termination, success or a history of transactions.
- [`finished-calls` and `finished-calls-listed`][survey] use [`Certified.within`][within] and the
  platform premises. The checker does **not** execute a bootloader or construct a chain for each
  receipt. The source comparison [reuses those entry premises][source] and gives no new claim.
  The ordinary class scopes `range_check`, `external_air` and `external_rc96` need an explanation of
  shared memory when applied on Starknet. The `hc certify` class report now names O1–O6 in
  `not_covered`. Raw `hc-check` receipts retain their `air.*` identifiers, with no OS version claim.
- `optimized-to-original` uses a [separate alternative][ranged]. A checked range chain can supply
  `RcAir` alongside the trace and tail conditions. Otherwise each site's `RcHyp` needs justification
  (`range_bounds`). [`Supplied.builtins`, prices and curve facts][supplied] remain separate.
  O1–O6 do not discharge all of these premises. [Policy defaults](../../tools/trust-policy.json) stay off.

### Why AddMod and MulMod stay excluded

Both use seven cells per header. [`BatchContract`][batch] also constrains the rows referenced by the
header and the limbs in the same heap. Those references can extend beyond a call's returned pointer.
Generic pointer arithmetic transfers a supplied `whole` premise. It cannot establish the batch equations.
[The standalone measurements][measure] reach no AddMod instance in four of eight runs. The MulMod
measurements cannot qualify the pair.

[`segmentAt_circuit`][excluded] excludes tracked uses of these kinds. [`loose` and `definite`][definite]
reject `circuitEval` and `circuitFailure` in [`certifyCode`][check]. [`signed`][signed] still permits modular pointers in
an otherwise valid signature. A matching unused slot can therefore name `air.add_mod` or `air.mul_mod` in a
report and require the stronger chain premise via `Takes`. [`inChain`][inchain] refuses those slots.
Neither the presence of a name nor separate lowering under `external_circuit` establishes circuit coverage.
The [modular reader and proof](os-replay.md#checking-modular-data) now check full observed
batches and supply the whole-segment premise for a matching heap. At 20,217,010
one returned call advanced through 45 batches of each kind. Its exit status cannot
establish which circuit branch ran. Keep both kinds excluded until
the deployed constraints are linked to this predicate, the certified class paths consume it, and
nonempty successful and failed calls are exercised across segment slices.

## Evidence and open decisions

| Evidence | What it establishes | What is still missing |
| --- | --- | --- |
| [Lean controls][controls] | `range_needed` covers 15 fields and `segment_needed` 11 per ordinary kind. Omitting a field permits a bad slice in that model. `segment_misaligned` and `segment_needs_range` isolate width and O6. `block_rules` has two hand-built frames. | These memories need no executing OS. Necessity in the model does not establish necessity of the precise bound or a deployed violation. |
| [Six compiled calls][test] in one [custom caller][caller] | Constructor, transfer, digest, panicking transfer, balance read and mask. [`chain` and `inChain`][witness] check the common memory and the other call premises. Count cells, record cells and range values are changed one at a time. | The [replay][replay] fills holes with zero, adjusts selectors, reconstructs endpoints and assumes zero own gap counts for other builtins. It uses finite hash tables and an empty EC function. It requires activity for range checks, Pedersen, Poseidon and bitwise only. |
| [New pointer controls](../../tools/check_contract_class.lean) | Hold the chain fixed, change base and stop separately and each input and return slot separately. Require O1 or O2 to fail in that segment and the chain to reject. Compare the compiled slots with the upstream list. The two-frame control includes EC-op and RangeCheck96. | This exercises the checker. These control frames are synthetic. The recorded blocks and public input below are separate tests. |
| Rebuilt hashes and compiled sites | Historical program identity evidence for part A4 of [issue 111][issue]. | A hash match alone supplies no execution facts. See the [compiled proofs](#compiled-proofs-and-remaining-inputs) for their separate hypotheses. |
| [Outer loader and verification inputs](os-binding.md) | One SHARP registration, a main page and five continuous pages, three Core updates, 1,218 public address/value pairs and 1,182 loader words. Checked eight contract runtimes, 32 account proofs, 111 storage reads, five signed transactions and receipt paths, and 1,144 periodic column coefficients. | The task exposes the prefixed aggregator. Its public data do not expose the inner OS memory. No independent proof verification or consensus check. |
| [December inventory](os-corpus.md) | Boundary blocks, parent links, 34,982 RPC invocations and 165 class responses over 1,500 blocks. | A reverted transaction can omit a subtree. No matching CPU memory or inner proof is derived. |
| [December class rebuilds](os-class-rebuild.md) | 154 Sierra identities matched. 150 rebuilt classes matched words, segment declarations and entry tables. | Four positive segment declarations differ. Three of the ten shortest classes pass the whole-class finished-call check conditionally. Eleven of 25 entries in the eight checked tables passed. That does not supply the remaining premises at dispatch. |
| [December class roots](os-class-state.md) | Verified 1,500 headers and 154 class memberships under a common root at 1,501 block boundaries. All four disputes resolve to the unsegmented Blake2s candidate. | The header commitments do not attest to the RPC call tree or the memory loaded during each transaction. |
| [Numeric records](os-records.md) | All 75,309 observed outputs matched the pinned reference. | 20,029 missing output lanes. A calculated replacement is a proposed completion. |
| [December OS replay](os-replay.md#december-replay) | Lean checked 9,493,650 steps across ten sparse local executions. Both readers matched 242 frames including three legacy frames and 2,420 validation rows. | 7,774 missing output cells. No failed return, zero-slot frame or replacement. No inner proof memory. |
| [Historical OS replay](os-replay.md) | Secure VM replay on 36 distinct mainnet blocks, 712 calls, 7,120 row checks and 21,840 rejected changes to observations. Two overlapping subruns reproduce the joined call sequence and roots. | Older OS. All calls returned successfully. These historical blocks cannot supply December branch coverage. No claim about arbitrary paths. Batch contents have a separate test. |

In a focused replay of the six calls, the CASM words matched the upstream compiler. Lean accepted
all six frames, including the panic, with 17 syscalls, 8 Pedersen, 1 Poseidon and 3 bitwise records.
It rejected changes to 8 endpoints, 26 stack pointers, 37 caller checks, 45 record cells and 63
range-check values. The two-frame test rejected 12 endpoint and 24 stack changes.
The initial run called the Rust compiler library directly. We repeated the six-call
test with the full [class harness](../../tools/check_contract_class.py), the upstream
2.22.0 testing host, both Hairy Cairo compiler backends, strict metered receipts and
the native checker. It reproduced the counts above and rejected 107 changed classes.
The custom caller remains distinct from the OS.

The local validation used unoptimized binaries. `make audit-axioms` checked 59,611
theorems and 53,367 definitions across 1,078 modules using only `propext`,
`Classical.choice` and `Quot.sound`. The 100 metered Sierra programs in the
compiler corpus produced strict receipts and matched freshly generated upstream
bytecode. That corpus counts programs, separately from the OS block target.
These checks leave the optimized workspace and release qualification open.

The new Lean test also treats the two frames as tasks starting after the loader prefix `[11,23)`.
Cell 11 holds 1 and the combined task length is 3, so the OS first-cell equation is false.
The bit equations still give the two ranges and the second task's Pedersen records, allowing
the loader's own records on both sides. A backward total advance by one cannot meet those equations.

Recheck the proof dependencies with `make audit-axioms` and the compiled sample with `make test-contract-class`.
For just the hand-built controls after building the imports, run
`cd checker && lake env lean --run ../tools/check_contract_class.lean --pointer-controls`.

### Open questions from issue 111

These are engineering findings to take to B1–B3. Each unanswered question remains open.

| Area | Finding for this candidate | Consequence |
| --- | --- | --- |
| B1, all paths and hostile class metadata | Unclear for the deployed system. The two inspected call sites validate advances. There is no exhaustive trace or refinement proving that all executed calls use the matching entry, list and slots. | A different slot or a skipped check would leave a call outside the proof. |
| B1, influence on the prefix and backward movement | Unclear. O5 specifies locations and a small net advance. It does not forbid aliases or prove that no intermediate pointer decreases. | Establish the postconditions even with untrusted code and hints. A proof of exclusive access would be stronger. |
| B1, circularity and several runs | The O6 argument is non-circular **given** O1, O5 and the whole range facts. Each task and run still needs its own instantiation and output binding. | A loader or aggregator mismatch can invalidate the application to an OS run. |
| B2, unread cells, partial records and separation | Unclear. [Record addresses][record] and [96-bit cells][record96] include natural offsets. [FieldMemory][field] relates addresses modulo the prime. [Replay memory][solid] supplies this by construction. No deployed AIR-to-memory correspondence is proved. | Show the actual constraints admit a total completion preserving all observed cells and every required record. A partial final record needs a stop and padding argument. |
| B2, public input, bounds and soundness | Unclear. The [outer example](os-binding.md) identifies the verifier, layout, step budget and concrete intervals. Inner layouts, universal bounds and soundness error remain open. A step limit alone does not bound the starting frame pointer. | Prove both the count bound and `fp + steps × 2^16 < 2^64`, then account for the soundness assumptions separately. |
| B3, statement strength, use and reports | The examples rule out some empty-premise concerns. The field controls concern the segment lemmas, not minimality for a fixed class. [Record contracts][contract] are implications for matching records. Neither `Served` nor a missing return slot alone proves existence of a complete record. The actual ABI and run are essential. | Check satisfiability for recorded calls, review the strength of each premise, and verify which reports expose them. No claim of exhaustive report coverage. |

### Recommended order before owner approval

1. **O1 and O5 first, with O6.** Recover the inner proof chain, bind the task slots at each layer,
   derive the loader frames and OS cursor schedule with budgets, and prove that all accepted exits
   reach the closing code. Repeat the loader and verifier comparison on any upgrade.
2. **O2, O3 and O4 together.** Obtain full PIEs for the registered December program, including
   the missing branches listed in [the replay](os-replay.md) (A3). Prove complete dispatch,
   slot mapping, validation and gap accounting against the pinned bytecode (A5). An
   [upstream final stack check][runner] alone does not examine every call.
3. **Whole segments and functions (A6–A7).** Map every premise to the named deployed constraints
   and verifier. Cover unread cells, the last partially used instance, address separation and wrap,
   public stops, trace limits, all supported builtin functions and the proof system's soundness
   assumptions and error. None follows from `#print axioms`.
4. **Independent reviews B1, B2 and B3 remain open.** Request OS, proof-system and Lean statement
   reviews from people independent of the corresponding work. Record the commit, paths, answers,
   uncertainty and corrections per question. Leave owner acceptance as a separate decision.

[rc]: https://github.com/teddyjfpender/hairy-cairo/pull/163
[candidate]: https://github.com/teddyjfpender/hairy-cairo/commit/62a123441721ffbfc561b3c1aab5e141f04c68ad
[issue]: https://github.com/teddyjfpender/hairy-cairo/issues/111
[assumptions]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/docs/assumptions.md#builtins-across-calls
[block]: https://etherscan.io/block/26730172
[addresses]: https://docs.starknet.io/learn/cheatsheets/chain-info#important-addresses
[protocol]: https://docs.starknet.io/learn/protocol/snos#using-snos-to-update-starknets-state
[fork]: https://github.com/madara-alliance/sequencer/blob/86afb1a595e61d1322997bbd0e7c941232ae6f96/crates/apollo_starknet_os_program/src/program_hash.json#L2
[old]: https://github.com/starkware-libs/sequencer/blob/4e8183bccb0caf0691067b1e06ab185822268aab/crates/apollo_starknet_os_program/src/program_hash.json#L2
[fixture]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/program_hash.json#L2-L5
[requirements]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/scripts/requirements.txt#L11
[validate]: https://github.com/starkware-libs/cairo-lang/blob/8262bd97a01e47e4ffe5dc4a1b51f84a496176a6/src/starkware/cairo/builtin_selection/validate_builtins.cairo#L11-L55
[compile]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_infra_utils/src/cairo0_compiler.rs#L161-L177
[hash]: https://github.com/starkware-libs/cairo-lang/blob/8262bd97a01e47e4ffe5dc4a1b51f84a496176a6/src/starkware/cairo/bootloaders/hash_program.py#L23-L52
[prefix]: https://github.com/starkware-libs/cairo-lang/blob/8262bd97a01e47e4ffe5dc4a1b51f84a496176a6/src/starkware/cairo/bootloaders/aggregator_utils.py#L25-L37
[chains]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/spec/HairyCairoSpec/Trust/OsChain.lean#L93-L155
[rcproof]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/spec/HairyCairoSpec/Trust/OsChain.lean#L194-L278
[segproof]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/spec/HairyCairoSpec/Trust/OsChain.lean#L299-L399
[osentry]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/os.cairo#L68-L112
[osexit]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/os.cairo#L143-L167
[ports]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/OsCalls.lean#L40-L55
[rules]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/OsCalls.lean#L132-L186
[entry]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/execute_entry_point.cairo#L210-L272
[legacy]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/deprecated_execute_entry_point.cairo#L145-L202
[metadata]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/contract_class/blake_compiled_class_hash.cairo#L201-L215
[update]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/builtins.cairo#L81-L157
[txs]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/execute_transactions.cairo#L52-L110
[deferred]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/execute_entry_point.cairo#L282-L308
[ped]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/syscall_impls.cairo#L490-L515
[bits]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/syscall_impls.cairo#L956-L985
[relocate]: https://github.com/starkware-libs/cairo-lang/blob/8262bd97a01e47e4ffe5dc4a1b51f84a496176a6/src/starkware/cairo/common/segments.cairo#L5-L10
[neq]: https://github.com/starkware-libs/cairo-lang/blob/8262bd97a01e47e4ffe5dc4a1b51f84a496176a6/src/starkware/cairo/common/math.cairo#L31-L47
[task-in]: https://github.com/starkware-libs/cairo-lang/blob/8262bd97a01e47e4ffe5dc4a1b51f84a496176a6/src/starkware/cairo/bootloaders/simple_bootloader/execute_task.cairo#L151-L206
[task-out]: https://github.com/starkware-libs/cairo-lang/blob/8262bd97a01e47e4ffe5dc4a1b51f84a496176a6/src/starkware/cairo/bootloaders/simple_bootloader/execute_task.cairo#L245-L316
[loader]: https://github.com/starkware-libs/cairo-lang/blob/8262bd97a01e47e4ffe5dc4a1b51f84a496176a6/src/starkware/cairo/bootloaders/simple_bootloader/run_simple_bootloader.cairo#L108-L169
[old-loader]: https://github.com/starkware-libs/sequencer/blob/4e8183bccb0caf0691067b1e06ab185822268aab/crates/apollo_starknet_os_program/src/cairo/starkware/cairo/bootloaders/simple_bootloader/run_simple_bootloader.cairo#L111-L173
[applicative]: https://github.com/starkware-libs/cairo-lang/blob/8262bd97a01e47e4ffe5dc4a1b51f84a496176a6/src/starkware/cairo/bootloaders/applicative_bootloader/applicative_bootloader.cairo#L110-L210
[early]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/execute_entry_point.cairo#L154-L204
[skips]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/transaction_impls.cairo#L325-L390
[dispatch]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/entry_point_utils.cairo#L32-L60
[library]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/syscall_impls.cairo#L242-L283
[deploy]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/deploy_contract.cairo#L81-L92
[replace]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/apollo_starknet_os_program/src/cairo/starkware/starknet/core/os/execution/syscall_impls.cairo#L883-L921
[bridge]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/OsCalls.lean#L84-L126
[rcair]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/SierraCasm/RcSound.lean#L77-L79
[abi]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/SierraCasm/Kernel.lean#L487-L493
[served]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/Builtins.lean#L153-L156
[platform]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/Class.lean#L192-L212
[functions]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/spec/HairyCairoSpec/Trust/Contracts.lean#L78-L125
[survey]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/Report.lean#L53-L96
[within]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/Sound.lean#L371-L382
[source]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Contract/Claim.lean#L119-L138
[ranged]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Improve/Join.lean#L718-L727
[supplied]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Improve/JoinTyped.lean#L149-L171
[batch]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/spec/HairyCairoSpec/Sierra/Libfuncs/Evaluate.lean#L55-L68
[measure]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/docs/spec/02-trust-base.md#L2030-L2058
[excluded]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/OsCalls.lean#L190-L203
[definite]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/Builtins.lean#L29-L57
[check]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/Check.lean#L187-L201
[signed]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/Class.lean#L258-L273
[inchain]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/OsWitness.lean#L116-L142
[controls]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/OsControls.lean#L520-L920
[test]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/tools/check_contract_class.py#L370-L384
[caller]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/bench/host/runner/src/chain.rs#L74-L135
[witness]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/OsWitness.lean#L39-L102
[replay]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/tools/check_contract_class.lean#L285-L340
[runner]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_os/src/runner.rs#L77-L87
[pie]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_transaction_prover/src/proving/prover_test.rs#L102-L138
[facts]: https://github.com/starkware-libs/sequencer/blob/1e9fb7a3c3aca31105a997a0f41e9928db913bc8/crates/starknet_transaction_prover/resources/proof_facts_10_transfers.json#L1-L34
[record]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/spec/HairyCairoSpec/Sierra/Libfuncs/Segments.lean#L94-L101
[record96]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/spec/HairyCairoSpec/Sierra/Libfuncs/Limbs.lean#L55-L62
[field]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/spec/HairyCairoSpec/Refine/Recorded.lean#L41-L42
[solid]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/checker/HairyCairoChecker/Starknet/Witness.lean#L22-L28
[contract]: https://github.com/teddyjfpender/hairy-cairo/blob/62a123441721ffbfc561b3c1aab5e141f04c68ad/spec/HairyCairoSpec/Sierra/Libfuncs/Segments.lean#L110-L113
