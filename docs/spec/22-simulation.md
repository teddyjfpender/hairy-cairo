# 22 Simulation library

The library in [`spec/HairyCairoSpec/Simulation/`](../../spec/HairyCairoSpec/Simulation/) turns
local matching facts about one pass into `Preserves` from the
[source contract](17-source-assurance.md) for a whole program. The core knows nothing about Cairo.
CASM, Sierra and placed Lowered code are instances.

**Status.** The transition systems, both directions, composition, the instances, the theorem from
local checks to whole programs, and the controls are proved. One real pass, Lowered blocks to
Sierra, has been validated through the library on the Cairo 2.22.0 corpus (section 22.9). The
witness envelope is defined and checked in Lean. No parser reads it, and neither the Haskell nor the
Rust compiler emits it. The existing validators are unchanged and still decide every receipt. No
receipt depends on the library, and it changes no release count.

This is unrelated to the test interpreter `HairyCairoChecker.Simulation`, which runs Sierra to
compare results.

## 22.1 Definitions

| Definition | Meaning |
| --- | --- |
| `Behaviour E R` | `List E × R`: the events in order and one outcome. This is the observation type. |
| `Lts` | Moves with events, final states with outcomes. A final state does not move. |
| `Completes`, `Stuck`, `Safe`, `Terminates` | A finished run. Neither final nor able to move. No stuck state reachable. No infinite run. |
| `Determinate` | At most one move, with its events, and at most one outcome per state. |
| `Machine` | A language level: `accepts` and `honest` predicates on the prover's `Choice`, start states, and one `Lts` per program, input and choice. |
| `Machine.semantics` | The induced `Source.Semantics`. |

`possible` ranges over every accepted choice. `honest … none` holds if an honest choice cannot
start, can reach a stuck state, or can run for ever. `Machine.fails_iff` proves that `Failure` lists
exactly these three cases, and `failures_differ` has one program for each. They are one observation
in `Source.Semantics`, so `Preserves` does not say which of them was excluded.

| Case | Treatment |
| --- | --- |
| Return, panic with data, out of gas, refused entry | Different values of `R`, chosen by the user of the library, which never maps one to another. |
| Stuck or ill-typed | `Stuck`. Never an outcome. |
| Honest divergence | `honest … none`. |
| Run of a dishonest prover that is stuck or does not finish | Not an accepted run, so not an observation. |
| Contents of memory at the Sierra and Lowered levels | Not observable. Events and outcomes see the cells of values, so an array is its two pointers. See 22.5. |

## 22.2 Evidence for a pass

`Matches driver follower rel lt` follows a finished run of the driver from cut point to cut point.
At each one the follower emits the same events and either the driver's remaining run is shorter or
the index is smaller in `lt`. `Matches.transfer` concludes that the follower has a finished run with
the same behaviour. It needs `lt` to be well founded and uses no determinism.

| Goal | Evidence | Further premises |
| --- | --- | --- |
| `realize` | `Realization`, a measured forward matching from an honest source run, with a target choice constructed by the proof | The order is well founded. The source is `Settled`. |
| `safe` | The field `Realization.settles` | None. Prove the field by `settles_of_determinate` or `settle_of_progress`. |
| `reflect`, target driven | `Reflection`, a matching that follows any accepted target run | The order is well founded. The source is `Defined`. |
| `reflect`, source driven | `Coverage`, a forward matching for every accepted choice that finishes | The same, and the target is `Determinate` for every accepted choice. |

`preserves` combines these into `Preserves`. `Settled` says that accepted source choices show no
more than honest ones. It is immediate for a level without an adversary
(`settled_of_closed`). Otherwise it is a conclusion of the previous pass (`settled_of_preserves`).
Sierra is an adversarial level, because its heap is the prover's memory.

`Realization.comp` and `Reflection.comp` compose evidence. Whole passes compose by the existing
`Preserves.trans`.

## 22.3 Forward simulation and determinism

[Issue #46](https://github.com/teddyjfpender/hairy-cairo/issues/46) section 3 proposes “forward
simulation plus target determinism gives backward simulation” as the default pattern. In CompCert
this is `forward_to_backward_simulation`, whose hypotheses are a forward simulation, a receptive
source and a determinate target
([Smallstep](https://compcert.org/doc/html/compcert.common.Smallstep.html), opened for this
chapter). For Cairo the pattern needs three corrections.

1. **Determinism holds for one memory at a time.** `Casm.Step.det` fixes the memory, and the memory
   is chosen by the prover. A forward simulation usually constructs the honest memory. Determinism
   then says that this memory gives one result. It says nothing about another accepted memory.
   `Coverage` therefore has to relate every accepted choice that finishes to a source run.
   `honest_evidence_insufficient` shows the pattern without this premise accepting a compiler that
   forgot a hint check.
2. **Some levels are not deterministic.** `array_new` allows any address. `sierra_not_determinate`
   proves this for the actual relation. There, use `Reflection` for the adversarial direction and
   `settle_of_progress` for honest progress.
3. **The VM does not stop by itself.** A Cairo program commonly halts by jumping to itself, so a
   finished state can still step. `casm` cuts the run at the states that `final` accepts.

`Reflection` is the more general route. `Coverage` helps when a source-driven proof already exists.
In it the pass may assume that the target run finishes, which is what supplies the emitted checks.

## 22.4 Choices made during a run

`Machine.guided` moves every internal choice into the prover's choice, as a function from time and
state to the next move. The guided machine is deterministic for each choice
(`guided_determinate`). `guided_semantics` proves that its semantics is **equal** to the original.
Results, stuck states and divergence are all kept.

## 22.5 What an instance must justify

The library cannot check these points. Review them for each `Machine`.

- **`accepts` states what the verifier enforces, and no more.** If only honest hints are accepted, a
  missing check becomes invisible: `narrowed_accepts_passes` proves `Preserves` for the broken
  compiler of `unchecked_refuted`. List each conjunct, such as the loaded program, total memory,
  bounds on `ap` and the range-check contract, as an assumption in
  [chapter 2](02-trust-base.md). The library itself adds no assumption.
- **`honest` lists every choice the reference runner can make.** This is an honest-only premise. If
  it is too narrow, a stuck honest run is overlooked.
- **Runs are not confined to a region.** A run that leaves a narrower region never finishes there and
  disappears from claims about accepted runs (`narrow_region_hides`). `casmMachine` therefore has no
  such parameter. `casm_contained` recovers a confined run from a proof that runs stay inside.
- **Host responses belong to the input.** A response left as a prover choice makes preservation of
  any deterministic source impossible (`free_response`).
- **`final`, `emit` and `decode` are definitions, not theorems.** They need differential tests. A
  Sierra reply that `decode` does not accept is stuck.
- **Array contents are not observed.** The Sierra relation of `array_append` returns the new pointers
  and says nothing about the cell it writes. In `any_data`, a program appends 7 and an observer reads
  the cell: every value is an honest outcome, and an honest run can also be stuck. Such an observer
  would give no useful claim, so `sierraMachine`, `loweredMachine` and `Events` do not pass the heap
  to `emit` or `decode`. Claims about these levels do not cover panic data, `Array` or `Span`
  contents, or event and storage payloads held in memory. Covering them needs a stronger relation
  for the array operations.
- **Inputs must be realizable.** With a bound on `ap` in `honest`, a program needing unbounded steps
  over the input domain has no honest run for some inputs, and `realize` is false. Bound the inputs
  or meter the program.

Fields and predicates marked HONEST ONLY in the source hold for reference-prover runs only.

The library does not express infinite behaviour as an observation, bounds such as “at most this
much gas”, results that may legally vary between runs, or linking of separately compiled programs.
These belong to the end-to-end statement.

### Other definitions of the same levels

[Chapter 21](21-target-progress.md) and [chapter 19](19-end-to-end.md) define Sierra and CASM too. Theorems
in [`Target/Levels`](../../spec/HairyCairoSpec/Target/Levels.lean) connect them to this library.

| Definition there | Relation to this library |
| --- | --- |
| `Target.sierra` | **Equal** to a `sierraMachine` with all contexts, no events and the returned cells as result (`sierra_level`, from `sierraMachine_meaning`) |
| `Target.casm` | **Equal** to the machine `Abi.machine`, whose states contain the memory written so far (`casm_level`). An adversary fixes the memory. The honest prover writes it during the run. |
| `Target.casm`, accepted runs | The same as those of `casmMachine` (`fixed_possible`) |
| `Target.casm`, honest runs | `casmMachine` has the same answers (`fixed_honest`) but **no failures** (`fixed_never_fails`) |
| `Target.Failure.refused`: the run arrives and the verifier or the runner refuses it | A stuck state of `Abi.machine`. `Machine.Failure.refused` means that the run cannot start. |
| `EndToEnd/Forward.lean`: a check that a CASM body only runs forward and stays in its frame | Another subject. Its results could discharge the premise of `casm_contained`. |

**There is one honest side of CASM: the staged prover.** Use `casmMachine` for accepted runs. Do not use
it to claim that a prover never gets stuck: `fixed_hides` proves such a claim for a prover that does.
Section 21.11 has the full list.

## 22.6 From local checks to a whole program

A pass validates a pair of programs with a **witness**: a finite graph whose nodes are pairs of
program points. The pass writes two things, once for all programs.

- A `Checker`: a total function on both programs and the witness. It returns a list of refusals. The
  empty list means acceptance.
- A `Justification`: the meaning of an accepted witness, and a proof of the **local obligation** at
  each node.

`Justification.sound` then gives `Preserves` for every accepted triple.

```lean
theorem Justification.sound (ok : c.refusals p q w = []) (d : Defined S.semantics p)
    (settled : S.Settled p) (det : ∀ i v, S.honest p i v → (S.sys p i v).Determinate) :
    Preserves S.semantics T.semantics p q
```

**One direction is enough.** The local obligation follows the target, whose prover choice is
arbitrary. This gives `reflect`. Under honest choices the same obligation also gives safety and
termination. The honest run then finishes, `reflect` finds its behaviour in the source, and a source
with one behaviour per choice has no other. That is `realize`.

This is the mirror image of the pattern in 22.3. It uses determinism of the *source*, not of the
target, so it needs no second proof and no coverage argument. If the source may answer differently
under one choice, `det` is false and cannot be dropped (`determinacy_needed`). Then either move the
choice into the prover's choice (22.4) or prove the same kind of obligation with the source driving
(`Justification.Forward`).

`Justification.starts` asks for an honest target start only at inputs where every honest source
choice has one. A real program has no start for an invocation of a function it does not contain, so
the unconditional form could not be satisfied. `Defined` excludes those inputs.

### The local obligation

`Meaning.Local` concerns one node and one pair of related states. Either

- the target stands still, and the source moves along a listed edge or does nothing; or
- the target runs a **block**: it finishes, or it moves until it leaves an interior that the proof
  chooses. For each such run the source answers with the same events, along a listed edge, and the
  states are related at the node reached. If both choices are honest, no state of the block is stuck
  and the block has a bounded length.

The obligation never mentions the rest of the run, the depth of the stack or termination of the
program. A block that no accepted run can complete, because an assertion fails, needs no answer.

### Loops, calls, recursion and outcomes

| Feature | Treatment |
| --- | --- |
| Loop | A cycle in the graph. The relation at its head is the invariant. |
| A side that stands still | Its **rank** falls along the edge. There is one rank for each side. The target's makes `reflect` terminate. The source's excludes a target that runs for ever while the source waits. |
| Call | An edge that suspends the current activation at a resume node. The facts of the caller are kept in a ghost frame. |
| Return | An edge that resumes the activation below. Its target depends on the caller, so it names no node. Both sides have to move. |
| Recursion | A cycle through a call edge. `Chain` relates neighbouring frames only, so depth plays no role. |
| Panic, out of gas | Outcomes, which may be reached with frames still suspended. A panic that Cairo code returns to its caller is an ordinary return value. |

The frames exist only in the proof. The two programs may lay out their stacks differently, or one of
them may have none. Facts linking a frame to memory survive the call because memory is written once.

Inlining would use `jump` edges for the inlined call, since only one side has a frame there. This
follows from the definitions but has no example yet.

## 22.7 Witness format

A witness is untrusted. The checker reads both programs itself and believes nothing in the witness.
The envelope is the same for every pass. The payload `data` belongs to the pass. This is the shared
part of the format asked for by [issue #49](https://github.com/teddyjfpender/hairy-cairo/issues/49),
following the principles of [chapter 4](04-certificates.md).

| Field | Content | Checked |
| --- | --- | --- |
| `format` | `hc-cert/<stage>/v<N>` | Equal to the one the checker knows. |
| `entries` | Nodes at which an invocation may start | They exist. The pass checks that they are the entry points. |
| `nodes` | Array. A node's number is its position. | |
| `data` | The pass's description of related states | By the pass. |
| `edges` | Array, in the order of the branches of the source statement | The pass checks that all ways to leave are listed. |
| `source_rank`, `target_rank` | Natural numbers | Fall along edges on which that side does not move. |
| `control` | `{"jump":k}`, `{"call":{"resume":r,"to":k}}` or `"return"` | Nodes exist. |
| `source_moves`, `target_moves` | Whether that side moves | A true claim is checked by the pass. A false one needs a falling rank and is not allowed on a return. |

The encoding is canonical JSON as in chapter 4: keys sorted, no whitespace, no optional fields.
`Witness.render` is the reference encoder. The first node of `callWitness` is

```json
{"data":{"places":[[0,0]],"src":0,"tgt":0},"edges":[{"control":{"call":{"resume":1,"to":4}},"source_moves":true,"target_moves":true}],"source_rank":0,"target_rank":0}
```

A `#guard` in `ControlsProgram` fixes the bytes of the complete witness.

**Rules for producers.** The checker does not need these. They make two correct producers emit
identical bytes.

1. There is one node for each cut point that the stage defines, sorted by source point, then target
   point.
2. `entries` is sorted and has no duplicates.
3. A flag is true exactly when that side moves in the block.
4. A rank is the length of the longest path of edges on which that side does not move. Such a path is
   finite in any valid witness, so the rank is unique.

**No hashes.** The witness contains no digest of its inputs. The checker receives the programs as
separate files, as chapter 4 requires, and checks every claim against them. A stale witness is either
refused or happens to be valid for the programs at hand, which is harmless. Receipts bind the bytes.

**Refusals** name the node, the edge and the obligation.

| Id | Meaning |
| --- | --- |
| `OBL-SIM-FORMAT` | Unknown format or version |
| `OBL-SIM-ENTRY` | An entry node does not exist |
| `OBL-SIM-TARGET`, `OBL-SIM-RESUME` | An edge names a node that does not exist |
| `OBL-SIM-RANK-SOURCE`, `OBL-SIM-RANK-TARGET` | That side stands still and its rank does not fall |
| Defined by the pass | A failed check of the payload or of the programs |

### Draft payload for Sierra→CASM

This is a proposal for `hc-cert/sierra-casm/v2`. It has no Lean type, no checker and no producer, and
it may change when the first consumer is written. Cut points are the starts of Sierra statements.
`RefExpr` is the grammar of section 4.2.

| Field of `data` | Content | Item of issue #49 |
| --- | --- | --- |
| `statement`, `pc` | The two points | Statement boundaries |
| `variables` | `[variable, RefExpr]`, sorted. The type, and so the representation, comes from the Sierra program. | Matching relation |
| `ap` | `ap - fp`, or `"unknown"`. The change on a branch is a difference of two nodes. | Frame and layout |
| `locals` | Allocated `fp` slots, including those not yet written | Frame and layout |
| `range_check`, `gas`, `builtins` | The cell that holds each current counter | Resource accounting |
| `branches` | For each edge, the advance of each builtin and the gas cost | Resource accounting |
| `segments` | Allocation site, size, and the array descriptors that point into it | Memory |

Jump tables, calls and returns are in `edges`. A loop invariant is the payload at the loop head. A
grammar for further proposed invariants is not defined.

## 22.8 Controls

All are theorems in [`Controls`](../../spec/HairyCairoSpec/Simulation/Controls.lean),
[`ControlsCasm`](../../spec/HairyCairoSpec/Simulation/ControlsCasm.lean) or
[`ControlsProgram`](../../spec/HairyCairoSpec/Simulation/ControlsProgram.lean). Those for section
22.9 are listed there.

| Theorem | What it shows |
| --- | --- |
| `preserved`, `preserved_by_determinism`, `composed` | The same metered loop, for all inputs, budgets and hints, by both `reflect` routes and by composition |
| `all_outcomes` | Return, panic with data and out of gas are each reached |
| `unchecked_refuted`, `honest_evidence_insufficient` | Honest evidence and determinism together miss a forgotten check |
| `overchecked_refuted` | A check that refuses honest values is caught by `safe` |
| `narrowed_accepts_passes` | A wrong `accepts` hides the bug |
| `no_measure_realize`, `no_measure_reflect`, `no_measure_terminates` | Without the measure `Realization`, `Reflection` and the transfer of termination are each unsound |
| `no_determinism_reflect`, `no_determinism_settles` | Without determinism `Coverage` and `settles_of_determinate` are each unsound |
| `script_iff` and its instances | Wrong, dropped, repeated and reordered events are refuted, as is out of gas in place of panic |
| `empty_relation`, `empty_reflection`, `refusing_refuted` | Empty evidence and a verifier that accepts nothing do not pass |
| `missing_statement_stuck` | A Sierra program point without a statement is stuck |
| `ControlsCasm.preserved`, `free_honest`, `free_refuted` | On encoded instructions and the VM's `Step`: a checked constant is preserved for every accepted memory. An unchecked cell has a correct honest run and an accepted run returning 6. |

The program layer is exercised by two small languages, one checker and one justification for all their
programs (`Programs`, `ProgramCheck`). The source has variables, a call stack and metering. The target
has registers and hinted decrements, and keeps its frames in the prover's memory.

| Theorem | What it shows |
| --- | --- |
| `validated` | Every accepted witness gives `Preserves`, for all inputs, budgets and memories |
| `loop_preserved` | A loop with a zero-step edge on each side |
| `call_preserved` | One function called from two places |
| `rec_preserved`, `rec_outcomes` | Recursion of any depth. Honest target runs return through two suspended frames, panic inside a callee, and run out of gas inside a callee. |
| `flat_rank`, `flipped_moves`, `dangling`, `misdirected`, `incomplete`, `misplaced`, `stale` | Single changes of a witness are refused, with node, edge and obligation |
| `dropped_refused`, `skipping_refused`, `free_refused` | A target without an event, with a wrong return address, or that skips a payment is refused with **every** witness |
| `rank_needed` | A witness that only the rank check refuses, for a target that runs for ever |
| `idle_local` | Without the rank checks an idle graph would match any two systems |
| `determinacy_needed`, `forward_preserved` | A source with two answers: one direction is not enough, both are |

All these programs and languages were written for the controls. They show that the
definitions can be satisfied and that they discriminate. They are not evidence about the compiler.

## 22.9 Lowered blocks against Sierra

This section takes an existing result, `LirSierra.check` with `backward` and `backward_ill`
([ADR 0047](../adr/0047-placed-lir.md)), and derives it again through the library in two ways. The
existing validator still decides every receipt.

### The same claim

`Lowered` gives resolved Lowered code a step relation. `lowered_returns` and `lowered_ill` prove that
it agrees with the big-step relations `Returns` and `IllTyped`. `lowered_twin` relates it to Sierra
in lock step (`Twin`), and `placed_twin` applies that to every translation that `LirSierra.check`
accepts. `placed_returns` and `placed_ill` are the old theorems with their converses.

The new statement also covers stuck states, divergence, events and outcomes. For an accepted
translation, `Twin.same` makes all four agree without assuming that the source is defined. Here the
source takes the relation of each operation from the target's site.

It keeps the weakness of the original. The meaning of the Lowered program is read off the linear
stream that `replay` builds from the blocks. An error in `replay` that also occurs in the Sierra
program is therefore invisible to both proofs.

### A stronger claim

`Matching.Blocks` gives the blocks a meaning of their own: their own order, their own variable
names, and an explicit jump for every `goto`. The Sierra program is a second `Listing`, and
`listing_code` proves that its meaning is `strictMeaning`, the one used by the downstream kernel. An
untrusted witness in the format of 22.7 (`hc-cert/relocate/v1`) pairs statements and live variables.

```lean
theorem blocks_preserved (ok : Relocate.checker.refusals b.code (listing p) w = [])
    (table : b.decls = declarationsOf p) (readable : legal p) (quiet : …)
    (d : Defined (blockMachine (sitesOf p md) …).semantics b)
    (settled : (blockMachine (sitesOf p md) …).Settled b) :
    Preserves (blockMachine (sitesOf p md) …).semantics (target legal md …).semantics b p
```

It holds for all metadata, invocations, arguments and prover contexts, at any call depth. `quiet`
says that `jump` and `branch_align` show no event. The block order, slot numbers, fallthrough and
alignment chosen by `replay` are no longer trusted.

**What an operation does is part of the claim.** `Declarations.operation` finds the relation from the
declaration that the block names and from the metadata of its site. It does not look at any
statement of the Sierra program. `operation_meaning` proves that this is what `strictMeaning` gives
at a statement with the same declaration. If the Sierra program subtracts where the blocks add, the
claim is false (`miscompiled_wrong`). An earlier version of this section took the relation from the
target's site. That version could not see such an error, although the checker refused it.

Both sides still share the following. An error here is not detected.

- `declarations` and `body`, which read the declarations and blocks from JSON. A block operation is
  matched to a Sierra declaration by its name and arguments, so there is one table (`table`).
- The metadata of a site: gas amounts, and whether a word split hands its guarantee to a caller
  (`Sites.exported`). Both are given per statement address, and the second is computed from the
  Sierra program. It affects `u128_to_u32_guarantees` only, at 4 sites of one corpus program,
  `blake_guarantees`.
- `function_call`, `coupon_call` and `dummy_function_call`, which have the same meaning in
  `strictMeaning`. The checker does not tell them apart.

### Without premises on the source

`Defined` and `Settled` are derived, in [`Accepted`](../../checker/HairyCairoChecker/Matching/Accepted.lean).

1. The semantic gate, or one successful `Automatic.evaluate` per function, shows that every path
   from typed arguments finishes with one result (`resolved_of_accepted`, `resolved_of_evaluate`).
2. So the Sierra program is `Defined` (`target_defined`). It is `Settled` if no events are shown
   (`target_settled`) or if every accepted context is also an honest one.
3. An accepted witness carries both back to the blocks (`defined_back`, `settled_back`).

`covered_blocks` and `covered_placed` are the results without these premises. `certify` runs the
gate and the witness check on one program, and `Certified.preserves` is the claim for all typed calls.
Its remaining premises concern the chosen level: honest contexts exist, `decode` is total, `quiet`,
and the condition in step 2.

[`ControlsCompiled`](../../checker/HairyCairoChecker/Matching/ControlsCompiled.lean) does this in the
kernel for one compiled program with a branch and two calls. `preserved` has no premise.

### Comparison

| | `LirSierra` | Library, same claim | Library, blocks |
| --- | --- | --- | --- |
| Finished runs, ill-typed runs | Target to source. `Core.Lir` also has the converse | Both directions | Both directions |
| Stuck runs, divergence, events, outcomes | Not stated | Equal | Preserved |
| Premises on the source | None | None for `Twin.same` | `Defined` and `Settled`, or that the semantic gate accepts the Sierra program |
| Linearisation and slot numbering | Trusted as the definition of the source | The same | Checked |
| Typing, linearity, stack placement, tracking of `ap` | Checked | By `LirSierra.check` | No claim |
| Simulation proof | 242 lines in `Core/Lir` | 694 lines in `Lockstep` and `Lowered` | 833 lines in `Relocate` and `RelocateSound`, 392 in `Blocks`, 123 in `Operations`, 203 in `Accepted` |

The library does not make this proof shorter. Most of the first derivation is the step relation and
its agreement with the big-step one. The second has no big-step counterpart to compare with, and its
checker is not specific to this pass: it applies to any pass between two listings that keeps the
operations, moves them, renames variables and changes silent jumps.

`blocks_preserved` is not a replacement for `LirSierra.check`. It says nothing about stack placement,
and most corpus programs are not certified yet (see below).

### On compiled programs

[`check_matching.py`](../../tools/check_matching.py) compiles programs with the native compiler,
produces witnesses with an untrusted producer and checks them.

| Cairo 2.22.0 corpus, both gas modes | |
| --- | --- |
| Program and mode pairs | 201. `boxed_enum_gas` does not compile without gas. |
| Accepted by both checkers | 201 |
| Block statements, nodes, live pairs | 49,970, 50,683, 263,063 |
| Nodes at which one side stands still; calls | 5,424; 1,824 |
| Certified by `certify`, without gas | 34 of 100. The semantic gate refuses the other 66. |

For the 34 the claim holds without premises on the source. For the others, and for all 101 metered
programs, it is conditional on `Defined` and `Settled`. The gate was not run on metered programs,
because the script does not supply gas metadata.

Each accepted pair is then forged, one change at a time: 17 changes of the witness and 9 of the
target, where the program has the feature concerned. A target forgery changes the `Listing` made
from the Sierra program after parsing. It tests the checker, not the reader. Every one is refused,
with an expected obligation.

The program forgeries of `check_lir.py` give 157 further cases on the focused programs, all refused
by `LirSierra.check`. For these a new witness is produced from the forged blocks.

| Result | Cases |
| --- | --- |
| Refused by the witness checker | 100 |
| Refused by the shared reader | 23 |
| The producer finds no witness. This shows nothing about the checker. | 12 |
| Accepted | 22 (11 forgeries in two modes) |

The accepted ones change the blocks and the Sierra program in the same way, so one is still a
translation of the other. They break typing, linearity or stack placement in both. The script lists
them by name and fails if the list changes.

**On to CASM.** `Covered.blocks` in [`Target/Pass`](../../checker/HairyCairoChecker/Target/Pass.lean) discharges
`Defined` from the typing gate of chapter 21, with the gas amounts of the cost table, so metered builds
are included. `--suite chain` checks which programs then have one claim from these blocks to accepted
runs of the machine (section 21.12). `Covers` asks for an answer at every input. Programs with gas withdrawals in a
loop or a recursion have one if the [book of all functions](automatic-typing.md#loops-and-recursive-functions)
types them. The eight of the corpus that the metered gates accept, and `amm_swap`, then have `SoundOnly`.

### Controls

In [`ControlsRelocate`](../../spec/HairyCairoSpec/Simulation/ControlsRelocate.lean), a recursive
function that allocates and shows an event at each level:

| Theorem | What it shows |
| --- | --- |
| `preserved`, `shows_levels` | All premises of `relocated` hold together, and the events are not empty |
| `witness_refused` | Five single changes of the witness and their obligations |
| `spinning_refused` | An alignment that jumps to itself is refused by the rank check alone, and is not preserved |
| `echoing_wrong`, `echoing_refused` | A call to the wrong statement is not preserved, and is refused with every witness |
| `lowered_same` | The premises of `lowered_twin` can be met |
| `slicing_wrong`, `slicing_refused` | The same for a wrong operation at the right place |
| `preserved_back` | The premises of `relocated_back` can be met |
| `any_data` | An observer of array contents accepts every value |

In `ControlsCompiled`, on the output of the native compiler:

| Theorem | What it shows |
| --- | --- |
| `preserved` | Blocks to Sierra for all felt arguments of both functions, with subtractions shown as events |
| `miscompiled_wrong` | With one `felt252_add` replaced by `felt252_sub`, `Preserves` is false |
| `miscompiled_refused` | That program is refused with `OBL-MOVE-OPERATION`, and with every witness |

The script compiles the same source again and fails if the result differs from the Lean terms.

### What the library cannot express yet

- **Optimizer passes.** `Relocate` keeps every operation. Removing, merging or reordering operations
  needs another checker. The loop optimizer has not been attempted.
- **Costs that may improve.** A pass that lowers gas changes the relation of `withdraw_gas`. There
  is no notion of “at most this much”.
- **Changed addresses.** Both sides allocate at the same addresses in the same heap. A pass that
  changes allocation needs a relation between two heaps, which `Machine` allows but no pass uses.
- **Defined sources.** `Defined` is derived only for programs that the semantic gate accepts. For
  others it needs an all-path proof, as in `sierra_settles`.
- **Array contents.** See 22.5.
- **Sierra to CASM.** The payload in 22.7 is still a draft.

```sh
make lean
make audit-axioms
cd checker && lake build HairyCairoChecker.Matching.ControlsCompiled && cd ..
python3 -I tools/check_matching.py --hs <hc-hs> --suite corpus
```

`make lean` checks all theorems and controls. `make check` runs the script only with
`--suite chain`, as part of `make test-target`. The other suites are not part of it.
