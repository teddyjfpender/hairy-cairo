# 23 The two machine models

This repository has a model of the Cairo machine, `Casm.Step`, and compares runs with a second one,
[cairo-vm-lean](https://github.com/starknet-innovation/cairo-vm-lean/tree/3872c12d1f53dc989317445f3b208240f1d177c3)
at commit `3872c12d`. Its repository is not public. This chapter maps one onto the other, gives a Lean witness for each
difference, and says which model should be the target. It also covers `Air.Step`, our model over field
elements ([19.7](19-end-to-end.md)).

**Status.** Proved, in one direction: every step of cairo-vm-lean is a step of `Casm.Step`, and every successful
`Dispatch.runProgram` in execution mode is a run of `Casm.Step` with the same number of steps
([23.5](#235-steps-and-runs)). Only `fp` can differ, after a `ret` from the first frame. The other direction is false, and 23.3 gives a witness for each reason found.
The published CPU relation, the decoders, the packed arithmetic and the Blake2s compression are compared
separately. For Blake2s and packed arithmetic, an accepted S-two row is a step of `Air.Step`, under the premises in
[23.6](#236-airstepext-and-the-s-two-rows). No release count, receipt or trust policy uses this chapter.

## 23.1 One Lean build

| | This repository | cairo-vm-lean |
| --- | --- | --- |
| Lean | 4.37.1 | 4.23.0-rc2 |
| Dependencies | none | Mathlib, and `formal-proofs` at `d0dd8279` |

Neither project can import the other's compiled files. The main build must stay free of Mathlib
([ADR 0005](../adr/0005-lean-core-only-trusted-base.md)). But our machine model is small, and its sources
also compile with the older Lean. So

```sh
make test-vm-agreement HC_CAIRO_VM_LEAN="$HOME/code/starknet/cairo-vm-lean"
```

compiles, with the toolchain of cairo-vm-lean and in a temporary directory:

1. the 90 modules of cairo-vm-lean that are needed, after comparing their SHA-256 digest with a pinned one,
2. nine **unchanged** modules of `spec/`: `Felt`, seven of `Casm`, and `Air.Step`,
3. the **unchanged** [bridge](../../tools/cairo_vm_lean.lean) of [`make test-cairo-vm-lean`](cairo-vm-lean.md),
4. the proofs in [tools/vm_agreement](../../tools/vm_agreement), and an axiom audit of them.

Both models are compiled from their own files. The proofs refer to cairo-vm-lean by import and contain no copy
of its definitions. A witness about given cells runs its step on every store with those cells.

Twenty-three wrong versions of our definitions must then break a proof of the comparison and nothing before it. The
checkout is only read. It needs its dependencies built ([setup](cairo-vm-lean.md#reproduce)).

Limits:

- The theorems are checked by Lean 4.23.0-rc2. That the same source text means the same in Lean 4.37.1 is an
  assumption. The definitions use only arithmetic, lists, vectors and inductive types of the core library.
- Mathlib and `formal-proofs` are used as built in the checkout. The script checks their commits, not their
  compiled files.
- `make check` does not run this target, because it needs the external checkout. A change to `Casm` or
  `Air.Step` can break it unnoticed until someone runs it.

## 23.2 What agrees

| Theorem | Content |
| --- | --- |
| `next_iff` ([Published](../../tools/vm_agreement/VMAgreement/Published.lean)) | The clause `Air.Step.cpu` is exactly `NextState` of `formal-proofs`, over the Cairo field and for every field memory. The hand-written copy needs no comparison by eye any more. |
| `decode_iff` ([Words](../../tools/vm_agreement/VMAgreement/Words.lean)) | For every number, `decodeInstruction` returns `i` exactly if `Casm.decode` returns the same instruction and it is `Strict` (23.3). |
| `step_flat`, `step_iff` ([Steps](../../tools/vm_agreement/VMAgreement/Steps.lean)) | Every step of the dispatcher of cairo-vm-lean is a step of `Casm`, for all instructions (23.5). |
| `reaches_flat`, `runner_flat` ([Runs](../../tools/vm_agreement/VMAgreement/Runs.lean)) | The same for runs, with hints and builtin deduction, and for `Dispatch.runProgram` in execution mode (23.5). |
| `execute_flat`, `range_flat` ([Bridge](../../tools/vm_agreement/VMAgreement/Bridge.lean)) | The same for the runs that the repository bridge accepts (23.5). |
| `packed_iff` ([Packed](../../tools/vm_agreement/VMAgreement/Packed.lean)) | On field elements, `Packed.Holds` and the QM31 equation of cairo-vm-lean are equivalent, for addition and multiplication. |
| `compress_eq` ([Blake](../../tools/vm_agreement/VMAgreement/Blake.lean)) | The two compression functions are equal on all inputs. |
| `packed_check`, `blake_check` ([Rows](../../tools/vm_agreement/VMAgreement/Rows.lean)) | An accepted S-two row for an opcode extension is a step of `Air.Step`, under premises (23.6). |
| `window_of_checked` ([Boundary](../../tools/vm_agreement/VMAgreement/Boundary.lean)) | A range-check segment that cairo-vm-lean accepts satisfies the cell bound of `RangeRule`, at any placement. |
| `agreed` ([Differences](../../tools/vm_agreement/VMAgreement/Differences.lean)) | One example step on an address, with the same registers in both. It is the control for the witnesses. |

`packed_iff` and `compress_eq` matter for `Air.Step.ext`. It takes both functions from `Casm`, so the main
build cannot find an error in them. Now a separately written definition confirms them, and the proofs about the
S-two rows use both theorems.

## 23.3 Clause by clause

A flat address is the start of a segment plus an offset (`loc`). An address stored in a cell becomes that
number (`val`). The witnesses are in `VMAgreement.Differences` unless another module is named.

Most of them have the form `OnlyCasm`: on the same cells, `Casm.Step` has a step and cairo-vm-lean has none,
**whatever its unassigned cells hold**. This includes cells filled by a hint or by deduction. The theorem
also shows that a store with these cells exists. Segments start at 1, 11 and 21, as the relocation of
cairo-vm-lean would place segments of ten cells.

### Instructions

| Clause | `Casm.Step` | cairo-vm-lean | Witness |
| --- | --- | --- | --- |
| `call` | Any offsets and registers | Only `[ap]` and `[ap + 1]` | `loose_call` |
| `ret` | Any operands, any jump | Only `jmp abs [fp - 1]` with the new `fp` from `[fp - 2]` | `loose_ret` |
| Flags of Blake2s and packed words | Checked by the step | Checked by the decoder | `strict_of_step`: no step differs |
| Extensions | Always available | Off in the default profile | `no_extensions` |
| Immediate | `[pc + off2]` for every `off2` | `off2` must be 1 | `immediate_offset` |

All other words decode alike, and both reject numbers from `2^128` and unknown extensions (`decode_iff`).

### Registers

| Clause | `Casm.Step` | cairo-vm-lean | Witness |
| --- | --- | --- | --- |
| Form | Three natural numbers | `pc` is an address, `ap` and `fp` are offsets in segment 1 | `regs` is the map |
| Width | Unbounded | Below `2^64` | `wide_ap` |
| `fp` after `ret` | The whole saved value | **Only its offset**, read in segment 1 again | `foreign_frame`, `number_frame` |

The last row is the only place we found where both have a step and the results differ. It is not an exotic case. The entry
frame of a run in execution mode saves an address in a separate segment (`Boundary.entry_frame_foreign`), so the
last `ret` of **every** such run is one. `Boundary.retRun` runs a program that is a single `ret`. The
refinement in cairo-vm-lean has the premise `FramesAt` for this reason. After the last step nobody reads
`fp`, and `runner_flat` treats that step separately. No other `ret` of such a run can differ (23.5).

### Values

| Clause | `Casm.Step` | cairo-vm-lean | Witness |
| --- | --- | --- | --- |
| Cell | Field element | Field element or address | `val` is the map |
| `[[x] + k]` | Any `x` | `x` must be an address | `felt_pointer` |
| Absolute jump | To any value | To an address | `felt_jump` |
| Relative jump, `ap +=` | By any value | By a number | `pointer_offset`, `pointer_branch`, `pointer_advance` |
| Sum | Of any two values | Not of two addresses | `pointer_sum` |
| Product | Of any two values | Of numbers | `pointer_product` |
| Comparison | Of field elements | Of typed values | `equal_number`, `equal_end` |
| Saved words of a `call` | Compared as numbers | Compared as addresses | `call_numbers` |
| Packed operands | Any packed element | Not an address | `Packed.packed_address` |
| Blake2s operands | Any three numbers | Three addresses | `Boundary.blake_address` |

`equal_end` compares the end of one segment with the start of the next. They are different addresses that
relocation maps to the same number.

### Memory

| Clause | `Casm.Step` | cairo-vm-lean | Witness |
| --- | --- | --- | --- |
| Shape | One partial function on numbers | Finite store of segments, also temporary ones with negative numbers | `loc` and `Covers` are the map |
| Time | Fixed. It is the memory at the end. | Grows. A cell is written once. | `final_memory` |
| Unwritten operand | No step | Deduced and written, if it can be | `#guard` on `deduced` |
| Cells outside the run | `Accepts` asks for a value everywhere | Holes remain | `Covers` leaves them free |
| Position | `Placement.Legal`, any gaps | Segments without gaps from address 1 (`Layout.fromSizes`) | `layout` |

The rule for comparison follows: take the memory at the **end** of the run of cairo-vm-lean, and any flat memory
that `Covers` it. Both models read all three operand cells, also those that the instruction ignores.

### Builtins

| Builtin | This repository | cairo-vm-lean |
| --- | --- | --- |
| Range check | `RangeRule`, `V1.RcAir`: cells between two pointers | Every used cell of the segment, and the stop pointer |
| Range check 96, add and mul mod, bitwise | `Trust.AirContract`, opt-in | Checked on the store |
| Pedersen, Poseidon, EC op | `Trust.AirContract`, for an **unknown fixed function** | Checked, with the concrete function |
| Segment arena | `Trust.ArenaFresh`, opt-in | Checked, with its own allocator |
| Output, ECDSA, Keccak | None | Checked |

`Boundary.builtins` lists the names there. The arena is not in that list. Two witnesses show that the range
rules are not equivalent: an address in the segment is a small number once it is flat
(`Boundary.address_in_range`), and a hole has no value to check (`Boundary.hole_in_range`). Neither rule is
part of a step. A builtin check runs on the final memory in both projects. The other rows of this table are read
from the sources. We have no theorem that compares the remaining rules.

### Hints

`Casm.Step` has no hints. A hint can only choose cells, and the claims hold for every memory. cairo-vm-lean has
`WithHints`, where an arbitrary list of writes comes before a step. `Boundary.hint_free` shows that this
is an ordinary step from a larger memory, so nothing is lost when the final memory is used. Neither model
covers what a hint does outside memory.

### Start and end of a run

| Clause | `EndToEnd.direct` | `Runner.Plan`, execution mode | Witness |
| --- | --- | --- | --- |
| Entry stack | Arguments, saved `fp`, return address | A pointer for each builtin, saved `fp`, return address | `Boundary.entry_stack` |
| Arguments | Any words | **None** | `Boundary.no_arguments` |
| Start | Any function of the entry table | `main` | `Boundary.entry_stack` |
| Stop | First arrival at the return address | First arrival at the end address | No difference found, by reading `Reaches` and `Accepts` |
| Afterwards | `RangeRule` and the reader of the results | Image, stop pointers and all builtins | See above |

Because of the second row, no run of the runner there is a call of a function with arguments as in our claims. A
comparison of runs must either start `Reaches` in a state of our own or put a caller in front, as the
[range-check test](cairo-vm-lean.md#range-check-builtin) does.

## 23.4 Which model should be the target

**Recommendation: the published field relation `NextState` of `formal-proofs`, not either of the two
machines.** This departs from the original plan, in which our model would refine cairo-vm-lean.

- *It allows more steps.* A claim must hold for every trace that a prover can produce, so the target must
  not miss any. Every `Casm.Step` of the original instruction set is a step of `NextState`
  (`Air.Step.of_casm`), and so is every `OnlyCasm` witness. cairo-vm-lean refuses them, for example because a
  number is used as an address. In flat memory nothing marks a cell as an address. A claim about the runs of
  cairo-vm-lean alone would be weaker than the one we have.
- *It is closest to constraints.* `trace_sound` in `formal-proofs` derives a run of `NextState` from the
  constraints of the S-two components and their lookups. That theorem is not checked in this build.
- *It is not needed for the runs of cairo-vm-lean.* In execution mode they are runs of `Casm.Step` already (23.5), so what we prove
  about all runs of `Casm.Step` holds for them.
- *Both machines already lead to it.* cairo-vm-lean proves that its assigned-operand and deduced steps
  satisfy `NextState` (`Refinement.Base`), given `FramesAt`. Our `Air.Step.cpu` is now the same relation
  (`next_iff`). From there `Air/Bridge` and `Air/Code` lead to `Casm.Step` for checked code, inside the
  main build.
- *It costs nothing in the checker.* The main build keeps its small definitions and no Mathlib. The
  optional build shows that they are the published ones.

The roles are then:

| Model | Role |
| --- | --- |
| `NextState`, equal to `Air.Step.cpu` | What a prover may do. The premise of claims (`FieldCorrect`). |
| `Casm.Step` | Internal. The checker proves programs against it. For checked code it is derived and not a separate trust point. |
| cairo-vm-lean | What an honest runner does. Its successful runs in execution mode give runs of `Casm.Step` (`runner_flat`), and it is the separately written definition of decoding, Blake2s, packed arithmetic and the builtins. |

What this does not settle:

- `NextState` has no Blake2s and no packed arithmetic. `Air.Step.ext` and `Air.Step.wide` are our own model for
  them. 23.6 connects them to the S-two rows and lists what is still assumed.
- `NextState` says nothing about builtins.
- No verifier or deployed constraint system is covered here.

## 23.5 Steps and runs

The relocation is explicit. A placement `β` gives every segment its first flat address, and `Covers β m mem` says
that the flat memory `mem` holds every assigned cell of the store `m`. Other cells of `mem` are arbitrary.

**One step** (`step_flat`). Let cairo-vm-lean step from `s` to `t`, by any instruction of its dispatcher and with
deduced operands. Let `mem` cover the store **after** the step. Then `Casm.Step mem` leads from the flat registers
of `s` to the flat `pc` and `ap` of `t`. The flat `fp` is that of `t`, except after a `ret`, where it is the whole
saved value. If this value is an address in segment 1 (`Returns`), all three registers agree, and `step_iff` says
that `Casm.Step` has this successor and no other.

**Runs** (`reaches_flat`). A run of `n` steps up to an end address gives a `Casm.Run` of `n` steps on every flat
memory that covers its last store. This holds for the plain rules and with hints and builtin deduction (`Follows`).
No condition is needed on the frames inside the run. A `call` checks that it saves an address in segment 1, memory
is written once, and `ret` reads that cell again. So only a `ret` from the *first* frame can leave segment 1. The
premise is that this frame returns to the end address, and then this `ret` is the last step. `first_arrival` adds
that the flat run is not at the end address earlier.

**The runner** (`runner_flat`). In execution mode the premise on the first frame always holds. So *every* successful
`Dispatch.runProgram` in this mode is a run of `Casm.Step`, on every flat memory that covers the final store.
`FlatRun` states the result: this memory holds the program and the entry stack, and the run goes from the state that
the runner prepares to its end address, with the same final `ap`. The last `fp` is the one of cairo-vm-lean, or the
base of the empty segment to which the first frame returns.

**The bridge** (`Bridge.execute_flat`, `Bridge.range_flat`). `make test-cairo-vm-lean` does not call `runProgram`. It has
its own loop over `Deduction.step`, without hints except for one cell in the range-check runs. `plan_flat` gives
`FlatRun` for any such loop, and the two theorems apply it to the unchanged file. They cover the runs that pass the
end checkpoint, so not those with a wrong range-check branch. They say nothing about its JSON output.

**The relocation of cairo-vm-lean** (`bases_fits`, `flatten_covers`, `value_eq`, `runner_layout`). Every `Layout`
gives a legal placement, and its relocated memory covers the store if each cell is inside its segment. The
executable check `memoryFits` decides this, and is the premise of `runner_layout` about the layout. That theorem has all
conclusions of `runner_flat`, on the relocated memory. `Conditions.callRun` runs a program with a `call` and passes the
check, so the premises can hold.

Each premise is needed. The counterexamples are in
[Conditions](../../tools/vm_agreement/VMAgreement/Conditions.lean), and in each the other premises hold.

| Premise | Without it | Witness |
| --- | --- | --- |
| Segments start above 0 (`Fits.positive`) | An address becomes the number 0, and a conditional jump goes the other way | `zero_start` |
| A segment of `2^64` cells ends below `PRIME` (`Fits.small`) | A stored address wraps, and a jump goes elsewhere | `wrapped_address` |
| `mem` covers the store | Overlapping segments have no common flat memory | `overlap` |
| It covers the store *after* the step | `Casm.Step` has no step before the cell is written | `Differences.final_memory` |
| `Returns`, for equal `fp` | `fp` differs | `foreign_return`, `Differences.number_frame` |
| The first frame returns to the end address | Two steps after the foreign `ret`, `pc` differs | `wrong_return` |
| No other cell has the flat end address (`first_arrival`) | An empty end segment shares its address with code | `early_arrival` |
| Cells are inside their segments (`flatten_covers`) | The relocated memory loses a cell | `short_layout` |

`Fits.small` is stronger than necessary. It suffices that the addresses of the run are below `PRIME`. Every layout
satisfies it.

What is missing:

- **The converse.** When does a `Casm.Step` have a counterpart in cairo-vm-lean? 23.3 shows for each typing rule
  that some condition is needed. There is no theorem that the listed ones are enough.
- **Canonical proof mode.** `runner_flat` and the bridge theorems are for execution mode. `reaches_flat` also covers other entry states, if
  their first frame returns to the end address.
- **Temporary segments.** A run that still has cells there is covered by `reaches_flat` at any placement, but not by
  `runner_layout`. That relocation rules of cairo-vm-lean preserve a run is not proved.
- **Claims with arguments.** The runner passes none (23.3), so `runner_flat` does not yield an instance of
  `EndToEnd.direct` by itself.
- **Builtins.** These theorems say nothing about the builtin rules at the end of a run. See the table in 23.3.

## 23.6 `Air.Step.ext` and the S-two rows

A claim is unsound if a prover can make a step that `Air.Step` lacks. So the question for the opcode extensions is
whether an accepted row of the S-two components for Blake2s and packed arithmetic is always such a step.
[Rows](../../tools/vm_agreement/VMAgreement/Rows.lean) proves that it is, under the premises below. The row
constraints come from cairo-vm-lean.

| Theorem | Content |
| --- | --- |
| `packed_check` | Raw columns that satisfy the packed component, with their lookups resolved, are a step of `Air.Step`. |
| `blake_check` | The same for both Blake2s instructions, **given** ten linked and correct rounds and the output words. |
| `packed_committed`, `blake_committed` | The same for tables of the committed shape, with registers read as `formal-proofs` reads them. The premise about addresses is then proved (`table_dom`). |
| `Cases.good_step`, `block_step`, `final_step` | The premises of `packed_check` and `blake_check` hold together, on concrete rows for a packed addition and both Blake2s instructions. |
| `Cases.mul_step`, `block_committed`, `final_committed` ([CommittedCases](../../tools/vm_agreement/VMAgreement/CommittedCases.lean)) | The same for `packed_committed` and `blake_committed`, on a packed multiplication and both Blake2s instructions. The registers are below `2^29`, so `Step.wide` does not apply. |
| `Cases.wrong_product` | The multiplication row with one wrong coordinate, in the columns and in memory, fails exactly one constraint. |
| `Cases.wrapped_row`, `wrapped_not_ext` | An accepted row that the clause `ext` does not allow |

The example tables are made for their rows. Those of the committed shape have one component for addresses and two
for values, but a multiplicity only says that a table row is in use. They are not tables of a real proof, and no
lookup balance is shown for them. The Blake2s examples have zero input words.

**What was wrong.** S-two computes `base + offset` modulo `2^31 - 1`, and `ext` in the Cairo field. Take
`fp = 2^31 - 6` and offset 105. The row reads cell 100. `ext` reads cell `2^31 + 99`, which no S-two memory table
contains. `Air.Step` used to have no other clause for these instructions, so it allowed too little. It now has a
third one, `Step.wide`: if `ap` or `fp` is `2^29` or more at an extended instruction, **every** next state is allowed.

The consequence is in the main build. `Step.to_casm` has a new condition for extended instructions, `Near`: both
registers are below `2^29`. `Controls.wide` shows that it is necessary. For a run of checked code, `Layout.Fits` gives
it by arithmetic: the code has no extended instruction, or the entry `fp` plus the number of steps times the
largest growth of `ap` in the code is below `2^29`. What this changes for the end-to-end claims is in
[19.7](19-end-to-end.md#the-claim-over-field-elements).

**Premises of the row theorems.** They are about one row in use, with enabler 1. Each premise is an argument of the
theorem or part of one.

| Premise | Status |
| --- | --- |
| **Lookups.** Each tuple that the row looks up is in its table. An address has one identifier and an identifier has one value. Every value has digits below `2^9`. The range and XOR tables contain only true tuples. | **Assumed.** `check` tests the tuples against given tables. In a proof the tuples are there except with a small probability over the challenges of the verifier. For tables of the committed shape, that an address has one identifier and an identifier one value follows from the shape. The digit bound becomes the premise that each pair of digits is in the range table. |
| **Instruction.** The word at `pc` has the offsets and flags of the row | **Assumed**, as one of these lookups. For a packed row the premise is a row that satisfies the constraints of `verify_instruction`. For a Blake2s row it is the decoded word itself. |
| No supplied address is above `2^29` (`Dom`) | Proved for the committed shape (`table_dom`). An assumption in `packed_check` and `blake_check` |
| **Rounds**, for Blake2s only. The first state belongs to the input words, the counter and the flag. Ten round rows are linked, and each uses its row of the sigma table, reads its sixteen message words and computes a round on 32-bit words. | **Assumed** (`CompressionRows`). The theorems say nothing about the S-two components `blake_round`, `blake_g` and the sigma table. |
| **Output XOR**, for Blake2s only. The eight output words are the XOR of the input words and both halves of the last state. | **Assumed** (`CompressionRows.feed`). Nothing is said about the component `triple_xor_32`. |
| Bounds on `ap` and `fp` | None |

Also assumed, outside the theorems:

- **The transcription.** The constraints in cairo-vm-lean are taken to be those of the Rust source. Nothing in
  this repository compares the two.
- **The deployed version.** A deployed verifier is taken to use these constraints. We have not looked at one. All
  files of `cairo-air/src/components` are the same at the `stwo-cairo` commit cited in `Air/Step.lean` and in the
  later `proving` repository of StarkWare at `2b495a36`. The tag `v1.3.0` of `stwo-cairo` has other files for both
  components, and we did not compare their content.
- **Mixed traces.** `trace_sound` is about traces of the original instructions. We have no theorem that joins it
  with these rows for a whole trace.
- **The two Lean versions** (23.1).

`ext` still allows more than a row in two places: any offset for the immediate, and any pointer. That is safe.
