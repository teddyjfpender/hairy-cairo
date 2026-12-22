# 23 Exact contents

> For every declared input, every accepted run returns cells that, read through that run's memory at the
> **declared Sierra types**, equal the result of the address-free program. From every permitted start, an
> accepted run exists.

**Status: stated, and the general theorem for the first half is proved. No program counts.** No compiled
program has been shown to meet either half. No label, receipt, policy or gate row uses this chapter, and the
default counts of the release gate do not change. The owner approved the standard
([issue 62](https://github.com/teddyjfpender/hairy-cairo/issues/62)). The premises in section 23.6 still need
review before anyone relies on them.

## 23.1 Why another contract

`deterministic` and `exact-up-to-allocation` fix the returned cells before the heap is known. That is
impossible when a result depends on what an array or a box holds
([evidence](automatic-typing.md#programs-that-read-arrays-boxes-or-dictionaries)). They also leave the words of a
panic open. Exact contents compares values that have no addresses, and reads the machine's cells back
through its own memory.

## 23.2 The statement

[`Target/ExactContents.lean`](../../checker/HairyCairoChecker/Target/ExactContents.lean) has two structures.

| Field | Says | In |
| --- | --- | --- |
| `field` | The array bound is below the prime, so cells have at most one value | `SoundContents` |
| `priced` | The gas amounts in the artifact are the ones the price table gives | `SoundContents` |
| `typed` | Contents can be stated for every type in the declared signature | `SoundContents` |
| `real` | The domain has an input, and every input has a permitted start that holds it at the declared types | `SoundContents` |
| `sound` | Any prover: every accepted run in an admitted memory returns cells that read as the result | `SoundContents` |
| `provable` | From every permitted start there is an accepted run, in a memory that keeps what the caller wrote | `ExactContents` |

`SoundContents` alone holds for an artifact that has no accepted run at all. It is information and must never
count. `ExactContents.returns` combines both halves: from every permitted start there is an accepted run, and
it returns the result.

**The verifier chooses everything in `Terms`, and the compiler nothing.** A receipt has to print all of it,
because a narrow domain or a strong premise gives a true claim that misleads.

| `Terms` field | Meaning |
| --- | --- |
| `cap` | The most cells of one array or builtin segment |
| `hold` | Premises on memory beyond the two that always apply. It may depend on the argument cells |
| `table` | The price table |
| `F` | The function |
| `dom` | The inputs, as values without addresses |
| `spec` | The result for each input |
| `fits` | The permitted starts |

The declared types are not a field. They are computed from the Sierra declarations of `F` by
[`Declared.lean`](../../checker/HairyCairoChecker/SierraCasm/Declared.lean).

**The caller chooses the start.** `Start` holds the argument cells, the placement, and the memory the caller
wrote. `provable` quantifies over it, so the prover cannot pick convenient addresses for the arguments. `Call`
is the call without the older typing condition, which has no domain for array and box parameters.

## 23.3 What it refuses

All are theorems, for every program and artifact unless a row says otherwise.

| Refused | Theorem | By |
| --- | --- | --- |
| An empty domain | `empty_refused` | Either half |
| A number where the declaration has a box, an array or a builtin pointer, in an argument | `argument_number_refused` | Either half |
| The same in a result | `result_number_refused` | Both halves |
| Gas amounts other than the ones the price table gives | `gas_refused` | Either half |
| A second claim with another result, a wrong panic word among them | `ExactContents.unique`, `wrong_result_refused` | The first claim needs both halves, the second only the sound one |
| Premises that no memory meets | `contradiction_refused` | Both halves |

The next controls are about small Sierra programs, in
[`ContentsControls.lean`](../../spec/HairyCairoSpec/Refine/ContentsControls.lean) and
[`HeapChoice.lean`](../../checker/HairyCairoChecker/SierraCasm/HeapChoice.lean).

| Program | Result | Theorem |
| --- | --- | --- |
| Panic helper: new array, one word, append | Selects exactly its word | `panic_selects` |
| The same, with another word claimed | Refused | `wrong_word_refused` |
| The same, with an append that does not record its store | No result can be claimed, right or wrong | `missing_store_refused` |
| `echo`: a value goes into an array, comes out as a box and is opened | Selects its argument | `echo_selects` |
| `countdown`: a call, a recursion and one allocation per round | Selects the list, for every number of rounds up to the bound | `countdown_selects` |

`missing_store_refused` is a statement about the Sierra meaning. For compiled code the store is not a choice:
`check_sound_recorded` derives it from the accepted artifact.

## 23.4 One rule per operation

The address-free program (`AStmt`) has the statements and branches of the Sierra program and works on typed
values. `Rule` ties one operation to its address-free step:

> In every admitted memory, inputs that read as the values `as` meet the precondition. Every outcome that the
> relation allows takes the branch the step gives, and reads as its results.

A rule is proved once and never mentions a program. `simulate` combines them by one induction over the
address-free evaluation. It covers loops, recursion, calls and any number of allocations.

| Group | Operations with a rule ([`ContentsRules.lean`](../../spec/HairyCairoSpec/Refine/ContentsRules.lean)) |
| --- | --- |
| Moves | `store_temp`, `rename`, `dup`, `drop`, `snapshot_take`, `jump`, `branch_align`, casts that keep the cells |
| Numbers | One-cell constants, `felt252` add, sub and mul, zero test |
| Gas | `withdraw_gas` without builtin costs |
| Structs | Construct, deconstruct, snapshot deconstruct |
| Enums | Init, and match with one, two or more variants |
| Boxes | `into_box`, `unbox` |
| Arrays | New, append, pop front with its variants, length, get |

These are rules about the project's relations (`identity`, `arrayAppend` and so on). Which Sierra operation has
which relation is decided by the registry. The step from a compiled program to its address-free program is not
automated yet.

A snapshot or a widening cast changes the declared type and keeps the cells. `Similar` says when two types read
alike, and `Reads.similar` carries the value over. It covers recursive types.

**No rule can exist for some operations without a further premise.** `dict_get_no_rule` and `pedersen_no_rule`
show that under the bare premises the value read is the prover's choice. A builtin needs its contract in `hold`.
A dictionary needs a fact about the whole run ([dictionaries](02-trust-base.md#whole-runs-with-dictionaries-arenavalidated-opt-in)).

## 23.5 From rules to every accepted run

| Step | Theorem |
| --- | --- |
| Rules, and an evaluation on each input, give the Sierra side | `selects_of_matches` |
| The Sierra side, a contained artifact and its prices give `SoundContents` | `sound_of` |
| Both together, for a whole program | `sound_of_rules` |
| An outcome of the older levels gives the Sierra side, once its returns are read | `Terms.Selected.of_exact` |

`Selects` is the only statement of the Sierra side. It replaces the definition of the same name that was in
`HeapChoice.lean`.

`sound_of_rules` asks for these inputs:

1. `Contained`, the decided class of [chapter 21](21-target-progress.md).
2. `Priced`, and a declared signature that `Declared.signature` accepts.
3. A match for every statement of the address-free program.
4. An evaluation of the address-free program for every input. **This is where loops cost work:** each needs a
   proof that it ends. `fill_eval` in the controls is one, by induction. A generic argument from gas is open.

## 23.6 Premises

An accepted run is a run of `Casm.Step` with `Target.Accepts`, in a memory with `Frame.Admits`. The premises
are:

| Premise | Status |
| --- | --- |
| Memory is total and indexed by field elements (`Admits.total`, `Admits.field`) | A fact about the Cairo memory model. The artifact does not check it |
| The range-check rule on the segment of the top-level call (`Accepts.checked`) | `air.range_check`. Whether a release may rely on it is open |
| Whatever `hold` lists, such as builtin contracts | Printed per claim. The rules above need none |
| The trace bound (`Accepts.short`) and `cap` | Resource bounds. An array past `cap` has no value |
| The price table | The verifier supplies it, as for every gas claim |
| `Casm.Step` covers fewer runs than the AIR | Wrapped addresses and malformed instructions are open ([chapter 19](19-end-to-end.md)) |

**No allocation contract is a premise of the sound half**, and none may be put into `hold`. The Lean type of
`hold` cannot enforce that, so a checker that prints the terms has to. A dishonest prover
may overlap allocations. That does not change what an array reads as, because memory is one fixed function
(`Reads.overlap`). An `alloc.*` contract may support `provable` only.

Address zero needs care when `Nullable` gets a reading: `intoBox` allows a box at zero, and a null test is a
zero test. No type covered today depends on it.

## 23.7 What is open

- **A compiled program that meets the sound half.** That needs an executable matcher from Sierra to the
  address-free program.
- **The existence half**, for any program. `ExactContents` has no instance.
- Rules for integer arithmetic, `array_slice`, pops from the back, priced gas, builtins, dictionaries, elliptic
  curves and system calls.
- Readings for `Nullable`, dictionaries, `qm31` and the other types listed in
  [automatic typing](automatic-typing.md#exact-contents-values-without-addresses).
- A receipt field and an opt-in policy that is off by default. Only `ExactContents` may ever count.
- The step from Cairo source to Sierra. The address-free program comes from Sierra.
