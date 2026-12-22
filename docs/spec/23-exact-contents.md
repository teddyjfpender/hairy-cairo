# 23 Exact contents

> For every declared input, every accepted run returns cells that, read through that run's memory at the
> **declared Sierra types**, equal the result of the address-free program. From every permitted start, an
> accepted run exists.

**Status: the first half is decided by an executable check with a proof. No program counts.** The check gives
`SoundContents` for the entries of 57 of the 100 corpus programs, on both compiler backends
([section 23.6](#236-the-check)). No compiled program has been shown to meet the second half. No label, receipt,
policy or gate row uses this chapter, and the default counts of the release gate do not change. The owner
approved the standard ([issue 62](https://github.com/teddyjfpender/hairy-cairo/issues/62)). The premises in
section 23.7 still need review before anyone relies on them.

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

| Group | Operations with a rule |
| --- | --- |
| Moves | `store_temp`, `rename`, `dup`, `drop`, `snapshot_take`, `jump`, `branch_align`, `alloc_local`, `store_local`, `finalize_locals`, `ap` tracking |
| Casts | `upcast`, `downcast`, integers and addresses to and from `felt252`, `bool_to_felt252`, forwarded snapshots of boxes and nullables |
| Constants | Immediate, boxed, structured, address, class hash and storage constants, `null` |
| `felt252` | Add, subtract, multiply, divide, the same with constants, zero test |
| Integers | Overflowing add and subtract, equality, zero test, wide multiplication, division, square root, differences, for `u8` to `u256` and `i8` to `i128` where Sierra has them |
| Bounded integers | Add, subtract, multiply, divide, trim, constrain, zero test |
| 128-bit products and words | `u128_guarantee_mul`, `u256_safe_divmod`, `u512_safe_divmod_by_u256`, `u128_to_u32_guarantees` and the verifiers of their tokens |
| Gas | `withdraw_gas` without builtin costs, `redeposit_gas` in the same case, `get_unspent_gas`, `get_available_gas` |
| Structs, enums, `bool` | Construct and deconstruct with snapshots, init, match with any number of variants, `enum_from_bounded_int`, not, and, or, xor |
| Boxes, nullables | `into_box`, `local_into_box`, `unbox`, `match_nullable` |
| Arrays | New, append, pops from both ends, length, get, slice |
| Ranges, storage addresses | `int_range_try_new`, `int_range_pop_front`, `storage_base_address_from_felt252`, addresses from a base |
| `unsafe_panic` | No run gets past it. Inputs that reach it are outside the domain |

The rules are in [`ContentsRules.lean`](../../spec/HairyCairoSpec/Refine/ContentsRules.lean),
[`ContentsScalars.lean`](../../spec/HairyCairoSpec/Refine/ContentsScalars.lean) and
[`ContentsTyped.lean`](../../spec/HairyCairoSpec/Refine/ContentsTyped.lean). The last builds each rule from the
declared types and returns nothing if the types do not fit. These are rules about the project's relations
(`identity`, `arrayAppend` and so on). The registry decides which Sierra operation has which relation, and
`ruleFor` has one line for each relation.

A snapshot or a widening cast changes the declared type and keeps the cells. `Similar` says when two types read
alike, and `Reads.similar` carries the value over. It covers recursive types.

**No rule can exist for some operations without a further premise.** `dict_get_no_rule` and `pedersen_no_rule`
show that under the bare premises the value read is the prover's choice. A builtin needs its contract in `hold`.
A dictionary needs a fact about the whole run ([dictionaries](02-trust-base.md#whole-runs-with-dictionaries-arenavalidated-opt-in)).
`nullable_from_box_no_rule` is the third: a prover may place a box at address zero, where its pointer reads as null.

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
   proof that it ends.

The check of section 23.6 avoids point 4. `selects_of_flow` says that a run that returns has followed the
address-free program to its end, so the result exists for every input that has an accepted run.

## 23.6 The check

`soundContents` in [`Target/ContentsCheck.lean`](../../checker/HairyCairoChecker/Target/ContentsCheck.lean) takes
an artifact, its prices and a function. It returns a proof of `SoundContents` or the list of what is missing.

| Step | Trusted for the proof | Theorem |
| --- | --- | --- |
| `plan` walks the code from the entry and proposes the types of all variables. `results` proposes the result types of each operation | No | |
| `line` checks one statement: its rule, its argument types, and the types at every branch target | Its proof | `recorded_source`, `edgesOk_sound` |
| All statements together are a checked program | Its proof | `flow_sound`, `selects_of_flow` |
| `witness` evaluates one input, so the domain is not empty | Its proof | `exec_sound` |
| The class of the artifact and its prices | Its proof | `sound_of_sheet`, `sound_of` |

**The domain it proves** (`Setting.terms`) is every declared input that a permitted start can hold, except the
inputs on which the address-free program runs into a stated limit (`Past`):

- an array or builtin segment of more than `cap` cells
- an `array_len` result from `2^32` on
- a gas counter that a refund brings to `2^128`
- `unsafe_panic`.

The result is the one that the address-free program computes (`outcome`). An input on which that program never
ends is in the domain, and the claim then says that no accepted run exists.

[`check_exact_contents.py`](../../tools/check_exact_contents.py) runs the check on the entry of every corpus
program, with permitted starts unrestricted, no premise in `hold`, and `cap = 2^64`. The result it computes must
equal the one that the pinned 2.22.0 runner reported. Five changes must lose the proof: a code word, the prices,
a result type, a parameter type, and terms without a permitted start.
[`exact_contents.json`](../../tools/exact_contents.json) holds the reviewed result. Each number is the same on the
Rust and the Haskell backend.

| Corpus programs | Count |
| --- | --- |
| **Sound half proved for the entry** | **57** |
| A rule for every operation, whether or not the artifact is in the class | 57 |
| Artifact in the class of accepted runs | 70 |

All 57 are in the class. The other 43 lack a rule, and 30 of them are also outside the class: 18 for
`control flow` and 12 for `code after the image`. The walk stops at the first operation without a rule on each
path, so a program may need more than its row says.

| First operation without a rule | Programs | Needs |
| --- | --- | --- |
| Gas operations that charge for builtins: `withdraw_gas`, `get_builtin_costs`, `redeposit_gas`, `get_unspent_gas` | 9 | A rule that reads the price table in memory |
| `bitwise`, `u*_bitwise`, `pedersen`, BLAKE2s, SHA-256, SHA-512 | 9 | A builtin or runtime contract in `hold` |
| System calls | 8 | A host contract in `hold` |
| `felt252_dict_new` | 6 | A fact about the whole run |
| `try_into_circuit_modulus` | 4 | Rules and readings for circuits |
| `nullable_from_box` | 2 | A premise that no box is at address zero |
| `span_from_tuple`, `tuple_from_span`, multi-element pops | 2 | A rule |
| Elliptic-curve points | 2 | A reading, and the `ec_op` contract |
| `qm31_const`, `u256_guarantee_inv_mod_n`, `trace`, `gas_reserve_create`, `enum_boxed_match`, `struct_boxed_deconstruct` | 5 | A rule |

A program is counted in every row that applies. For 13
programs rules are all that is missing. The accepted entries use 165 of the 279 libfuncs that corpus entries reach. The
other operations in the table of section 23.4 have a rule that no accepted entry exercises.

## 23.7 Premises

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

Address zero matters for `Nullable`: `intoBox` allows a box at zero, and a null test is a zero test. That is why
`nullable_from_box` has no rule without a premise that boxes are elsewhere.

## 23.8 What is open

- **The existence half**, for any program. `ExactContents` has no instance.
- Rules for builtins, dictionaries, elliptic curves, circuits, hashes and system calls. Each needs a contract in
  `hold` or a fact about the whole run.
- Rules for priced gas and for multi-element pops, and `nullable_from_box` under a premise.
- Readings for dictionaries, `qm31` and the other types listed in
  [automatic typing](automatic-typing.md#exact-contents-values-without-addresses).
- The check covers one function at a time, and the corpus test only the entry.
- A receipt field and an opt-in policy that is off by default. Only `ExactContents` may ever count.
- The step from Cairo source to Sierra. The address-free program comes from Sierra.
