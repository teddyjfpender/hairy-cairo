# The integer source core

This document describes `derived-int/v1`, the generic source policy that proves
`i128_ops` and `sint_ops` on Cairo 2.22.0. It says what the policy supports, what
it refuses and why, and which parts of the typing and ownership work a larger
source semantics needs. It is input to issue #46 (the end-to-end validation
theorem). Panics, structs, enums, loops, arrays and u256 are out of scope here.

The trust statement is in
[02-trust-base](02-trust-base.md#integer-core-source-programs-specification-surface).
The command-level description is in
[automatic proofs](automatic-proofs.md#integer-core-programs).

## Pipeline

| Step | Definition | Status |
|------|------------|--------|
| Source bytes to resolved declarations | `Core.Int.read` in [IntReader](../../spec/HairyCairoSpec/Source/Core/IntReader.lean) | Trusted specification |
| Value and range cells of a declaration | `Core.Int.eval` in [Int](../../spec/HairyCairoSpec/Source/Core/Int.lean) | Trusted specification |
| Inputs, argument layout, observation | `args`, `result`, `model` in [IntProgram](../../spec/HairyCairoSpec/Source/Core/IntProgram.lean) | Trusted specification |
| Body to finitely many symbolic paths | `sym`, `paths` in [IntPaths](../../checker/HairyCairoChecker/Source/IntPaths.lean) | `sym_sound` and `paths_sound`: for every input, one listed path has true branch answers, the source value and the source range consumption |
| Machine frame of each path | `frame` in [IntFrames](../../checker/HairyCairoChecker/Source/IntFrames.lean) | Untrusted search over the decoded code |
| Frame against path | `IntFrames.recheck`, `SymbolicTrace.verify` | Checked for each artifact: every condition follows from the path, the results are equal, and every instruction and range cell is replayed |
| Closed declarations | `Composite`, `SymbolicTrace.verify` | Frame proposed, then replayed |
| Permitted range sites | `IntDerived.required` | Computed. `justified_exact` characterizes the list relative to `Law.table` (see below) |

The policy adds no axiom and no opt-in assumption. The compiler output, the
certificate and the proposed plans are not inputs to the source meaning.

Every declaration is an entry, not only `main`. The proof covers all argument
values of its parameter types. The observation is the complete result list: the
advanced range pointer when the declaration has one, then the value cells.

## Supported fragment

There are two levels, and only the second gives a proof. A declaration can be
**read** (it has a defined meaning) and still not be **covered** (no law proves
its code).

### What the reader accepts

| Feature | Accepted |
|---------|----------|
| Parameter types | `felt252`, `i8` to `i128`, `u8` to `u128` |
| Return types | The same, or a flat tuple of them |
| Local types | The same, `bool`, nested tuples, `Option<T>` |
| Literals | Decimal or `0x`, optional minus sign, with a type known from the context |
| Comparison | `<`, `<=`, `==`, `!=` on two words of one type |
| Branching | `if`/`else`, `if let Some(x)`/`else`, exhaustive `match` on an option |
| Word methods | `overflowing_add`, `overflowing_sub`, `wide_mul`, `into` to felt252 |
| Conversion | `try_into` from felt252 to any word type |
| Field arithmetic | `+` |
| Bindings | `let` with a name or a flat tuple pattern. `let mut` with a name |
| Updates | `x += e;` on a felt252 local declared `mut` in the same block, alone or in both branches of an `if` or `if let` statement |
| Calls | Earlier declarations of the same unit |
| Imports | One or more `use core::num::traits::{...};` lines naming `OverflowingAdd`, `OverflowingSub`, `WideMul` |
| Attribute | `#[inline(never)]` |

### What is covered

A declaration with parameters is covered when `IntPaths.paths` evaluates its
body and every path has a frame in the compiled code. Coverage is per
operation. The operations may be combined in any order and nested in any
branch, with any literals, so no body, literal or arrangement is fixed.

| Operation | Law in `IntPaths` | Range-checked libfunc |
|-----------|-------------------|-----------------------|
| `<`, `<=`, `==`, `!=` on signed words of one width | `compare_sound` | `<w>_diff` for `<` and `<=` |
| `overflowing_add`, `overflowing_sub` on signed words | `checked_sound` | `<w>_overflowing_add_impl`, `<w>_overflowing_sub_impl` |
| `try_into` from a felt252 **parameter** to a signed word | `convert_sound` | `<w>_try_from_felt252` |
| `wide_mul` on signed words | `sym_sound` | None |
| Literals, variables, felt252 `+`, `into`, tuples, `let`, `if`, `match` on an option | `sym_sound` | None |

A comparison and a checked operation have three answers, and a conversion has
two. Evaluation continues once for each answer. A comparison of the same two
terms asked again on one path, also with exchanged operands, reuses its answer.
A body may have at most 256 paths (`IntPaths.limit`). Some listed paths are
impossible, for example `a < b` with an overflow of `a - b` above the interval.
They are replayed all the same, under conditions that no input satisfies.

`i128_ops` has 27 paths for `cmp` and 2 for `conv`. In `sint_ops` each comparison
entry has 27 and `conv` has 16. The checker contains no text, literal or body of
either program.

A declaration without parameters is covered when its target code is straight-line
and calls only covered declarations with parameters. It is replayed once, and its
result must equal the source evaluation.

`justified_exact` says which sites `required` lists: those whose libfunc is named
by an operation of the declaration that contains them. The names are written by
hand in `IntPaths`, next to each operation. The theorem does not connect a name to
range evidence. That evidence is `SymbolicTrace.replay`, which checks every active
range cell of every proved run. The backend report must also equal the list, so a
wrong name causes a refusal.

## What is refused, and why

A refusal is a missing capability. It never means that the compiler output is
wrong. The obligation in the message names the stage.

### By the reader: `OBL-SRC-SCOPE`

| Source | Reason |
|--------|--------|
| `+`, `-`, `*`, `/`, `%` on words | They can panic. The core has no panic outcome |
| `assert`, `panic`, `unwrap`, `expect`, `?` | The same |
| `while`, `for`, `loop`, recursion | Only earlier declarations are in scope, so `eval` is total by structural recursion. Loops need a measure or a relational meaning |
| `struct`, `enum`, `trait`, `impl`, generics | There are no user types and no trait resolution |
| `Array`, `Span`, `@`, `Box`, dictionaries | A value is a fixed list of cells. The core has no memory |
| `u256` and its operations | Two limbs and their guarantees are outside the word types |
| `&`, <code>&#124;</code>, `^` | They need the bitwise builtin. The core counts range cells only |
| `>`, `>=` | Parsed, then refused. No reading as a swapped `<` or `<=` is defined |
| `-` and `*` on felt252 | Present in the felt fragment, absent here. A unit that needs both fragments is refused by both readers |
| A `bool` or `Option` in a signature | Only flat scalar parameters and results are encoded. `Val.cells` does not pad `None`, so it must not be used for an enum result as it stands |
| A literal with no typed context, a type suffix, `_` in a number | The reader has no default literal type |
| Any other assignment, a one-sided `if`, an update of an outer local | A new `let` has the same meaning only in the block that declares the local |
| `const`, `extern`, `pub`, `use` of one name without braces, block comments, other attributes | Not in the grammar |

### After reading: `OBL-SRC-TRANSLATION`

| Source | Reason |
|--------|--------|
| Any operation on unsigned words in an open declaration | Specified and tested against Sierra, but no machine law proves it |
| `try_into` of anything but a parameter | The split witnesses of `SignedSplit` are atoms of a parameter |
| A call in a declaration with parameters | `sym` has no case for calls |
| More than 256 paths | `IntPaths.limit` bounds the work |
| Most comparisons of a word with itself or of two literals | The compiler may fold the branch and its range check, which changes the observation. Otherwise an impossible path has no frame |
| Code on which the frame search fails | The search handles the straight-line and branching instructions of these operations. It is incomplete, and it refuses whatever it does not follow |
| A declaration with no range check, such as `wide_mul` alone or a constant `main` | Coverage needs the implicit range pointer |
| A closed declaration that branches in the target, or calls another closed declaration | `Composite` walks straight-line code and has frames for open declarations only |
| A missing, extra, reordered or inlined function | Declaration `j` must be Sierra function `j` |

Two checks remain after the translation. A backend report whose proof scopes
differ from `required` fails `OBL-SRC-SCOPE`. Any gas statement or nonempty
metadata fails `OBL-SRC-META`.

## Properties the validation theorem must account for

These are design facts of the current model that do not extend as they are.

1. **The result is a function of the input.** `ProgramProof.Policy.exactResult`
   requires `possible bytes i vs ↔ vs = result i`. This cannot describe an
   allocation, whose address is free. `Semantics.possible` is already a relation,
   so the restriction is in the policy, not in the contract.
2. **The range pointer is part of the observation.** The source meaning counts
   range cells with the costs in `SignedOps`. An optimizer that saves a range
   check changes the observation and would be refused. Issue #46 must decide
   whether builtin use is equal, bounded or hidden.
3. **Undefined evaluation is not a separate outcome.** `result` gives the empty
   list when `eval` fails, and `defined` still holds. Every accepted entry has a
   proved or replayed value, so no accepted proof relies on this. `paths_sound`
   proves evaluation for covered declarations with parameters. There is no
   theorem that every unit accepted by the reader evaluates. A larger core needs
   that theorem, or an explicit stuck outcome.
4. **Inputs are values, not memory.** `Val.cells` is a pure encoding, and the
   honest image is built from code, arguments, frame and range cells.
   `SymbolicTrace.Plan` has no heap region.
5. **All entries are open to all inputs.** This is stronger than a theorem about
   `main` only. It also means that a helper taking an array is an entry whose
   array was not allocated by the run (see below).
6. **Paths are enumerated.** Coverage is per operation, but the number of paths
   grows with the number of independent branches. Joins are not shared, so a long
   body needs a compositional machine frame, with the range cursor and frame
   offset as symbolic parameters.

## Dependency: typing outcome domains

State read at `b83dd1d5` of the whole-program typing work, which is now merged.

**What exists.** `Automatic.outputDomains` gives each result a cell domain. For
`PanicResult` it describes the success form only (`resultDomain`, `successTy`).
The panic helper returning `(Panic, Array<felt252>)` has no domain, which is why
panic programs fail with `OBL-AUTO-TYPE` before any source proof starts.
[AutomaticOutcome](../../spec/HairyCairoSpec/Refine/AutomaticOutcome.lean)
describes the remaining case as a family. `Outcome` is `success`, `payload` or
`failure`, and `Family` proves that the Sierra returns are exactly
`o.render p` for every address `p`.
[OutcomeRun](../../checker/HairyCairoChecker/SierraCasm/OutcomeRun.lean) proves
that the raw return determines `o` (`unambiguous`, `typedOutcome`) and binds one
machine run to it (`Realized`).

**What the source core needs from it.**

| Need | Available | Missing |
|------|-----------|---------|
| A policy whose result is an outcome, with `possible vs ↔ ∃ p, vs = render p o` | `Family.exact`, `Realized` | A source `Policy` and `Evidence` over it. `Policy.Ran` uses the deterministic `Automatic.Execution` |
| A domain for each result of each entry | `Post`: `[RangeCheck?, PanicResult]`, a payload helper, or `[RangeCheck, X]` | A result behind `GasBuiltin`, `System` or another builtin pointer |
| Layouts for every program, not a named list | The type-driven layout and book of `AutomaticOutcome.check` | Entry runs of the admitted programs as source evidence |
| A receipt that states the weaker claim | The `exactness` field: `deterministic` or `exact-up-to-allocation` | Use of that field by source receipts |
| Panic data | Pointer and length `[p, p+1]`. `Realized` also records the one allocated word | A source panic value of any length, tied to memory |

A source proof over a family must state `exact-up-to-allocation` in its own
receipt. It must not be counted as an exact proof, and the opt-in `typed-family`
policy stays off by default. That policy clears only the "incomplete typing"
row, so it does not create a source proof.

## Dependency: ownership and the array model

State read at `c9bee7e6` of the segment ownership work, which is now merged.

**What exists.** [Math.Array](../../spec/HairyCairoSpec/Math/Array.lean) has the
pure model: `Owned prior other start capacity values`, and `Owned.append` for one
element. `Refine.MathArray` connects it to the append code. It takes ownership
as an external premise. The ownership theorems supply freshness for a run:
`Memory.writes_sound` for allocations and boxes, and `Memory.memory_sound` for
appends too.

**Premises.** `writes_sound` needs `alloc.segments`. `memory_sound` also needs
`alloc.provenance`. Both are opt-in contracts, off by default. A source theorem
that uses them has them as hypotheses, and its receipt must name them. The
integer core needs neither, and that must stay visible in its receipts.

**What the source core needs from it.**

| Need | Available | Missing |
|------|-----------|---------|
| A relation between a source list and a `[start, end)` descriptor in memory | `Math.Array.Owned` for field elements | Elements wider than one cell, nested arrays, and use inside a source observation |
| Freshness of each store | `memory_sound` | The step from fresh stores to `Owned` for the list. `memory_sound` speaks of cells, not of a source list |
| Arrays received as arguments | Nothing. `Append.appendOk` refuses an append to a received array | An entry precondition that supplies the segment, or entries restricted to closed callers (property 5) |
| Appends across calls | `Flow.sound` and `Reach.append_provenance` on typed graphs | Construction of the graph from a program's Sierra. It closes no obligation today |
| Snapshots and reads | Snapshots carry no append right. `Located` places each read cell | The value read, as an element of the source list |
| A run that exists | The contract can be decided on a concrete trace (`demo_contract`) | A heap region in the honest image, with the contract proved for it. The reflection direction still quantifies over all runs and keeps the premise |

**Panics need both.** A panic result is a pointer pair, so typing gives the
branch and the length. Stating the panic *data* needs the array relation. A first
panic step can observe "panics" without the data, but the receipt must then say so.

## What the corpus needs

Measured on the 100 programs of the 2.22.0 corpus at `aadef4e3`, from the
reference Sierra. A program counts under `PanicResult` when a declared function
returns one, and under arrays when a statement uses an `array_*` libfunc.

| Group | Programs |
|-------|----------|
| Registered source proof | 12 (two of them through this core) |
| Not proved, a function returns `PanicResult` | 78 |
| Not proved, arrays without `PanicResult` | 3: `debug_branch`, `dict_entries`, `snapshots_bytes31` |
| Not proved, neither | 7: `bitwise_ops`, `blake_blocks`, `blake_guarantees`, `boxed_enum_gas`, `gas_with_builtins`, `uint_narrow`, `unreachable_branch` |

So the outcome domain is the first dependency: 76 of the 78 also use array
libfuncs, and the other two are `sn_storage` and `u512_divmod`. Each of the last
7 programs needs some other feature.
`uint_narrow` is the closest to this core. Its `narrow` function converts and
adds words as `conv` does, but at unsigned widths, which have no machine law.
The program also needs `sqrt` and bitwise words.

The integer reader accepts 2 of the 100 programs. The first refusal of the other
98 is often only syntax, so it does not rank the missing features.

## Suggested order

1. Done for signed words: one law per operation, composed along the branches of
   a body (`IntPaths`). A compositional machine frame for shared joins remains.
2. The unsigned laws. Their meaning and Sierra tests are already in place.
3. An outcome-valued source policy over `Family`, with checked word arithmetic
   that panics. This step does not state the panic data.
4. Structs and enums, with padding in the value encoding and a theorem that
   accepted units evaluate.
5. The list-to-memory relation, then panic data and arrays.
6. Loops and recursion, with a measure or a relational meaning.

Each step must keep the rules used here: a source meaning without compiler
input, permitted proof scopes computed from the covering laws, and refusal
controls for changed literals, operators and widths.

## Checks

```sh
make lean audit-axioms
python3 -I tools/check_derived_source.py --hs "$HC_HS" --rust rs/target/release/hc
```

`HC_HS` is the path of the built `hc-hs`. The second command proves the probes and the two corpus programs on both routes,
runs the refusal edits, and compares the evaluator with compiled Sierra. The
accepted and refused source forms are listed in
[check_int_semantics.lean](../../tools/check_int_semantics.lean).
