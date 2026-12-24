# 21 Whole programs from Sierra to the Cairo machine

This chapter states what it means for one CASM artifact to implement its Sierra program as a whole:

> Every run that the proof system accepts, on any memory a prover writes, shows an outcome of the
> Sierra call. Every Sierra outcome is reached by the reference prover, whose run always returns and
> is always accepted.

The claim is `Whole` in [Artifact.lean](../../checker/HairyCairoChecker/Target/Artifact.lean). It is
`Preserves` from [chapter 17](17-source-assurance.md) between two instances of `Source.Semantics`.

**Status.** The first sentence is proved for two classes of compiled programs, decided by a check on
the artifact (section 21.6). They contain calls, recursion, loops and panics. The second sentence is
proved for a smaller class, `planned` in
[Realize.lean](../../checker/HairyCairoChecker/Target/Realize.lean), so programs of that class have
`Whole` (`Covered.whole`). Read the following with it.

- The theorems are checked by the Lean kernel. That a given program is in a class is **evaluated**: Lean's
  interpreter runs `enroll` and `planned`. On each route 21 corpus programs pass. There is no kernel-checked
  instance for a compiled program. Evaluation in the kernel does not work today: the backend checker and the gas
  solver look declarations up in a `Std.HashMap`, whose index depends on the unknown word size of the platform.
- The typing gate is narrow. It types one form of user enum (section 21.6, “How general the class is”).
- The view of `Whole` does not tell two panics apart (section 21.2). The claims of section 21.13 compare the
  words, with another reader. They cover the programs whose panic words are known (`wordsKnown`), which excludes
  loops, recursion and programs with several allocations.

No receipt uses this chapter and no release count changes.

## 21.1 Modules

| Module | Contents |
| --- | --- |
| [`Target/Prover`](../../spec/HairyCairoSpec/Target/Prover.lean) | A prover that writes memory during the run, and the three ways its run can go |
| [`Target/Steps`](../../spec/HairyCairoSpec/Target/Steps.lean) | From assembly facts to a VM step, for assertions and `ret` |
| [`Target/Semantics`](../../spec/HairyCairoSpec/Target/Semantics.lean) | `Accepts`, the instances `casm` and `sierra`, the meaning of failure, `assemble` |
| [`Target/Script`](../../spec/HairyCairoSpec/Target/Script.lean), [`Zones`](../../spec/HairyCairoSpec/Target/Zones.lean) | The reference prover's plan, computed from an artifact, and the regions it writes |
| [`Target/Walk`](../../spec/HairyCairoSpec/Target/Walk.lean), [`Forward`](../../spec/HairyCairoSpec/Target/Forward.lean) | A run through one fragment, and the run of a whole program along a tree of Sierra computations |
| `Target/Duty*` | For each libfunc with code, the advice and the proof that its fragment runs |
| [`Target/Controls`](../../spec/HairyCairoSpec/Target/Controls.lean), [`ControlsRange`](../../spec/HairyCairoSpec/Target/ControlsRange.lean), [`ControlsDuty`](../../spec/HairyCairoSpec/Target/ControlsDuty.lean) | Examples and counterexamples on encoded instructions, and for the advice |
| [`Target/Levels`](../../spec/HairyCairoSpec/Target/Levels.lean), [`Platform`](../../spec/HairyCairoSpec/Target/Platform.lean), [`ControlsLevels`](../../spec/HairyCairoSpec/Target/ControlsLevels.lean) | `sierra` and `casm` as machines of the [simulation library](22-simulation.md), and `Accepts` as a platform of the [end-to-end statement](19-end-to-end.md) (section 21.11) |
| [`Target/Joined`](../../checker/HairyCairoChecker/Target/Joined.lean) | The same connections for `Whole`, for the passes from Lowered, and for compiled addition |
| [`Target/EndToEnd`](../../spec/HairyCairoSpec/Target/EndToEnd.lean), [`ControlsEndToEnd`](../../spec/HairyCairoSpec/Target/ControlsEndToEnd.lean) | A whole-program result as a pass of the end-to-end statement, two weaker claims with their own names, and why they are weaker (section 21.12) |
| [`Target/Length`](../../checker/HairyCairoChecker/Target/Length.lean) | A bound on the steps of every accepted run, from the code |
| [`Target/Pass`](../../checker/HairyCairoChecker/Target/Pass.lean) | The claims for compiled programs, from Sierra and from Lowered blocks |
| [`Target/Words`](../../spec/HairyCairoSpec/Target/Words.lean) | A reader that sees memory, Sierra with recorded appends, and how a claim passes to them |
| [`Target/Words`, checker](../../checker/HairyCairoChecker/Target/Words.lean) | The exact claim for programs that can panic, and returned arrays of any length (section 21.13) |
| [`Target/Artifact`](../../checker/HairyCairoChecker/Target/Artifact.lean) | Artifacts, inputs, `Whole`, and the link to `air.range_check` |
| [`Target/Typing`](../../checker/HairyCairoChecker/Target/Typing.lean) | The typing gate: every function has one outcome per call, with result types read from the declarations |
| [`Target/Readout`](../../checker/HairyCairoChecker/Target/Readout.lean) | From returned cells to an outcome |
| [`Target/Sierra`](../../checker/HairyCairoChecker/Target/Sierra.lean) | What the typing gate gives for the Sierra side |
| [`Target/Contain`](../../checker/HairyCairoChecker/Target/Contain.lean), [`ContainControls`](../../checker/HairyCairoChecker/Target/ContainControls.lean) | An accepted run stays in the code and returns in its frame, and why each check is needed |
| [`Target/Reflect`](../../checker/HairyCairoChecker/Target/Reflect.lean) | Backward preservation, and the class of the typing gate |
| [`Target/Metered`](../../checker/HairyCairoChecker/Target/Metered.lean) | The same for the gates that follow the gas counter |
| [`Target/Advise`](../../checker/HairyCairoChecker/Target/Advise.lean) | The table from libfunc implementations to advice |
| [`Target/Realize`](../../checker/HairyCairoChecker/Target/Realize.lean) | The check `planned` and the theorem `Covered.whole` |
| [`Target/Replay`](../../checker/HairyCairoChecker/Target/Replay.lean) | Decides whether one finite memory image is an accepted run |

## 21.2 Inputs and observations

Both levels take the same `Input`: a declared function, arguments of the declared types, and the
first cell of the range-check segment. Every range-check argument must be that cell. The base is part
of the input because it is public memory and Sierra programs return pointers into the segment.
Making results independent of it would need a separate theorem.

`Admitted.callable` proves that every function of an admitted program has an input, at every base
below `2^63`. The field `Defined.inhabited` alone would hold if a single function could be called.

The observation is `Seen`, computed by `readout` from the returned cells:

| Value | Meaning |
| --- | --- |
| `outcome o` | The declared result types allow `o`, and `o` has exactly these cells (`readout_sound`) |
| `malformed cells` | No allowed outcome has these cells |
| `absent` | Some result cell has no address |

`readout_render` is the converse: every allowed outcome is read back, whatever address a panic payload
has. The reader is total, so an accepted run with a strange result is an observation and must be
refuted. It is not dropped.

**`readout` does not observe panic contents.** `outcome` says that a panic occurred, with its range-check
pointer and padding. The payload is in memory, and the present Sierra meaning of `array_append` says
nothing about the cells it writes. So a claim with this view holds up to the panic message: a program that
panics with the wrong message satisfies it. Section 21.13 has a reader that sees memory, a source that
records the cells, and claims with the exact words.

A view can hide a difference, so a claim must name its view. `blind_accepts` proves `Preserves` for a
broken program under a constant view.

## 21.3 Accepted runs

`Accepts` lists everything assumed about a run. None of it says who produced the memory.

| Field | Enforced by |
| --- | --- |
| `ok`, `loaded`, `params`, `ret`, `saved` | Public memory: placement, code, arguments and the saved frame |
| `run`, `done` | The proved trace, up to the first arrival at the return address |
| `checked` | The range-check builtin. This is `air.range_check` from [chapter 2](02-trust-base.md), for the top-level call only. `rcAir` derives the form used by `V1.check_rc`. |
| `short` | The trace length: `fp + n * 2^16 < 2^64` for `n` steps. As `fp < 2^63`, up to `2^47` steps always fit. |

`casm.possible` ranges over every **total** memory and every placement that satisfies these. That a
run stays in the code, keeps its frame and bounds `ap` is not assumed. Those are conclusions
(section 21.6). `Accepts.fill` shows that a partial accepted memory extends to a total one, so totality
drops nothing.

`sierra.possible` ranges over every context, allocation address and permitted result.

**The source is a Sierra program and a gas cost table.** Some operations return a constant that the
gas solver computes, for example `get_unspent_gas`. `meaning` gets the constants from `gasOf`, which runs
the checked solver on the program and the table. Nothing in the artifact enters it.

- The reader of a claim supplies the table, like the program. Another table is another source.
- A table that does not fit the program has no meaning, and the claim is false for it (`Defined.legal`).
- `Priced` says that the artifact's amounts are the solver's. It is part of both classes. `Priced.unique`
  shows that there is one choice.

Without `Priced` an artifact can choose the constants that its own source returns. Change the 300 in
`gas_balance` alike in the code, the certificate and the amounts, and the typing gate still accepts.
The classes refuse it (section 21.8).

The table names the SHA-256 of its Sierra file. Comparing it with the file is the caller's duty, because
the theorem starts from the parsed program.

## 21.4 The reference prover

**Everything in this section holds for an honest run only.**

- A `Prover` maps the artifact and its load address to a `Plan`. A plan maps the memory so far and
  the registers to the cells to write next. It is not told the input or the answer. The type also
  admits plans that no program computes, so a released claim must use a defined, executable plan.
- Memory is write-once. A plan that contradicts a cell has failed (`no_overwrite`).
- `Plays.run` proves that an honest run is one execution of the VM on the final memory.
- `Tight` states a rule of cairo-vm 3.2.0, `final_stack` in
  `src/vm/runners/builtin_runner/mod.rs`: the returned pointer must be the end of the used cells
  (`InvalidStopPointer`).
- `Layout.Honest` keeps the code, the stack and the range-check segment apart, in any order, and gives
  the last two `2^60` cells each. `Layout.Honest.exists` proves that such a placement exists for every
  input of ordinary size.

`Layout.Honest` stands for the segments of the reference runner. Before a proof the runner relocates
its segments and packs them from address 1 (`relocate_segments`). `Accepts` covers packed images. That
a run in separate segments gives the same run in the packed image is not proved.

A run fails if it does not complete. `failure` proves that this means exactly one of the following.
The first two and an arrival exclude each other (`Arrives.not_stuck`, `Arrives.not_diverges`,
`Stuck.not_diverges`).

| Case | Meaning |
| --- | --- |
| `stuck` | The plan fails, contradicts a cell, or the VM has no step |
| `diverges` | The run never returns |
| `refused` | It returns, but the verifier or the runner rejects the final state |

`casm.honest … none` holds if this happens under **some** honest placement and entry, so one good
placement cannot hide a bad one. On the Sierra side, `honest … none` covers ill-typed calls, missing
outcomes and runs without end (`sierra_stuck`, `sierra_diverges`).

## 21.5 What is proved for real programs

`Admitted` means that `Typing.check` accepts and `signaturesOk` holds. The second check compares the
declared sizes with the decoded types and reads no CASM.

| Theorem | Content |
| --- | --- |
| `Admitted.defined` | Every call has an outcome. None is ill-typed, stuck or endless. |
| `Admitted.answer` | Under `readout` each call has exactly one outcome, for every context and address. |
| `Whole.of` | `Whole` follows from three facts about CASM: soundness for every accepted memory, one completed honest run per input, and no failing honest run. |

`assemble` is the generic form of the last one. Its premise about accepted memories does not follow
from the honest run and `Step.det`, because determinism holds for one memory at a time.
`hole_refused` is the counterexample.

## 21.6 Soundness for every accepted memory

### The theorem

`Covered.reflect`: for a program of the class, every input, every view and every prover, whatever
`casm.possible` shows, `sierra.possible` shows too. `Metered.reflect` is the same for the metered
class. `Covered.answer` adds that all accepted runs of one call read as the same `outcome o`: none is
`malformed` or `absent`, and two provers cannot show two answers.

The proof has three steps.

1. **Containment** (`first_return`, `Contained.backend`). A verifier sees only a trace from the entry
   to the caller. Each `call` asserts the saved frame pointer and return address below the new frame.
   Memory is write-once, so no hint can change them, and every `ret` goes to a call site until the
   entry frame returns. The run is therefore in the compiled code at every step. The trace length
   bounds `ap`. The last step is the entry frame's `ret`, which reaches the public caller.
2. **The backend theorem.** It gives a Sierra return with these cells, **or** an ill-typed Sierra run
   (`Contained.returns_or_illTyped`). In the second case it says nothing about the cells.
3. **Typing** (`Answers`). The gate proves that no context leads to an ill-typed state, and that the
   returns are exactly one family. The second case is gone and the cells are those of the answer.

### The class

`contained` is computed from the program, the code and the certificate.

| Part | What it requires | Used for |
| --- | --- | --- |
| `flowOk` | Every successor of a listed instruction is listed. No jump through a register. | Staying in the code |
| `growthOk` | No instruction raises `ap` by more than `2^16`, and none by a dynamic amount | The bound on `ap` |
| `noTail` | No `call` enters the word after the code, which is not public here | Staying in the code |
| `insideOk` | No listed instruction lies in a constant segment | The form of the backend theorem |
| `rcTail` | The receipt has no `runtime_return` row. `noTail` already excludes such calls, so this only makes the premise `RcTail` empty. | `V1.check_rc` |
| `rcSegment` | The kernel's range-check segment check passed | `V1.check_rc` |

`enroll` and `enrollMetered` decide the two classes and return the proof.

- `Covered`: `contained`, `Priced`, `Typing.check` and `signaturesOk`. No premise on the input.
- `Metered`: `contained`, one of the two gates of `Funded`, and `meteredOk`. `Priced` follows from the solver
  receipt that these gates take. **Premise on the input:**
  the counter plus the published headroom is below `2^64`. `Metered.callable` proves that every
  function has such an input at every segment base, and `Metered.settles` that its Sierra call has
  a result and cannot fail. Outside this domain nothing is claimed.

Both rest on `air.range_check` for the top-level call, through `Accepts.checked`, and on
`Accepts.short`.

### Completion

`Covered.whole`: if `planned p A = true` for an artifact that is covered under a cost table, then
`Whole p table A (readout p mode) (prover p)`. The premise is a computation on the artifact. The theorem has no premise on the input, the placement or
the run.

`prover` is one definition for all artifacts. At a statement it writes the cells that `duty` lists for the
libfunc: hinted values, the results of the assertions, and the range-checked cells. It computes them
from the arguments that it reads in memory. `Serves` is the claim for one libfunc: the advice fits its
regions and the code runs to an exit. `World.forward` composes these along the tree of Sierra
computations (`AllPaths`). At each exit the refinement theorem, applied to the memory just written,
says which Sierra step this was. So the advice needs no separate proof of its result.

`planned` checks for every statement that advice exists and that the following hold.

| Part | Meaning |
| --- | --- |
| Weight | A bound on the words still to execute falls at every step and call. It bounds the stack and excludes recursion. |
| Array | An array under construction has room for its later elements. This carries panic payloads. |
| Token | `u128_mul_guarantee_verify` receives a token that `u128_guarantee_mul` made. |
| Pointer | The range-check pointer moves with the number of checked cells. |

Two Sierra premises turned out too weak for completion.

- `u128_mul_guarantee_verify` accepts a false token as well typed (`bad_token`), and then no prover
  completes. The script therefore tracks correct tokens. A token does not survive a call.
- `bounded_int_constrain` only requires an argument in `[-2^128, 2^128)`. Its code tests the distance to
  the boundary with one range check, which can fail in both directions for a boundary other than zero
  (`far_from_one`). Only the boundary zero has advice.

### Measurement

`make test-target` measures this and compares it with
[target_classes.json](../../tools/target_classes.json). 100 corpus programs, both compiler routes, with the 2.22.0 artifacts left by `make conform`, on
23 December 2026. The two routes gave the same class for every program.

| Result per route | Programs |
| --- | --- |
| **`Covered`**, results unique | 13 |
| **`Covered`**, a panic payload has a free address | 26 |
| **In a class** | **39** |
| Contained, but not typed by any gate | 31 |
| Not typed, and `flowOk` fails | 18 |
| Not typed, and `noTail` fails | 12 |

The parts are tried in the order `flowOk`, `growthOk`, `noTail`, `insideOk`, `rcSegment`. A program is
counted at the first one that fails.
No program fails at `rcSegment` any more, and every program that the typing gate accepts is contained.

`Metered` accepts 8 programs: 3 with one loop and 5 with a recursive call graph. All 8 are now also
`Covered`, which needs no premise on the input. The test still runs the metered gate on them, and
`target_classes.json` records its answer.

The gate reports one reason for each untyped program. The most common are an unsupported parameter
or return type (18), no typing rule for `array_new` (5), for `get_builtin_costs` (4), for
`try_into_circuit_modulus` (4) and an untyped callee (3). These are the reasons of the first analysis,
which requires unique results.

A program that is contained but not typed still has the alternative “or an ill-typed Sierra run”. It
is not covered.

**What changed since 22 December 2026.** The classes gained 6 programs and lost none. The checker of
22 December was run again on six of these programs, with today's artifacts, and still gave its recorded answers.
So the checker changed, not the compiled code.

| Change | Programs | Cause |
| --- | --- | --- |
| Refused at `rcSegment`, now `Covered` | `i8_math`, `i128_ops`, `sint_ops`, `tuple_struct` | Range-check cells are counted per path ([trust base](02-trust-base.md#range-check-cells-per-path)). A branch no longer needs the cells that only the other branch uses. |
| Refused at `rcSegment` and by the typing gate, now `Covered` | `u256_inv_mod` | The same count, and a typing rule for `u256_guarantee_inv_mod_n` |
| Contained but not typed, now `Covered` | `amm_swap` | The [book of all functions](automatic-typing.md#loops-and-recursive-functions) types loops and recursion |
| `Metered`, now also `Covered` | `closures`, `felt_div`, `loop_break`, `loop_sum`, `mutual_recursion`, `recursion_fib`, `u16_math`, `u256_divmod` | The same book. It proves the outcomes for every counter, so the headroom is not needed. |
| Refused at `rcSegment`, now contained but still not typed | `byte_array`, `bytes31_ops`, `ec_points`, `felt_compare`, `multicall_calldata`, `panic_message`, `serde_roundtrip`, `uint_narrow` | The count per path |
| The same | `unreachable_branch` | The range-check walk now ends at the compiler's trap, which no run passes |

Completion, `planned` on the 39 `Covered` programs per route. Both routes gave the same result.

| Result | Programs |
| --- | --- |
| **`planned`, so `Covered.whole` gives `Whole`** | **21** |
| `withdraw_gas` has no advice, and the weight refuses recursion: `amm_swap` and the 8 programs that `Metered` accepts | 9 |
| `u512_safe_divmod_by_u256` has no advice: `u256_inv_mod`, `u256_muldiv`, `u512_divmod` | 3 |
| `u256_safe_divmod` has no advice: `u256_math` | 1 |
| `*_try_from_felt252` has no advice: `i128_ops`, `sint_ops` | 2 |
| The `downcast` of a signed product and `bounded_int_div_rem` have no advice: `i8_math` | 1 |
| `u256_sqrt` has no advice: `integer_sqrt` | 1 |
| `u128_to_u32_guarantees` and `bounded_int_guarantee_verify` have no advice: `bounded_guarantees` | 1 |

In the programs with 256-bit division and without a loop `check_target.py` also reports `call`: the token of the
division is required across a call. The missing advice causes this, because no statement makes the token.

`planned` is not claimed for the metered class. Its programs recurse or loop, and the weight refuses
recursion. `amm_swap`, `u256_divmod` and `u256_inv_mod` also lack advice for other 256-bit operations.

### How general the class is

The corpus counts say little about other programs. Two more measurements test how much a class depends on
names, on types and on unrelated code. Both routes gave the same result.

**Variants of the corpus.** Every program of a class was compiled again.

| Variant | In a class, of 39 | `planned`, of 21 |
| --- | --- | --- |
| Another crate name | 39 | 21 |
| One more function that nobody calls, `fn added(x: u64, y: u64) -> bool` | 39 | 21 |
| One more function that nobody calls, `fn added(x: felt252) -> felt252` | 39 | 21 |

Before 23 December 2026 the last variant removed every program with panics and every metered program, 22 in all. The
result layout that is read from the declarations now accepts a function with any ordinary results. A layout for
named types is used only if it gives a result to every function of the program. The metered gates
refused both added functions, and the book has no such limit. The first variant removed `match_enum` as long as its
enum was known by a literal identifier.

**Programs of one line.** `shapes` in [check_target.py](../../tools/check_target.py) has 86 of them: the
same operations on each of the 11 integer types, and one possible panic in front of several result types.
56 are `planned` and 15 more are `Covered`.

| Program | Result |
| --- | --- |
| `x + y`, `x - y`, `x * y`, `x / y`, `x % y` on `u8`, `u16`, `u32`, `u64` and `u128` | `planned` |
| `x + y`, `x - y` and `x * y` on `u256` and `i128`; `x + y` and `x - y` on `i8`, `i16`, `i32` and `i64` | `planned` |
| `x < y` on every integer type | `planned` |
| `u32 + u32`, then a result of type `felt252`, `bool`, `(u32, u32)`, `(u8, u64)` or `Option<u32>`; `u32 -> Option<u8>` | `planned` |
| `x / y` and `x % y` on `u256` | `Covered`, but `u256_safe_divmod` and `u256_is_zero` have no advice |
| `felt252 -> Option<T>` for every integer type; `i8 * i8`; `i16 -> Option<i8>` | `Covered`, but the conversion or the `downcast` has no advice |
| `x * y` on `i16`, `i32`, `i64` | Contained, but no typing rule for this `downcast` |
| `x + 1` on every integer type | Contained, but not typed. The function can panic, takes an argument and has no range-check pointer |
| `u32 + u32` in front of `assert!` with result `()` | Contained, but not typed |

22 of these 86 programs entered a class since 22 December 2026, and none left. A new typing rule for
`bounded_int_trim_min` let in `u256 - u256`. The count of range-check cells per path let in the other 21: eleven
conversions from `felt252`, `i16 -> Option<i8>`, `i8 * i8`, and `x + y` and `x - y` on the four small signed types.
The products on `i16`, `i32` and `i64` are now contained for the same reason.

These are the limits that the measurements show.

- **Only one form of user enum is typed**: three variants that hold an unsigned word, a pair of that word, and
  nothing. `AutomaticRegistry.variantAt` reads it from the declaration, for all five widths and under any name, if its
  identifier is the hash of that name.
  A second declaration of the enum is refused. The literal ids that are left in the typing gate are those of
  core types: tuples, `bool`, `u256` and similar.
- **Every function must have a supported signature.** A program without recursion is typed by its result layout.
  There a function with a panic result must take and return a range-check pointer, or take no argument. `x + 1`
  does neither.
- **The metered gates know a list of panic result types.** One loop: `felt252`, `u16` and `u256`, with the
  panic words of the corpus program (`ChargedLayout.shapeAt`). A call graph: `u32`, `u64`, `bool`, `felt252`
  and four tuples of these (`ChargedNetworkLayout.known`). They also refuse both added functions. This limits the
  metered gates only. The typing gate accepts all 8 programs without these lists.

`Typing.check` runs the two analyses of `Semantic.check`. It asks for one thing more in a program that can panic:
every user type id is the hash of its name, no type is declared twice, and a panic result is named
`core::panics::PanicResult` (`named`). It accepts the same 39 corpus programs as `Semantic.check`.

In one respect it accepts more. `AutomaticOutcome` prefers a layout for named types if that gives a result to every
function, and `Semantic.check` stops if this layout does not type a body. For the claims of this chapter the layout
that is read from the declarations then has a second try, and only with the same declared result (`wide` in
`AutomaticOutcome.check`). Nested calls with several panics need this. No corpus program does, and no receipt uses it.

Two consequences for a program that can panic.

- **The type argument inside the name is not compared with the declared type.** A result named
  `PanicResult::<(core::integer::u8,)>` whose first variant is declared as a tuple of one `u32` is accepted if
  its id is the hash of that name. The proofs use only the declared type, so the claim is then about a `u32`.
  The name can mislead a reader. It cannot change what is proved.
- **Sierra without debug names is refused.** An id is a hash, so without the name nothing shows which type it
  stands for. This is a limit of the class, not a fault of the program. A program with unique raw results takes
  the first analysis, which reads no names.

`enumTree_serves` is a lemma about the advice for a `match` with any number of variants. It is not a claim that
such programs are in the class.

## 21.7 Controls

| Theorem | What it shows |
| --- | --- |
| `copy_preserved` | A two-instruction program satisfies the whole contract for every field element, honest placement and accepted memory |
| `wrong_hint`, `wrong_hint_refused` | A wrong hint is stuck. The claim fails although the code is right. |
| `missing_hint` | A plan that writes nothing is stuck |
| `hole_shows`, `hole_refused` | An unconstrained cell can show any result, and the claim fails for every prover |
| `blind_accepts` | A constant view accepts that same program |
| `spin_diverges`, `spin_shows_nothing`, `spin_refused` | A jump to itself never returns, is never accepted, and is refused |
| `guard_sound`, `guard_completes` | An accepted memory proves the range. In range the honest run completes. |
| `guard_refused` | Out of range the run returns and is refused, so it is not reported as stuck |
| `stale_unsound`, `stale_refused` | A pointer that is not advanced proves nothing about the value, and the runner rejects it |
| `no_overlap` | A range-check segment that begins in the code is not honest |
| `bad_token`, `good_token` | The premise of the product verifier admits a false token, for which no result exists. The premise of its advice does not. |
| `far_from_one` | At the boundary one, an argument allowed by Sierra fails both range checks |
| `product_example`, `signed_example` | Values that the advice writes, one for each exit of a signed addition |
| `illTyped_refused`, `noOutcome_refused`, `forever_refused` | Three undefined Sierra programs |
| `nested_checks`, `nested` | A program with a real call passes the three checks on instructions and has a run, so `first_return` is not empty |
| `tail_escapes` | Only `noTail` fails. A prover puts a jump after the code and reaches the caller in the wrong frame. |
| `leap_escapes` | Only `growthOk` fails. Two steps take `ap` past `2^64`. |
| `away_escapes` | Only `flowOk` fails. The run jumps to an argument and never uses the saved return address. |

`insideOk` and `rcSegment` have no such counterexample here. `insideOk` serves the form of the backend
theorem. For a pointer that proves nothing about a value see `stale_unsound`.

## 21.8 Test on the corpus

`tools/check_target.py` runs `tools/check_target.lean` on every program and route. For each enrolled
artifact it checks the following.

1. A change to each part of the class is refused: an altered code word, a wrong entry, a growth bound
   one too small, a call past the code, a statement end one too early, a `runtime_return` row and a failed segment check.
   An altered call can still enter an instruction. Then the kernel refuses it.
2. The view reads the outcome of the entry back, and altered cells as something else. For the 39
   programs of the typing gate the values are compared with the recorded 2.22.0 run: 28 agree, 1
   panics in both (contents not compared) and 10 take a gas argument and are not compared.
3. Accepted runs exist. `accept` decides `Accepts` for a finite image and returns the proof
   (`shown_possible`), so these are members of `possible` on real programs.
4. A dishonest prover does not change the answer. It changes the output of one hint and fills the
   other cells so that every instruction still holds, or it changes one cell of an honest memory.

5. For a covered artifact it evaluates `planned` and lists the libfuncs without advice. For a planned
   one, the plan without weights, without token claims (where a product is verified) and without array
   room (where an array grows) must each be refused.
6. The reference prover itself is executed (`follow`, which returns the proof of the run) and compared with
   the 2.22.0 runner: the results, the words of the panic payload and the number of range checks. On each
   route 367 calls of the 21 planned corpus programs agree, 105 of them panics, and 885 calls of the 56 planned
   programs of one line, 256 of them panics. Besides the reviewed inputs, every function with a
   parameter gets 6 extreme and 10 random vectors, for all parameter types: integers, `bool`, bounded
   integers, structs and enums.
   Limits:
   - Nobody chose inputs to reach each panic. `wide_mul::mix` never panics here, and cannot: its sum is always
     below `2^256`.
   - Two kinds of function are left out: helpers that only build a panic (the runner reports addresses, and the
     payload is compared in the callers) and `gas_balance`, whose function takes a gas counter.
   - Memory is not compared cell by cell.
7. For each panic result of the 26 programs that can panic, a changed declaration is refused: the type of
   another module with the id of its new name, a second identical declaration, a name or an id changed alone, no
   name, and the two variants swapped. In each case the declarations alone already give no result type to a
   function that returns the changed type (`declaredPost`). For the first two the test also checks that the
   kernel still accepts the program, so only the typing gate refuses them. A new type argument inside the name,
   with its id, must be accepted.
8. An artifact that proposes its own gas amounts is refused, although the typing gate accepts it. This
   needs a program without gas withdrawals that returns an amount: `gas_balance`.
9. The strongest claim of section 21.12 is reported. Every run of point 6 must be within the bound `stepBound`,
   the reader `returned` must give exactly the values of the runner, and setting the bound of any
   instruction to zero must be refused.
10. Each program of a class is compiled again in the three variants, and the 86 programs of one line are
   classified (section 21.6).

`make test-target` runs all of this as part of `make check`. It fails if a program changes its class, its
`planned` result, its claim or its behaviour in a variant, or if a program of one line does. It then compares
the claims from native Lowered blocks (section 21.12) with `pass_chain.json`.

| Memories, 39 programs | `rust` | `haskell` |
| --- | --- | --- |
| Honest, accepted | 483 | 483 |
| One wrong hint, accepted | 2497 | 2547 |
| One wrong hint, refused | 1611 | 1638 |
| One changed cell, accepted | 1371 | 1371 |
| One changed cell, refused | 15367 | 15403 |

Wrong hints that already contradict an instruction are not in the table.

Every accepted memory showed the outcome that the Sierra evaluator computes. Some lies are harmless,
so they must be accepted: the address of a panic payload is free, and a comparison hint may be any
value that is not zero.

The images come from a small generator in `tools/`, not from the 2.22.0 runner. It has an
honest run for each of the 208 functions of the 39 programs. This is a test. The theorem covers all
memories.

```sh
make lean audit-axioms lint-structure
make test-target
# With the artifacts of an earlier `make conform`:
python3 -I tools/check_target.py --hs "$(cd hs && cabal list-bin --offline hc-hs)" --jobs 2
```

## 21.9 Limits

- Programs outside the two classes are not covered. For metered programs `Defined` over the restricted
  inputs and a reader like `readout` are not stated yet. `Metered.soundOnly` is what they have instead. `Metered.reflect` holds for every view, so also
  for the raw cells.
- A run that never returns shows nothing, so backward preservation says nothing about it.
- Exhaustion inside a program is an ordinary return here, and looks like any other panic. Refusal of an entry belongs to
  [issue #46](https://github.com/teddyjfpender/hairy-cairo/issues/46), section 1.
- The entry offset comes from the certificate, where the kernel checks it against the program.
- The word after the code is not public here. Programs that execute it need
  `starknet_os.program_tail`.
- `Step` uses natural numbers as addresses. The proof system computes them in the field. Runs that wrap
  around are not covered.
- Dictionaries, system calls, boxes and elliptic curve operations are outside.
- “Honest” means that a defined plan completes. Its results agree with the 2.22.0 runner on the tested calls.
  Its memory has not been compared, so no statement here says that the real prover completes.

## 21.10 Next

1. **Advice for 256-bit arithmetic and conversions.** `u512_safe_divmod_by_u256`, `u256_safe_divmod`, `u256_sqrt`, the
   `u32` guarantees and `*_try_from_felt252`. The first two also return product tokens, so `Script.claims` must accept them as a
   source.
2. **Recursion and loops.** The weight must depend on the gas counter instead of the statement. This
   also needs `Defined` over the restricted inputs of `Metered`.
3. **A larger class.** A typing rule for user enums that does not know names, functions that can panic, take
   arguments and have no range-check pointer, and a rule for the `downcast` of signed products. The 31 programs that are contained but
   not typed need typing rules. The 12 at `noTail` need calls into the word after the code.
4. **The real runner.** Compare the memory of `prover` with that of the 2.22.0 runner.
5. **Longer panic data.** The words of a panic with one word are done (section 21.13). For longer payloads the
   typing gate must know the list, so that `Contained.arrayWords` can be used without a run in its statement.
6. **An instance in the kernel.** Prove that the hash map lookups equal list lookups, or check a small program
   by a route that does not use them.

## 21.11 One set of definitions

This chapter, the [simulation library](22-simulation.md) and the [end-to-end statement](19-end-to-end.md)
were written separately. Theorems now connect their definitions. No premise is added to any claim. The
next section uses this to state whole programs as passes.

| Connection | Theorem | Form |
| --- | --- | --- |
| `Target.sierra` and `sierraMachine` | `sierra_level` | Equal |
| `Target.casm` and a library machine with the staged prover | `casm_level` | Equal: accepted runs, honest answers and honest failures |
| `Target.casm` and `casmMachine` | `fixed_possible`, `fixed_honest` | The same accepted runs and honest answers. **Not** the same failures. |
| `Target.Accepts` and `EndToEnd.Accepts` | `accepts_iff`, `platform_accepts` | Equivalent for `Target.platform`: placement, public cells, range checks and trace bound |
| `Target.Accepts` and the platform `direct` | `direct_iff`, `legal_iff` | Equivalent under the premises below |
| `Whole` and the library | `whole_machines` | Equivalent |
| `Matching.target`, where the passes from Lowered end, and `Target.sierra` | `lowest_level`, `Whole.after` | The same outcomes and failures, for the amounts of the cost table |

**The honest side of CASM is the staged prover.** `casmMachine` receives a finished memory before the
run. A prover that got stuck left no such memory, so an honest failure cannot be stated
(`fixed_never_fails`). `fixed_hides` has a prover that is stuck at most load addresses. The claim
with fixed memories holds for it and the claim with the staged prover is false. A result about
`casmMachine` may be used for accepted runs only. `fixed_of_staged` is the direction that holds.

**Placements.** `direct` and this chapter do not admit the same placements. For code below `2^32` words
`legal_iff` gives the exact difference.

| | `direct` | `Target` |
| --- | --- | --- |
| Order | Code, frame, range checks | Any (`low_stack`) |
| Return to the word after the code | Allowed | Not allowed (`tail_return`) |
| Return address, saved `fp`, first range-check cell | Below `2^63` | The first two below `2^64`. The last is part of the input. |
| Bound on the trace | None | `short`. It is a premise of `direct_iff`. |

At a placement that both admit, the public cells are the same list (`direct_cells`). The range-check
rules are equivalent if the pointer cell of the entry convention is a range-check argument (`Pointed`).
Without that they are not (`wrong_pointer`).

`Addition.target_run` applies this to the end-to-end receipt for compiled addition: its accepted
runs are those of `Target`, in the same memory. `short` is a conclusion there, because the program
makes at most nine steps.

`platform` has a parameter `place`. `Correct` asks for an accepted run at every placement that the
platform admits, and the reference prover is shown to complete at honest placements only
(`Layout.Honest`). A claim must therefore name the placements it admits.

Only one definition was removed. `Target.fill` was the same as `Memory.fill`, by definition. The other
pairs stay, because each form is the readable one in its chapter and the theorems above connect them.

## 21.12 A pass of the end-to-end statement

[`Target/EndToEnd`](../../spec/HairyCairoSpec/Target/EndToEnd.lean) turns a result of this chapter into a
pass of the [end-to-end statement](19-end-to-end.md), whose definitions are unchanged.
[`Target/Pass`](../../checker/HairyCairoChecker/Target/Pass.lean) applies it to compiled programs. A program
gets one of three claims. The weaker two have their own names. Section 21.13 gives every program of the second
kind in the tables below the exact claim, with the words of its panics.

| Claim | Theorem | Meaning |
| --- | --- | --- |
| `EndToEnd`, exact outcomes | `Passes.exact` | Both directions, for a program that never panics. Values, returned gas counter and steps. |
| `UpToPanicData` | `Passes.upToPanicData` | The same statement over `Blurred` outcomes. **That a call panics is compared. The words of the panic are not.** A program with a wrong panic message satisfies it. |
| `SoundOnly` | `Covered.soundOnly`, `Covered.wordsSoundOnly`, `Metered.soundOnly` | Every accepted run shows a source outcome. **It does not say that an accepted run exists** (`Controls.idle_sound`). |

**From Lowered.** `Covered.blocks` proves `Preserves` from Lowered blocks to Sierra for every program in
`Covered`. It uses the relocation witness of [chapter 22](22-simulation.md) and the typing gate of this
chapter. `Passes.blocksExact`, `Passes.blocksUpToPanicData` and `Covered.blocksSoundOnly` are the
compositions, down to accepted runs of the machine. The two costs are the same number in this pass, so it
says nothing about costs.

### Premises

| Premise | Where it comes from |
| --- | --- |
| `Covered` or `Metered` | Decided by `enroll` or `enrollMetered` for this code, certificate and cost table |
| `planned` | Decided. The reference prover has advice for every statement. Not needed for `SoundOnly`. |
| `paced` | Decided by `paceOk`. It gives the bound on the steps. |
| `clear` | Decided. No result is an address or an opaque pointer. The theorems do not use it. Without it a returned box would be compared by its address. |
| `Related`, from Lowered only | Decided by the relocation checker, for the blocks that the reader made from the Lowered file |
| The rules of `Target.platform` | Not proved: the range-check rule `air.range_check`, the trace bound `short`, the placement and the public memory ([chapter 2](02-trust-base.md)) |
| `Admits`, metered only | A premise on the input: the gas counter has its headroom |

- **Placements.** The first two claims are for `Abi.honestly`, where the reference prover completes. The
  verifier also accepts others, for example packed ones. `SoundOnly` holds at all of them (`anywhere`), and
  every program with one of the first two claims has it too (`Covered.soundOnly`,
  `Covered.soundOnlyExact`). A claim of existence at every placement is false: `Controls.overlap_unprovable`.
- **Steps.** `Contained.paced` bounds the length of **every** accepted run, also of a dishonest prover's, by
  a number computed from the code (`stepBound`). It is a bound for the longest path of the function, not a
  measurement. Code with a loop has none (`Controls.loop_unpaced`). `Metered.soundOnly` has only
  `2^48`, which follows from `short` and says nothing about the program.
- **What the readers drop.** `exactly` and `blurred` drop the returned range-check pointer, and the selector
  and padding of a panic result that did not panic. Only a type with the name and the identifier of
  `core::panics::PanicResult` counts as one (`wrapped_core`). A user enum of the same form is shown with all
  its cells, as by the runner. On the tested calls the cells left are the values that
  the 2.22.0 runner prints. For programs that never panic `Passes.raw` proves the claim for all cells.
- **Interface.** The claims hold against every host interface, because these programs call no host.
- `Metered` programs observe the list of returned cells. Their panics have no reader yet.

### Which program gets which claim

From Sierra to CASM, on 23 December 2026, with the 2.22.0 corpus. The two routes gave the same result for
every program. The first column has 100 corpus programs and the second 86 programs of one line.
[target_classes.json](../../tools/target_classes.json) records each.

| Strongest claim, per route | Corpus | One line |
| --- | --- | --- |
| `EndToEnd`, exact outcomes | 9 | 12 |
| `EndToEnd`, exact outcomes with panic words (21.13) | 12 | 44 |
| `UpToPanicData` only | 0 | 0 |
| `SoundOnly` with panic words, no advice for the reference prover: `i8_math`, `integer_sqrt`, `u256_inv_mod`, `u256_math`, `u256_muldiv` | 5 | 3 |
| `SoundOnly` up to panic data, no advice: `amm_swap`, `closures`, `felt_div`, `loop_break`, `loop_sum`, `mutual_recursion`, `recursion_fib`, `u16_math`, `u256_divmod` | 9 | 0 |
| `SoundOnly`, never panics, no advice: `bounded_guarantees`, `i128_ops`, `sint_ops`, `u512_divmod` | 4 | 12 |
| None | 61 | 15 |

The step bound is computed for 30 of the 39 `Covered` corpus programs. The largest is 1554 steps. The other 9 loop
or recurse and have no such bound.

From Lowered to CASM, on the blocks and the Sierra program of the **native** compiler. Every witness is
accepted. [pass_chain.json](../../tools/pass_chain.json) records each program, and the routes agree.

| Strongest claim, per route | Corpus programs |
| --- | --- |
| `EndToEnd`, exact outcomes: `ap_revocation`, `boolean_ops`, `bounded_nonzero`, `conversions`, `felt_arith`, `gas_balance`, `int_consts`, `legacy_constants`, `sn_addresses` | 9 |
| `UpToPanicData`: `div_rem`, `match_enum`, `panic_path`, `small_checks`, `storage_roundtrip`, `tuple_struct`, `u128_math`, `u32_math`, `u64_math`, `wide_mul` | 10 |
| `SoundOnly`: `amm_swap`, `bounded_guarantees`, `closures`, `felt_div`, `i128_math`, `i128_ops`, `i8_math`, `integer_sqrt`, `loop_break`, `loop_sum`, `mutual_recursion`, `recursion_fib`, `sint_ops`, `struct_option`, `u16_math`, `u256_divmod`, `u256_inv_mod`, `u256_math`, `u256_muldiv`, `u512_divmod` | 20 |
| None | 61 |

The two tables are about different Sierra programs. The first uses the Sierra of the 2.22.0 compiler. Up to
the numbers of its declarations, the native compiler emits the same for 52 of the 100 programs. For `i128_math`
and `struct_option` it emits another program. That one converts with `*_try_from_felt252`, which has no advice. So
they have `SoundOnly` here and `UpToPanicData` in the first table.

The classes are evaluated by Lean's interpreter, as in the rest of this chapter. No receipt and no release
count uses a claim of this section.

```sh
python3 -I tools/check_target.py --hs <hc-hs> --jobs 2
python3 -I tools/check_matching.py --hs <hc-hs> --suite chain
```

## 21.13 The words of a panic

`UpToPanicData` accepts a program with a wrong panic message. `Passes.exactWords` does not. It is the full
`EndToEnd` statement for the same programs, at the same placements and with the same costs. `spoken` reads
the words of the panic from the memory of the accepted run, between the two pointers in the returned cells.
`Passes.wordsSoundOnly` is its soundness at every placement that a verifier admits.

**Source.** The relation of `array_append` does not say what is stored. `sierraWith` therefore takes its
behaviours from `placedStrict`: the same program, in which each append also says that its element is in the
cells named by the end pointer. Every execution of it is one of the original program (`sayings_meaning`), and
every accepted run gives one (`Contained.returns_placed`).

| Premise, beyond those of `upToPanicData` | Where it comes from |
| --- | --- |
| `fixedAppends` | Decided. At each append the end pointer is a cell without an offset. |
| `wordsKnown` | Decided. Every function has a panic word, and a declared `array_append` writes it. A program that is typed by the book of all functions (loops, recursion or several allocations) has none. |

- **No premise about memory.** Memory is a function on all naturals. An address with an offset can lie above
  the prime, where a reader of the pointer does not look (`stored_elsewhere`). Without an offset this cannot
  happen, so the theorem needs neither `FieldMemory` nor a bound on the cells.
- **Existence.** The claim still says that a call that panics has an accepted run. That comes from the
  reference prover, as before. No premise is about an honest run.
- **One word.** The words are known only for panic payloads of one word.
- **Loops, recursion and several allocations.** The [book of all functions](automatic-typing.md#loops-and-recursive-functions)
  types these programs, and its proof does not follow the words. They keep `UpToPanicData` or `SoundOnly`.
- **Gas.** A panic next to other results keeps them, and `spoken` reports the returned gas counter with the words.
- **From the source.** The claims of [chapter 24](24-source-to-sierra.md) take the words from the source and not from
  `wordOf`. They need `fixedAppends` and not `wordsKnown`, also with a gas counter, for loops and for recursion.
- **Without advice.** `Covered.wordsSoundOnly` gives soundness with panic words to a program for which the reference
  prover has no advice. Then nothing shows that a recorded execution exists. So its source is the outcome
  of `meaning` with the word that `wordOf` computes from the program, and not `sierraWith`. `Covered.recorded`
  adds that what an accepted run shows is a behaviour of `sierraWith`.

`Contained.arrayWords` is for returned arrays of any length, in any contained program for which `Answers` is
known. The typing gate is one way to know it. If `ArrayContents` verifies the program and its claims say that the last result ends in
an array of single cells, then the reader gives the list that the run built. A panic result ends in such an
array. This theorem has three visible premises, those of `ArrayContents.run_sound`: `FieldMemory`, the claims
about the arrays that the caller passed in, and fewer than `2^128` cells in arrays. It also takes the outcomes
of the call as given, and it relates an accepted run to its own trace. It is not an `EndToEnd` claim, and it
does not compute the words from the source. **No compiled program is known to use it for a panic of zero, two or
more words**: the typing gate is the only source of `Answers` in the tools, and it refuses such programs. The bound
`2^128` stays a premise also for the programs of `Passes`, whose step bound is far smaller: that each step puts a
bounded number of cells into arrays is not proved.

**On programs.** All 12 corpus programs and all 44 programs of one line that had `UpToPanicData` have
`exactWords`, on both routes: `div_rem`, `i128_math`, `match_enum`, `panic_path`, `small_checks`,
`storage_roundtrip`, `struct_option`, `tuple_struct`, `u128_math`, `u32_math`, `u64_math` and `wide_mul`. On each route 361 calls
of these programs panicked in the 2.22.0 runner. For each, `spoken` on the memory of the reference prover and the
word computed by `wordOf` are the runner's words, and `arrayWords` applies to the returned array. For every
append, the check refuses an environment whose pointers have an offset.

**Controls.** `wrong_words_refused` is a run of two real instructions that refutes every source with another word, no
word or two words, by soundness alone. `make test-target` changes compiled programs with panic words, with the
Sierra program and the certificate kept, and requires a refusal of each change. On each
route these are 528 changed large constants (the messages among them), 9955 exchanges of two of these, and
1856 changes to words of the helpers that build the payload, which include the distance between the two pointers.
In accepted memories of a panic it changes the word, and every cell that holds the end of the list. The
memory is refused, or it shows the same words (570 refusals on the corpus). `CONTROLS` in [check_target.py](../../tools/check_target.py) are five
more programs: two user enums of the form of a panic result, the corelib type returned as a value, panics with
different messages in nested calls, and words made at run time.

The version from Lowered blocks still ends in `UpToPanicData`: the block machine does not show its memory.
