# 24 From Cairo source to Sierra

One checker takes the bytes of a Cairo file and a Sierra program. If it accepts, every run of that
Sierra shows what the source text means. It works on the output of any front end, knows no program by
name, and needs no certificate from the compiler. The claim is `Validated` in
[Claim.lean](../../checker/HairyCairoChecker/SourceSierra/Claim.lean), and `check_sound` proves it from
an accepted check.

**Status.** The checker covers code without loops: integers of every width with checked, wrapping and
signed arithmetic, felts and conversions, booleans, tuples, structs, enums and options with `match` and
`?`, calls, inlined helpers, and panics with their exact words. Bitwise operations are missing. An accepted check composes with the
CASM passes of [chapter 21](21-target-progress.md), so the statement reaches from the source bytes to
every accepted run of the machine. Read the following with it.

- That a compiled program is accepted is **evaluated** by the compiled checker. The proof term is not
  checked by the kernel. The kernel itself runs the check only for the small files in
  [Controls.lean](../../checker/HairyCairoChecker/SourceSierra/Controls.lean).
- Panic words are exact at the Sierra level only. The composed statement hides them.
- Everything here is for programs without a gas counter.
- No receipt uses this chapter and no release count changes.

## 24.1 Modules

| Module | Contents |
| --- | --- |
| [`SourceSierra/CutPoint`](../../spec/HairyCairoSpec/SourceSierra/CutPoint.lean) | Induction on the length of finished Sierra runs, for a table of claims |
| [`Term`](../../spec/HairyCairoSpec/SourceSierra/Term.lean), [`Search`](../../spec/HairyCairoSpec/SourceSierra/Search.lean), [`Operation`](../../spec/HairyCairoSpec/SourceSierra/Operation.lean) | Integer terms, facts about them, and the proved arithmetic check. The search for a proof is untrusted |
| [`Machine`](../../spec/HairyCairoSpec/SourceSierra/Machine.lean) | The source evaluator as a machine with small steps |
| [`Symbolic`](../../spec/HairyCairoSpec/SourceSierra/Symbolic.lean), [`Execute`](../../spec/HairyCairoSpec/SourceSierra/Execute.lean), [`Shape`](../../spec/HairyCairoSpec/SourceSierra/Shape.lean) | Source values with unknown numbers, the source steps on them, and all shapes of the arguments |
| [`Recorded`](../../checker/HairyCairoChecker/SourceSierra/Recorded.lean) | The accepted Sierra meaning, where a run can also record its array appends |
| [`Rule`](../../checker/HairyCairoChecker/SourceSierra/Rule.lean) | For each library function, the list of all its endings, proved against the registry |
| [`Explore`](../../checker/HairyCairoChecker/SourceSierra/Explore.lean), [`Complete`](../../checker/HairyCairoChecker/SourceSierra/Complete.lean) | The exploration of both programs together, and the proof that it omits no Sierra run |
| [`Solve`](../../checker/HairyCairoChecker/SourceSierra/Solve.lean) | The table of cut points for called functions. The proposals are untrusted |
| [`Claim`](../../checker/HairyCairoChecker/SourceSierra/Claim.lean) | **The statement to review** |
| [`Entry`](../../checker/HairyCairoChecker/SourceSierra/Entry.lean), [`Check`](../../checker/HairyCairoChecker/SourceSierra/Check.lean), [`Report`](../../checker/HairyCairoChecker/SourceSierra/Report.lean) | Endings at an entry, the checker, `check_sound`, and the command |
| [`EndToEnd`](../../checker/HairyCairoChecker/SourceSierra/EndToEnd.lean), [`Whole`](../../checker/HairyCairoChecker/SourceSierra/Whole.lean) | Composition with the CASM passes, and the command for it |
| [`Controls`](../../checker/HairyCairoChecker/SourceSierra/Controls.lean) | Checks by the kernel, wrong programs, and a run that panics |

## 24.2 The claim

`Validated p md mode src table` has two parts.

- `inhabited`: the file has an entry that can be called.
- `follows`: there is a `Link`, and `Follows` holds for it.

`Link` gives the Sierra call of each source call. `table` lists positions of functions in both files,
and the arguments must be exactly the cells of the source arguments. `Link.only` proves that the table
leaves no choice. The report prints the table. It is found through debug names, which prove nothing, so
**the reader of a claim compares the printed table with the names in the files.**

`Follows` says, for every call, every memory and every finished Sierra run: the results have the declared
sizes, and the source has an outcome that they show (`Reads`).

| Sierra result | Source outcome |
| --- | --- |
| No panic result, or one with selector 0 | A return. The cells of the user's value are equal |
| Selector 1 | A panic with the words that the result points at |

The meaning of the source is the one of [chapter 20](20-cairo-source-semantics.md): it reads the bytes.
Its evaluation order is part of the claim. `(x, {x = 7; x})` gives the old value first, as in the
reference compiler.

An entry with both values and `ref` parameters is refused. The reader keeps the two lists apart and not
their order in the file, so a claim about such an entry could exchange two arguments.

**128-bit products.** The relation of `u128_guarantee_mul` says something only when the verifier of its
token runs. The accepted meaning (`strictMeaning`) gives the arithmetic to the producer if
`pairedAt` finds the verifier in the same function. The check asks for exactly that, and refuses a token
without one (`unverified_refused`).

**Words of a panic.** The accepted Sierra relation of `array_append` does not say that the element is in
memory. `recorded full` adds this under the proposition `full`. `Validated` holds for every `full`. With
`False` the runs are those of the accepted meaning (`recorded_runs`), and the words are not compared.
With `True` they are compared, for runs that record their appends. Whether compiled code does so is a
statement about CASM and is not proved here. `stop_runs` gives a panicking run with `full := True`, so
the stronger claim speaks about something.

## 24.3 How the check works

The checker executes the Sierra function and the source function side by side on symbolic arguments. A
state holds cells as integer terms, the facts of the path, and the position in both programs. At a
library function its rule lists all endings. At a branch of the source, both sides are explored unless
the facts exclude one. At a return, the Sierra cells must equal the cells of the source outcome.

For a called function the table gets a cut point: the function on general arguments, with all its
endings. It is explored first, and a call must show the facts of the point. A helper that the source
does not have, such as a panic function of the corelib, gets a point without a source side.

Three rules need a guess. All three are checked before use.

| Question | Guess | Check |
| --- | --- | --- |
| Quotient and remainder of a source division, or the turns of a wrapped result | The divisions that Sierra computed on the path, with every sign | `divides_sound`, `unwind_sound` |
| The integer that a felt stands for | An integer that a fact of the path names | `stands_sound` |
| A lower limb without an upper limb | The product itself, so that later terms are powers of the inputs | `remainders_sound` |

Nothing that is guessed is trusted. `explore_sound` proves that the listed endings cover every finished
run. A wrong proposal makes the check refuse.

The plan for this work had the compiler or a tool propose a script of matching steps. The exploration
makes that unnecessary for code without loops.

## 24.4 From the source to the machine

| Theorem | For | Claim |
| --- | --- | --- |
| `Whole.exact` | Programs whose Sierra types have no panic | `EndToEnd` of [chapter 19](19-end-to-end.md) with equal outcomes |
| `Whole.upToPanicData` | Every program that `acceptWhole` accepts | `UpToPanicData`: a panic is a panic, without its words |

Both start from the source bytes and end at the platform of accepted runs, with the bound on the steps
that [chapter 21](21-target-progress.md) computes. They keep all the conditions of that platform.

## 24.5 Measurements

`make test-source-sierra` compiles the 100 corpus programs without gas with both front ends and both
backends, and compares the result with [source_sierra.json](../../tools/source_sierra.json). That file has
for every program and route the strength or the first refusal with its place.

| | Upstream front end | Native front end |
| --- | --- | --- |
| Corpus programs | 100 | 100 |
| Accepted from source to Sierra | 15 | 15 |
| Accepted from source to CASM, `exact` | 2 | 2 |
| Accepted from source to CASM, up to panic data | 9 | 7 |
| Accepted from source to Sierra only | 4 | 6 |
| Refused by the source reader | 76 | 76 |
| Refused by the compiler without gas | 1 | 1 |
| Refused by this check | 8 | 8 |

Both backends give the same row for each front end. No result is weaker than these two strengths: there
is no claim that holds for returns only. The slowest check from source to Sierra took 9.6 s
(`sint_ops`) on a loaded shared machine (Apple silicon, 2 jobs).

| Programs | Source to CASM |
| --- | --- |
| `boolean_ops`, `conversions` | `Whole.exact` on all four routes |
| `div_rem`, `match_enum`, `panic_path`, `small_checks`, `u32_math`, `u64_math`, `u128_math` | `Whole.upToPanicData` on all four routes |
| `i128_math`, `struct_option` | `Whole.upToPanicData` with the upstream front end. For the native Sierra the class of chapter 21 refuses the range-check segment |
| `tuple_struct`, `i8_math`, `i128_ops`, `sint_ops` | None. The class refuses the range-check segment. The source to Sierra part holds |

| Refused by this check | Cause |
| --- | --- |
| `bitwise_ops`, `u8_math`, `shifts_pow2` | The Bitwise builtin. Its accepted relation records cells and gives no arithmetic, which is a premise about the AIR |
| `loop_sum`, `loop_break`, `u16_math` | A loop, which is a recursive Sierra function |
| `recursion_fib`, `mutual_recursion` | A gas counter at the entry |

An accepted check is a verdict of the compiled checker for one program. It is not one kernel theorem per
program. The theorems are `check_sound`, `Whole.exact` and `Whole.upToPanicData`.

**Runs.** `main` of each accepted program runs in the reference VM, and the result is recorded, so no
accepted claim is about a program without runs. `tools/check_cairo_semantics.py` compares the source
semantics with the same VM.

**Wrong programs.** Eighteen pairs of texts differ in one place. The Sierra of each text must be accepted
for its own text and refused for the other one. They cover operands, constants, panic words, operations,
dropped checks, match arms, payload and struct fields, option arms, negation, signed division, products
and conversions. Three changes to the Sierra itself must be refused too.

The tool also changes one place in the Sierra or in the text of each accepted program: operands, results,
branch targets, the library function, a constant, an operator or a literal. The default run
takes at most eight mutants of each sort per program and front end: 342 of 456 are refused. A run with
`--mutants 0` takes all of them. On the twelve programs with short checks it refused 991 of 1440. It was
reviewed once: of the 449 accepted ones, 74 exchange the operands of a symmetric operation, and 213 change
a statement that the check never reaches with the constants of `main` or the ranges of the path.

An accepted mutant is recorded for review and must give the same result when `main` runs, unless the
reference compiler refuses its Sierra. The recorded ones are of four kinds.

| Kind | Example |
| --- | --- |
| Exchanged operands of a symmetric operation or function | `u128_overflowing_add`, `score(a, b, c, d)` in `c` and `d` |
| A place that the constants of `main`, a range or an earlier check make unreachable | The second test for a zero divisor in `panic_path`, the overflow of `s / 1000 + s % 1000 * 3` in `u32_math` |
| Another text with the same function | `>=` for `>` where the values differ, `w + p` where `p` is zero in `u64_math` |
| Another library function with the same cells | `u32_to_felt252` for `u8_to_felt252`. This is not valid Sierra, and typing is not part of this claim |

`contradiction_refused` covers a cut point with contradictory facts. `swapped_wrong` proves that the
claim is false for a wrong program, not only that the checker refuses it.

## 24.6 Limits

| Limit | Effect |
| --- | --- |
| Loops and recursion | Refused. The table is built from the callee up |
| Gas counters | An entry with one is refused, and the source meaning is the unmetered one |
| Array arguments | Refused |
| Bitwise operations | Refused. The accepted Sierra meaning has no arithmetic for the builtin |
| Enum arguments with payloads | The typing gate names one type, the `Shape` of the corpus. `Option` arguments are accepted |
| Values and `ref` parameters together | Refused, because the reader does not keep their order |
| Panic results | Read only for the result types of the typing gate. A function that can panic and takes arguments must take a range check first |
| The source fragment | Most corpus programs are refused by the reader. The reason is recorded for each |

The kernel cannot run the check for panic results: the type is found by a Keccak hash whose loops do not
reduce there.
