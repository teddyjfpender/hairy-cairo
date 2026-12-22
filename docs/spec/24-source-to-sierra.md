# 24 From Cairo source to Sierra

One checker takes the bytes of a Cairo file and a Sierra program. If it accepts, every run of that
Sierra shows what the source text means. It works on the output of any front end, knows no program by
name, and needs no certificate from the compiler. The claim is `Validated` in
[Claim.lean](../../checker/HairyCairoChecker/SourceSierra/Claim.lean), and `check_sound` proves it from
an accepted check.

**Status.** The checker covers code without loops: integers, felts, booleans, tuples, structs and
options, calls, inlined helpers, and panics with their exact words. An accepted check composes with the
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

`make test-source-sierra` compiles the 100 corpus programs without gas on two routes and compares the
result with [source_sierra.json](../../tools/source_sierra.json).

| | Upstream front end and Rust backend | Native front end and Haskell backend |
| --- | --- | --- |
| Corpus programs | 100 | 100 |
| Accepted from source to Sierra | 8 | 8 |
| Accepted from source to CASM | 7 | 7 |
| Refused by the source reader | 76 | 76 |
| Refused for another reason | 16 | 16 |

The seven programs are `boolean_ops`, `conversions`, `div_rem`, `panic_path`, `small_checks`, `u32_math`
and `u64_math`. `boolean_ops` and `conversions` have `Whole.exact`, the others `Whole.upToPanicData`.
`tuple_struct` is the eighth, and the class of chapter 21 refuses its CASM (range-check segment). The
slowest check from source to Sierra took 4.2 s on a shared machine (Apple silicon, 2 jobs).

It also compiles pairs of texts that differ in one place, and requires that the Sierra of one is refused
for the other: exchanged operands, another constant, another panic word, another operation, a dropped
overflow check, a dropped assertion, a weaker comparison, and two functions of equal type exchanged.
Three changes to the Sierra itself must be refused too: the range check at another position in the
parameters or in the results, and exchanged branch results.

`contradiction_refused` covers a cut point with contradictory facts. `swapped_wrong` proves that the
claim is false for a wrong program, not only that the checker refuses it.

## 24.6 Limits

| Limit | Effect |
| --- | --- |
| Loops and recursion | Refused. The table is built from the callee up |
| Gas counters | An entry with one is refused, and the source meaning is the unmetered one |
| Array arguments | Refused |
| Division of signed integers, bitwise operations, conversion from felts, the guaranteed 128-bit product | No rule, or a source step that is not symbolic |
| Panic results | Read only for the result types of the typing gate. A function that can panic and takes arguments must take a range check first |
| The source fragment | Most corpus programs are refused by the reader. The reason is recorded for each |

The kernel cannot run the check for panic results: the type is found by a Keccak hash whose loops do not
reduce there.
