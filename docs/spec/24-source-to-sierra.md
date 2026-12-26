# 24 From Cairo source to Sierra

One checker takes the bytes of a Cairo file and a Sierra program. If it accepts, every **finished** run of
that Sierra shows what the source text means. If the source has no loop and no recursion, every run also
stops. The checker works on the output of any front end and needs no certificate from the compiler. It knows
no program and no user type by name. It does have a closed list of the *forms* of types that an entry can
take and return (24.7). The claim is `Validated` in
[Claim.lean](../../checker/HairyCairoChecker/SourceSierra/Claim.lean), and `check_sound` proves it from
an accepted check.

**Status.** The checker covers integers of every width with checked, wrapping and
signed arithmetic, felts and conversions, booleans, tuples, structs, enums and options with `match` and
`?`, calls, inlined helpers, loops, recursion, gas withdrawals, and panics with their exact words. Bitwise
operations are missing. An accepted check composes with the CASM passes of [chapter 21](21-target-progress.md), so the statement reaches from the source bytes to
accepted runs of the machine. Read the following with it.

- **Without gas the claims down to CASM hold only at honest placements** (`Abi.honestly`): the code, the stack and the
  range-check segment lie apart, and the last two have `2^60` cells each. A verifier also accepts other placements. The
  reference runner packs its segments before a proof, and no theorem here covers that image. With gas, `WholeMetered`
  holds at every placement.
- That a compiled program is accepted is **evaluated** by the compiled checker. The proof term is not
  checked by the kernel. The kernel itself runs the check only for the small files in
  [Controls.lean](../../checker/HairyCairoChecker/SourceSierra/Controls.lean).
- **The words of a panic are exact down to CASM** (`Whole.exactWords`), for compiled code that passes the decided
  check `appendsPlaced`. All 10 corpus programs of the class that can panic pass it. The claims without the words
  remain for code that fails the check.
- A program with a gas counter gets a weaker claim (24.5). It is about soundness only: it does not say
  that a run exists, or that a run out of gas had too little of it. Down to CASM a panic has the words of
  the source's panic, or the word `Out of gas` where the source reaches a gas site, **also if the source returns a
  value**. A user panic with exactly that word looks like a run out of gas.
- **Without a gas counter, a claim about a source with a loop or recursion speaks only about the runs that
  end.** A Sierra program that never returns satisfies it (`forever_validated`). The report says so for each
  program: `every run stops` or `only runs that end`. The claims down to CASM without gas do not have this
  gap, because they give an accepted run for each call. **The claim with gas has it down to CASM too**: its
  bound of 2^48 steps is the trace limit of every accepted run and excludes nothing, so CASM without any accepted
  run satisfies it (`idle_sound` in chapter 21).
- The [transfer receipt](#2422-the-transfer-claim) is opt-in. It does not change the ordinary report
  or the release count.

## 24.1 Modules

| Module | Contents |
| --- | --- |
| [`SourceSierra/CutPoint`](../../spec/HairyCairoSpec/SourceSierra/CutPoint.lean) | Induction on the length of finished Sierra runs, for a table of claims |
| [`Length`](../../spec/HairyCairoSpec/SourceSierra/Length.lean), [`Stops`](../../checker/HairyCairoChecker/SourceSierra/Stops.lean) | The beginning of any run, also one that never returns, and a checked bound on its length |
| [`Term`](../../spec/HairyCairoSpec/SourceSierra/Term.lean), [`Search`](../../spec/HairyCairoSpec/SourceSierra/Search.lean), [`Operation`](../../spec/HairyCairoSpec/SourceSierra/Operation.lean) | Integer terms, facts about them, and the proved arithmetic check. The search for a proof is untrusted |
| [`Machine`](../../spec/HairyCairoSpec/SourceSierra/Machine.lean) | The source evaluator as a machine with small steps |
| [`Symbolic`](../../spec/HairyCairoSpec/SourceSierra/Symbolic.lean), [`Execute`](../../spec/HairyCairoSpec/SourceSierra/Execute.lean), [`Shape`](../../spec/HairyCairoSpec/SourceSierra/Shape.lean) | Source values with unknown numbers, the source steps on them, and all shapes of the arguments |
| [`Recorded`](../../checker/HairyCairoChecker/SourceSierra/Recorded.lean) | The accepted Sierra meaning, where a run can also record its array appends, and the check that compiled code records them |
| [`Rule`](../../checker/HairyCairoChecker/SourceSierra/Rule.lean) | For each library function, the list of all its endings, proved against the registry |
| [`Explore`](../../checker/HairyCairoChecker/SourceSierra/Explore.lean), [`Complete`](../../checker/HairyCairoChecker/SourceSierra/Complete.lean) | The exploration of both programs together, and the proof that it omits no Sierra run |
| [`Fit`](../../checker/HairyCairoChecker/SourceSierra/Fit.lean), [`Widen`](../../checker/HairyCairoChecker/SourceSierra/Widen.lean) | Cut points that prove each other by induction, and the untrusted search for invariants |
| [`Solve`](../../checker/HairyCairoChecker/SourceSierra/Solve.lean) | The table of cut points for functions and loops. The proposals are untrusted |
| [`Claim`](../../checker/HairyCairoChecker/SourceSierra/Claim.lean), [`ClaimMetered`](../../checker/HairyCairoChecker/SourceSierra/ClaimMetered.lean) | **The statements to review**, without and with a gas counter |
| [`Entry`](../../checker/HairyCairoChecker/SourceSierra/Entry.lean), [`Check`](../../checker/HairyCairoChecker/SourceSierra/Check.lean), [`Report`](../../checker/HairyCairoChecker/SourceSierra/Report.lean) | Endings at an entry, the checker, `check_sound`, and the command |
| [`EndToEnd`](../../checker/HairyCairoChecker/SourceSierra/EndToEnd.lean), [`Whole`](../../checker/HairyCairoChecker/SourceSierra/Whole.lean), [`WholeMetered`](../../checker/HairyCairoChecker/SourceSierra/WholeMetered.lean) | Composition with the CASM passes, and the commands for it |
| [`Controls`](../../checker/HairyCairoChecker/SourceSierra/Controls.lean) | Checks by the kernel, wrong programs, and a run that panics |

## 24.2 The claim

`Validated p md mode src table` has three parts.

- `inhabited`: the file has an entry that can be called.
- `follows`: there is a `Link`, and `Follows` holds for it.
- Also in `follows`: if the source has no loop and no recursion (`Straight`), every Sierra run of every call
  stops (`Stops`).

`Link` gives the Sierra call of each source call. `table` lists positions of functions in both files,
and the arguments must be exactly the cells of the source arguments. `Link.only` proves that the table
leaves no choice. The report prints the table. **The theorem does not say that the table fits the names of the
functions.** A separate check does (24.2.1).

`Follows` says, for every call, every memory and every finished Sierra run: the results have the declared
sizes, and the source has an outcome that they show (`Reads`).

| Sierra result | Source outcome |
| --- | --- |
| No panic result, or one with selector 0 | A return. The cells of the user's value are equal |
| Selector 1 | A panic with the words that the result points at, and with the returned gas counter |

**Which results are panic results** is part of the claim (`readable`). A result is read as one only if its type is
`core::panics::PanicResult`: the name must hash to the identifier of the type (`panics`), and the size of the value
must be known. Every other type that has the form of a panic result is refused under both policies (`panicForm`), and
so is a `PanicResult` with a value that the typing gate does not read. The reader of cells follows the same rule in
both policies (`wrapped_core`): it removes the wrapper of the corelib type only. Otherwise `[0, 0, 103]` could be a tuple
of three cells or a returned `Result<u8, u8>`. `lookalike_unreadable` tests a user type of that form and a panic
result without its name.

The meaning of the source is the one of [chapter 20](20-cairo-source-semantics.md): it reads the bytes.
Its evaluation order is part of the claim, and it is not always from left to right (20.3). A tuple reads a
variable only after all its members have run. An operator, a call and a struct
literal read each operand at once. Both front ends follow this order, and the check accepts their Sierra for
these functions. `ORDERS` in `tools/check_source_sierra.py` has these and more. `g(ref y)` adds 1 to `y`, returns
it and is inlined.

| With `x = 1` | Value |
| --- | --- |
| `(x, { x = 7; x })` | `(7, 7)` |
| `(x + 0, { x = 7; x })` | `(1, 7)` |
| `x - { x = 7; x }` | `-6` |
| `S { a: x, b: { x = 7; x } }` | `S { a: 1, b: 7 }` |
| `(x, (x, { x = 3; x }))` | `(3, (3, 3))` |
| `(g(ref x), x, g(ref x))` | `(2, 3, 3)` |

The native front end refuses one form (`FE-SEM-0`): a tuple member that is a block with `let`-`else` and ends with a
variable that a later member changes.

**Runs that never return.** `Follows` speaks about finished runs, so alone it holds for a program that never
returns. `Stops` closes this gap for a `Straight` source. It bounds the number of statements in the beginning of
any run (`Runs`), in every context. The check finds a number for each statement that falls along every branch
and pays for each call (`stops_sound`). It refuses a Sierra program with a reachable cycle. `forever_wrong`
proves that the claim is false for `x - y` and a function that only calls itself. Two limits stay.

- For a source with a loop or recursion the check has no such bound, and the claim allows a program that never
  returns, even if the source always ends.
- A run can also stop at a statement whose relation permits no result. The claim does not say that a run
  returns. `main` of each accepted program was run once (24.6). [Chapter 21](21-target-progress.md) proves
  progress for the composed claims, except `SoundOnly`. So with gas nothing excludes a program
  without accepted runs.

### 24.2.1 The names of the functions

Every theorem about a source file counts its functions. Sierra has names only as debug names, and no semantics reads
them. So a front end that exchanges two functions of one type could get a true theorem about the wrong names.
[Pairing.lean](../../checker/HairyCairoChecker/Source/Pairing.lean) compares the names in the checker. It reads the
declarations in the bytes of the source with a reader of its own, which knows brackets, words, strings and comments
and no types. It accepts only if all of this holds:

- Each function with a body and without generic parameters has exactly one Sierra function with its full name, `module::name`. Without
  `--module`, the module is the one that the names themselves show, and it must be the same for all.
- No other Sierra function has a name that the file does not explain. Names of loops and copies of a function, of
  instances of its generic functions, of methods of its `impl` blocks, and of the core library are explained. These
  functions are called parts. Only the form of the name is checked: an added function `f::{loop#0}` passes although `f`
  has no loop. No claim is about a part, and `hc certify` prints the names of all parts.
- No two functions of the file have one name, and no name of the file belongs to two Sierra functions.
- The file has no `mod`, no macro of its own and no attribute outside a short list, because these can add functions.

`source-names` prints the pairs. Each command from source bytes to Sierra or CASM runs the same check and refuses with
`OBL-SRC-NAMES`. The theorems of `source-check` and the metered and open forms go by position, so there the order must
be the same and parts are not allowed. This is a decided check on names, and no theorem gives it a meaning.
`unit-compare` and `entry-compare` take the identifiers from the consumer and do not compare names. `hc certify` does
not use them.

**The range-check pointer that comes back is not compared**, and neither is the gas counter (24.5). `Follows`
leaves both out of the results. So the check accepts a Sierra program that computes the right value and returns
an old pointer. The tool tests this limit: a copy of the pointer made with `dup<RangeCheck>` and returned by
`x - y` is accepted. That is not valid Sierra, and the pinned compiler refuses it, but typing is not part
of this claim. For the claims down to CASM without gas, [chapter 21](21-target-progress.md) also requires a check of the
segment of the pointer (`rcSegment`). The programs that 24.6 lists without a CASM claim fail that check, so for
them nothing is claimed about the pointer. The claim with gas does not compare it either.

An entry with both values and `ref` parameters is refused. The reader keeps the two lists apart and not
their order in the file, so a claim about such an entry could exchange two arguments.

**128-bit products.** The relation of `u128_guarantee_mul` says something only when the verifier of its
token runs. The accepted meaning (`strictMeaning`) gives the arithmetic to the producer if
`pairedAt` finds the verifier in the same function. The check asks for exactly that, and refuses a token
without one (`unverified_refused`).

**Words of a panic.** The accepted Sierra relation of `array_append` does not say that the element is in
memory. `recorded full` adds this under the proposition `full`. `Validated` holds for every `full`. With
`False` the runs are those of the accepted meaning (`recorded_runs`), and the words are not compared.
With `True` they are compared, for runs that record their appends. `PanicWords` reads them from memory between the two
cells at the end of the result: the list is shorter than the prime, and the second cell is the first plus its length.
So a result shows at most one list (`PanicWords.unique`).

Down to CASM nobody assumes `full`. `appendsPlaced` decides two facts about the compiled program: at each
`array_append` the end pointer is a cell without an offset, and each append of the accepted meaning is declared under
that name. Then
every accepted run gives a Sierra run that records each append, with the element in the memory of that run
(`placed_runs`, from `Contained.placed`). `Follows` with `full := True` applies to it. This needs no premise about
memory and no word known in advance, so unlike `wordsKnown` in [section 21.13](21-target-progress.md) it does not
exclude recursion or a payload of several words. Such payloads are still refused by the CASM class (24.7).
`stop_runs` gives a panicking run with `full := True`, so the claim speaks about something.

### 24.2.2 The transfer claim

The optional [transfer check](../certify.md#check-the-panic-words-of-a-transfer)
covers the function at source and Sierra index zero. It requires the signature
`(u128, u128, u128) -> (u128, u128)`. Its inputs are the payer, the payee and the amount.
[Transfer.Exact](../../checker/HairyCairoChecker/SourceSierra/Transfer/Claim.lean)
adds a result for every input triple and every allowed range-check base to `Validated`.

1. [Interface](../../checker/HairyCairoChecker/SourceSierra/Transfer/Interface.lean)
   constructs the typed source call and proves that its linked Sierra arguments
   contain exactly those cells in order, preceded by the given range-check pointer.
2. [Code](../../checker/HairyCairoChecker/SourceSierra/Transfer/Code.lean) resolves the
   actual instructions, including all branches, three helper entries and both
   constants. `recorded_run` lifts every constructed run to this Sierra program.
3. [Runs](../../checker/HairyCairoChecker/SourceSierra/Transfer/Runs.lean) constructs a
   `Refine.Returns` proof for each arithmetic case. Its append records the payload.
   This excludes a program with no returning run. An arbitrary recording heap
   can use a different address.
4. `exact_result` applies `Follows True` to that witness. The selector, the two
   data cells on success and `PanicWords.unique` on failure identify the source
   outcome. `source_unique` then fixes the answer for every recorded return.
   [Transfer.accept_sound](../../checker/HairyCairoChecker/SourceSierra/Transfer/Report.lean)
   ties a successful check to the parsed Sierra and source bytes.

[Transfer.accept_original](../../checker/HairyCairoChecker/SourceSierra/Transfer/Report.lean)
also gives `Original`. Its `program` theorem takes the caller's equality
`V1.Sierra.parse sierra = .ok p` and returns `Resolved p ∧ Exact src p`.
There is no intermediate program. This works for both the canonical IDs
of `hc certify` and the sparse IDs in [a Scarb build](../certify.md#check-the-sierra-file-from-scarb).

[Declarations](../../checker/HairyCairoChecker/SourceSierra/Transfer/Declarations.lean)
checks the version and accepts either no `debug_info` or the three empty
Scarb lists. Each type, libfunc and function reference must agree with its
declaration, including the debug name. IDs must be unique within each
namespace. The transfer profile fixes the declaration order,
generic arguments, type properties and helper signatures. Even two
`store_temp` instructions with the same cell behaviour must refer to the
right types at their respective sites. In this listing an edge to the
next statement must use `Fallthrough`. The explicit `Statement` target
would give the same next PC to the modeled relation but is rejected by
the compiler. This check is specific to the lowering above. It does not
provide a general renaming theorem.

The kernel checks these theorems. The compiled checker evaluates acceptance
for the supplied files, including the corelib panic type check. The two digests
identify the bytes the command read. Function name pairing remains separate.
No conclusion specifies the heap of `strictMeaning`, or any CASM behaviour.

[Controls](../../checker/HairyCairoChecker/SourceSierra/Transfer/Controls.lean)
proves the outcomes of the following calls under the checked claim. The
`transfer` group of `tools/test_certify.py` also runs them with `hc-oracle run`.
Let M = 2^128 − 1.

| Payer | Payee | Amount | Result |
| --- | --- | --- | --- |
| 9 | 7 | 3 | 6 and 10 |
| 2 | 7 | 3 | `u128_sub Overflow` |
| 1 | M | 1 | `u128_add Overflow` |
| 0 | M | 1 | `u128_sub Overflow` |

### 24.2.3 Public transfer observations

[Public](../../checker/HairyCairoChecker/SourceSierra/Transfer/Public.lean) defines
`CairoTransfer128.Meets`. For each triple of bounded natural numbers
and **every** observation, the relation holds exactly when that observation
is the specified result. The return and panic alternatives retain all
natural cells. A wrong word, truncated list or extra zero cannot match.
`Meets.unique` gives existence and uniqueness. `Meets.balances` gives
the unsigned bounds and conservation on success. `Meets.panic` gives
the two failure conditions and their exact payloads.

[Observation](../../checker/HairyCairoChecker/SourceSierra/Transfer/Observation.lean)
proves this for `SourceView` and `SierraView` separately. Neither relation
tests for the expected arithmetic result. `Exact.source_observed` proves
that the projection is defined on every result of the source call.
`Exact.readable` obtains the corresponding reading from each recorded
return. `accept_public` binds the two contracts to the checked source
bytes and the actual program parsed from the supplied JSON.
`public_overlap` in [Controls](../../checker/HairyCairoChecker/SourceSierra/Transfer/Controls.lean)
checks that neither the credit word nor a two-word panic can stand in for
the debit word when both operations would fail.

To compare with an independent Lean project, compare the exact source
bytes of `Public.lean`. Then check each projection with that project's
own toolchain and trusted dependencies. The comparison covers only the
status and data. It does not compare gas, heap addresses, steps or other
machine state. It supplies no theorem about an unrecorded append and no
refinement between different Lean environments.

### 24.2.4 Fee policies

The [two payments](../certify.md#check-a-split-fee-or-a-surcharge)
take `x,y,z,a,b` in order, the three balances, the amount and the fee.
Each fits in a `u128`. Let `L = 2^128`. Use the first applicable row.

| Result | Split | Surcharge |
| --- | --- | --- |
| First check fails | `x < a`, debit | `a+b ≥ L`, credit |
| Second check fails | `a < b`, debit | `x < a+b`, debit |
| Third check fails | `y+(a-b) ≥ L`, credit | `y+a ≥ L`, credit |
| Fourth check fails | `z+b ≥ L`, credit | `z+b ≥ L`, credit |
| All pass | `x-a, y+(a-b), z+b` | `x-(a+b), y+a, z+b` |

Debit denotes the one-word array for `u128_sub Overflow` and credit the
one for `u128_add Overflow`. The result type and formulas in
[Public](../../checker/HairyCairoChecker/SourceSierra/Fees/Public.lean)
need only `Init`. The source sees the three balances or the full array.
The recorded Sierra result includes a range-check pointer. Its value as
a natural number is the input base plus the number of checks attempted.
On success this number is four. The base can be any natural below
`2^63`. A return at the second subtraction cannot stand in for a return
at the first subtraction even though both panics have the same word.

In `HairyCairoChecker.V1.SourceSierra.Fees` apply
[`accept_public`](../../checker/HairyCairoChecker/SourceSierra/Fees/Observation.lean)
to `accept k src j = .ok receipt`, `V1.Sierra.parse j = .ok p` and the base.
The first conjunct describes the complete source observation. The
second gives `CairoFee128.Meets k (SierraView p base)`. Use `.unique`
for existence and uniqueness or `.balances` to prove conservation and
bounds on all successful outputs. `Exact.readable` gives a reading for
every recorded return. [Controls](../../checker/HairyCairoChecker/SourceSierra/Fees/Controls.lean)
exhibit every path and exclude certification of both policies on the
same program, even if the source bytes differ.

[Interface](../../checker/HairyCairoChecker/SourceSierra/Fees/Interface.lean)
checks the resolved source body. [Code](../../checker/HairyCairoChecker/SourceSierra/Fees/Code.lean)
and [Report](../../checker/HairyCairoChecker/SourceSierra/Fees/Report.lean)
resolve each typed operation against the original declarations.
[Routes](../../checker/HairyCairoChecker/SourceSierra/Fees/Routes.lean)
construct the returning runs, and [Route.call](../../checker/HairyCairoChecker/SourceSierra/Fees/Route.lean)
shows the range-check stop is independent of the chosen allocation.
[Claim](../../checker/HairyCairoChecker/SourceSierra/Fees/Claim.lean)
uses source determinism and the ordinary checker to pin every recorded
return to the same status and cells. No conclusion covers unrecorded
appends, arbitrary nonreturning runs or CASM placement.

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

**Loops and recursion.** Both front ends compile a loop to a Sierra function that calls itself. So a cut
point can also start at a loop of the source, and a call can use a cut point that is not proved yet. A group
of such points closes if each one is explored with the whole group as its table, and each ending found is an
instance of an ending that the group assumes (`closed_right`). The proof is an induction over the length of
the finished Sierra run, so the check needs no measure, and it says nothing about runs that do not end. A
false invariant does not close (`false_invariant_refused`).

The search starts with the first call and widens the point with every further call and ending until nothing
changes. Terms that are equal in both stay, and so do constant differences between two terms. Other terms
become variables. A fact stays if both instances show it. If nothing is left to widen, the group must close.

Specialised copies, loops that were unrolled once, and loops inside loops need no rule of their own: they are
more cut points.

Nothing that is guessed is trusted. `explore_sound` proves that the listed endings cover every finished
run. A wrong proposal makes the check refuse.

**A refusal proves nothing about the program.** The reason `not proved that the Sierra result is the one of the
source` is the one that a wrong compilation gets. A right compilation gets it too if the search loses a fact. Known
cases, on both front ends with gas, are a loop with `panic(array!['boom'])` in its body, and a loop that
negates a `bool` and counts in a `ref` parameter.

The plan for this work had the compiler or a tool propose a script of matching steps. The exploration
makes that unnecessary, also for the loops of the corpus.

## 24.4 From the source to the machine

| Theorem | For | Claim |
| --- | --- | --- |
| `Whole.exact` | Programs whose Sierra types have no panic | `EndToEnd` of [chapter 19](19-end-to-end.md) with equal outcomes |
| `Whole.exactWords` | Every program that `acceptWhole` accepts, if `appendsPlaced` holds | `EndToEnd` with equal outcomes. The words of a panic are read from the memory of the accepted run (`spoken`) |
| `Whole.upToPanicData` | Every program that `acceptWhole` accepts | `UpToPanicData`: a panic is a panic, without its words |
| `WholeMetered.wordsSoundOnly` | Programs with a gas counter (24.5), if `appendsPlaced` holds | `SoundOnly` with the words of a panic (`meteredLook`) |
| `WholeMetered.soundOnly` | Programs with a gas counter (24.5) | `SoundOnly`, and a panic without its words can also stand for a run out of gas |

The report names the strongest theorem that applies. The first three start from the source bytes and end at the platform of accepted runs at honest placements (`Abi.honestly`), with the bound on the steps
that [chapter 21](21-target-progress.md) computes. They keep all the conditions of that platform.

## 24.5 With a gas counter

By default the compiler puts a `withdraw_gas` into every loop and call cycle, and a run can end there with a panic. Chapter
20 has *gas sites* in the same places and leaves the prices open. `ValidatedMetered` relates the two. For
every call with a counter below `2^64`, every finished Sierra run shows one of these endings
(`EndsMetered`):

1. the ending of the source without a gas limit, or
2. `outOfGas`, at a gas site that the source reaches.

A function without a gas site can only have the first one, and so can a run that fails after the last site
(`metered_ends`). If the source runs forever, only the second one is left. Read the claim with these limits.

- **It does not say which of the two happens.** A program that always runs out of gas at a site satisfies the
  claim. The checker itself is stricter. It passes a site only on the paid exit, and the source is out of gas
  on the other one, so that program is refused (`exits_ordered`). That is a fact about the checker
  and not part of the claim. That the amounts are right is a fact about Sierra (`Priced` in chapter 21).
- The counter is the one at the entry of the function, not the budget of a transaction. A refusal before the
  entry is outside.
- The counter that comes back is not compared.
- A user panic with the words `Out of gas` has the same cells as a run out of gas.
- The sites are matched along each path, not one to one. In `mutual_recursion` the source has two sites on
  the cycle and the compiler withdraws once. The source passes the other site without a step of Sierra.

`WholeMetered.wordsSoundOnly` composes the claim with the CASM class for a gas counter. Its strength is `SoundOnly`.
`meteredLook` reads the words of a panic from the memory of the accepted run. For every accepted run of the machine:

| The run | What the claim says |
| --- | --- |
| Returns | The source returns the same cells |
| Panics with words other than `Out of gas` | The source panics with exactly these words |
| Panics with `Out of gas` | The source reaches a gas site, or it panics with this word itself. In the first case it may also return a value, panic with other words or run forever |

`panic_told` proves the last two rows, in both directions. So a wrong message, or a user panic where the source has
none, is now excluded. `only_gas_words` shows it for `down(2)`, which returns 7: a program that panics there satisfies the
claim only with `Out of gas`. Two things cannot be separated.

- **`Out of gas` as a user message.** The compiler builds the same payload for it, so the cells of the two runs are equal and
  no reader of a run can tell them apart. The source must still reach a gas site or panic with this word.
- **Too little gas or not.** The claim has no relation between the counter and the prices, because the source semantics
  has no prices. A program that always stops at a gas site satisfies it.

`WholeMetered.soundOnly` is the older claim, for code without `appendsPlaced`. It reads no memory, so a user panic and
a run out of gas are one outcome, and where the source reaches a gas site any message is allowed (`panic_allowed`,
`any_panic`). No corpus program needs it.

The claim holds at every placement, for
calls whose counter has the **headroom** of the class, which is a premise of the statement and is printed for each
entry. The theorem also gives a call with that headroom, so the premise can be met.

## 24.6 Measurements

`make test-source-sierra` compiles the 100 corpus programs with both front ends and both backends, without
gas and, if the program then has a gas counter, also with gas. It compares the result with
[source_sierra.json](../../tools/source_sierra.json). That file has for every program and route the strength or
the first refusal with its place. `make source-report` prints the programs with a claim down to CASM, by
strength and with premises, and ranks what blocks the others. The report is informational and no gate reads it.

| Of 100 programs | Upstream front end | Native front end |
| --- | --- | --- |
| Source to CASM, `exact`, only at an honest placement | 2 | 2 |
| Source to CASM, `exact-words`, only at an honest placement | 10 | 8 |
| Source to CASM, up to panic data, only at an honest placement | 0 | 0 |
| Source to CASM, `sound-only-words`, with gas and headroom | 5 | 5 |
| Source to CASM, sound only without words | 0 | 0 |
| From source to Sierra, without gas | 20 | 20 |
| From source to Sierra, with gas | 5 of 55 with a counter | 5 of 55 |
| Refused by the source reader | 76 | 76 |
| Refused by the compiler without gas, and by the reader with gas | 1 | 1 |
| Refused by this check | 3 | 3 |

The first three rows are for runs without gas at the placements of `Abi.honestly`. A verifier also accepts
packed placements, and these theorems say nothing about them ([21.12](21-target-progress.md)). `hc certify` therefore calls
these claims `source-to-casm-honest`. The rows with gas hold at every placement.

Both backends give the same row for each front end. The rows are different claims, so they have no total. The 5
sound-only programs are not proved in the sense of the first two rows: where the source reaches a gas site, the claim
allows a program that always panics with `Out of gas`. They also reach CASM only through closed lists (24.7), so
the 5 say little about loops and recursion in general. Of the 20 programs without gas, 15 have a source without loops and
recursion, and for these every Sierra run stops. The other claims are recorded as `only runs that end`. The slowest check from source to Sierra took
5.2 s on a shared machine (Apple silicon, 2 jobs, 23 December 2026).

Before the words were composed, the `exact-words` programs had `Whole.upToPanicData` and the `sound-only-words` ones
had `WholeMetered.soundOnly`. The programs in each row are the same as before.

| Programs | Source to CASM |
| --- | --- |
| `boolean_ops`, `conversions` | `Whole.exact` on all four routes |
| `div_rem`, `match_enum`, `panic_path`, `small_checks`, `tuple_struct`, `u32_math`, `u64_math`, `u128_math` | `Whole.exactWords` on all four routes |
| `i128_math`, `struct_option` | `Whole.exactWords` with the upstream front end. The native Sierra converts with `*_try_from_felt252`, for which the reference prover has no advice |
| `loop_break`, `loop_sum`, `mutual_recursion`, `recursion_fib`, `u16_math` | `WholeMetered.wordsSoundOnly` on all four routes, compiled with gas. Without gas the source to Sierra part holds, but a call cycle has no price and so no CASM claim |
| `i8_math`, `i128_ops`, `sint_ops` | None. The reference prover has no advice for a statement (section 21.6). The source to Sierra part holds |

**What blocks the other 80 programs.** The reader stops at its first problem, so its reasons are a lower bound
for the work. The last two columns come from a search in the text for 15 features and are estimates. The
report has the full list.

| Blocker | Programs | No other feature | CASM class exists |
| --- | --- | --- | --- |
| The source reader | 77 | | 19 |
| – arrays and spans | 28 | 1 | 0 |
| – `for` | 21 | 2 | 0 |
| – `u256` or wider | 19 | 9 | 8 |
| – hashes, curves and circuits | 19 | 3 | 0 |
| – explicit type arguments | 18 | 0 | 5 |
| The Bitwise builtin (`bitwise_ops`, `u8_math`, `shifts_pow2`). Its accepted relation records cells and gives no arithmetic, which is a premise about the AIR | 3 | | |

So `u256` is the cheapest next step for the reader: 9 programs seem to need nothing else, and 8 of the
programs that use it have a CASM class. Independent of the reader, missing advice in chapter 21 costs 3 programs on
every route and 2 more on the native ones.

An accepted check is a verdict of the compiled checker for one program. It is not one kernel theorem per
program. The theorems are `check_sound` and those of 24.4.

**Runs.** `main` of each accepted program runs in the reference VM, and the result is recorded, so no
accepted claim is about a program without runs. `tools/check_cairo_semantics.py` compares the source
semantics with the same VM.

**A program that never returns** is refused for a source without a loop, on both front ends, and accepted with
`only runs that end` for a source with one.

**Wrong programs.** Thirty-four pairs of texts differ in one place. The Sierra of each text must be accepted
for its own text and refused for the other one. They cover operands, constants, panic words, operations,
dropped checks, a division of constants, match arms, payload and struct fields, option arms, negation, signed division, products,
conversions, and for loops and recursion the start value, step, bound, `break`, `continue`, early `return`, loops of
type never, exchanged `ref`s, nesting, the base case and the recursive argument. The pairs with loops and
recursion are tested with gas too. Three changes to the Sierra itself must be refused, and two changes of a
gas withdrawal: both exits at the failure, and exchanged exits. The gas equations refuse those two first, so
`exits_ordered` tests the comparison with the source alone.

**Wrong messages.** Six more pairs (`MESSAGES`) differ only in the message of a panic: a wrong word, two exchanged
messages, and the message of a library function; and with gas a wrong word, two exchanged messages, and a user message
against `Out of gas`. On both front ends and both backends each program is accepted down to CASM for its own text, with
the words. These are refused:

| Change | Reason of the refusal |
| --- | --- |
| The source of the other program | `not proved that the Sierra result is the one of the source` |
| The CASM and certificate of the other program | `certificate branch disagrees with the implementation` |
| Only the CASM code of the other program | The code is not the proved code of the statement |

Two changes to a Sierra file with gas are refused too, after both backends compiled it: other words for a run out of gas
(`mute`), and panic results without their name (`unnamed_loop`).

**Lookalikes.** Five pairs have the same cells but another result type (`MISREAD`): `(0, 0, c)` against `Ok(c)` of a function that
can panic, the same for `Err`, `c` and `(0, 0, c)` against a user's `Result<(felt252,), (Panic, Array<felt252>)>`, and
`(0, 0, c)` against a panic result without its name. Before 23 December 2026 the check accepted all five, and the third
also down to CASM as `exact`. They are now tested from source to Sierra and down to CASM on both backends, without and with
gas. With gas the CASM class refuses most of these small programs before the sources are compared, so there the
source-to-Sierra run tests the reason of the refusal.

The tool also changes one place in the Sierra or in the text of each accepted program: operands, results,
branch targets, the library function, a constant, an operator or a literal. The default run
takes at most eight mutants of each sort per program, front end and gas mode: 562 of 696 are refused. A run with
`--mutants 0` takes all of them. On twelve programs without loops it refused 991 of 1440 on 22 December 2026, before cycles in the
Sierra program were refused. It was
reviewed once: of the 449 accepted ones, 74 exchange the operands of a symmetric operation, and 213 change
a statement that the check never reaches with the constants of `main` or the ranges of the path.

For `loop_sum`, `mutual_recursion`, `recursion_fib` and `u16_math`, without and with gas, a run with all mutants on
23 December 2026 refused 562 of 685. Of the 123 accepted ones, 33 gave the same result when `main` ran. They exchange
operands of a symmetric operation, or change an overflow panic that the invariant excludes. The pinned
compiler refuses the Sierra of the other 90. `loop_break` had only the sampled mutants.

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

## 24.7 Limits

| Limit | Effect |
| --- | --- |
| Loops and recursion | The search for an invariant can fail, and then the program is refused. It keeps only equal terms, constant differences and facts that every instance shows |
| Runs that do not end | Excluded if the source has no loop and no recursion (`Stops`). Otherwise outside every source-to-Sierra claim, with and without gas. The check then accepts a program that never returns |
| A bound for all runs | A Sierra program with a cycle is refused for a source without loops and recursion, also if the cycle is a correct loop of a library helper |
| Gas | The claim is `SoundOnly` with headroom, and does not say when a run is out of gas (24.5) |
| The class with a gas counter | Chapter 21 accepts a panic result type only from a closed list of hashes: for a single loop `felt252`, `u16` and `u256`, with the exact panic words of the corpus programs (`ChargedLayout.shapeAt`), and for a call graph `u32`, `u64`, `bool`, `felt252` and four tuples (`ChargedNetworkLayout.known`). Measured on small programs with the Rust backend: `loop_sum` still passes with `u32`, another operation, an assertion or an argument. It is refused with `felt252`, or if the loop only counts in `u64`. Five other loops, with `u8`, `felt252` or `bool` results, are refused too. The source-to-Sierra part accepts five of these seven |
| Panics with several words | The source-to-Sierra part accepts `panic(array!['a', 'b'])`, and the words would be compared. The CASM class of chapter 21 does not type the array, so there is no claim down to CASM. With gas it refuses every `panic(array![..])` that was tried |
| Array arguments | Refused |
| Bitwise operations | Refused. The accepted Sierra meaning has no arithmetic for the builtin |
| Enum arguments | Accepted under any name: an enum with two variants, where the second holds nothing and the first holds nothing or a value that the typing gate reads (`bool`, `Option<u8>`, `enum { A: (u8, u16), B }`), and an enum with three variants that hold an unsigned word up to 128 bits, a pair of that word, and nothing. Its form is read from the declaration (`variantAt`), and it is the form of the enum in `match_enum`. Every other enum is refused as an argument, for example three variants without payloads, `enum { A, B: u8 }` and `Result<u8, u8>`. So `match_enum` says little about enums in general |
| Values and `ref` parameters together | Refused, because the reader does not keep their order |
| Division | The quotient must be one that Sierra computed on the path, up to signs, or a quotient of two constants |
| Panic results | Read only for the result types of the typing gate. `Result<u8, u8>` and every other enum whose second variant has a payload are not among them (`Option<u8>` is), and the reason of the refusal says so. A user type with the form of a panic result is refused as a result, also if it never panics. A function that can panic and takes arguments must take a range check first |
| The source fragment | Most corpus programs are refused by the reader. The reason is recorded for each |

The kernel cannot run the check for panic results: the type is found by a Keccak hash whose loops do not
reduce there.
