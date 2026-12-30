# 24 From Cairo source to Sierra

One checker takes the bytes of a Cairo file and a Sierra program. If it accepts, every **finished** run of
that Sierra shows what the source text means. If the source has no loop and no recursion, every run also
stops. The checker works on the output of any front end and needs no certificate from the compiler. It knows
no program and no user type by name. It does have a closed list of the *forms* of types that an entry can
take and return (24.7). The claim is `Validated` in
[Claim.lean](../../checker/HairyCairoChecker/SourceSierra/Claim.lean), and `check_sound` proves it from
an accepted check.

**Status.** The checker covers integers of every width with checked, wrapping and
signed arithmetic, `u256` and `u512` with long division, square roots and modular inverses, felts and conversions,
booleans, tuples, structs, enums and options with `match` and
`?`, calls, inlined helpers, loops, recursion, gas withdrawals, and panics with their exact words. Bitwise
operations are missing (24.7). An accepted check composes with the CASM passes of [chapter 21](21-target-progress.md), so the statement reaches from the source bytes to
accepted runs of the machine. Read the following with it.

- **Every claim down to CASM is about every accepted run at every placement of memory.** The reference runner packs its
  segments before a proof, and the claims cover that image. That a run *exists* is proved only for programs without a gas
  counter, at honest placements (`Abi.honestly`): the code, the stack and the range-check segment lie apart, and the last
  two have `2^60` cells each. For some of these programs it is not proved either, and then the claim says so (`EveryRun`).
- **The gas counter decides which claim a program gets, not the option of the compiler.** A program compiled with gas has
  no counter if nothing in it can run out of gas, and then it has the claims without `Out of gas`.
- That a compiled program is accepted is **evaluated** by the compiled checker. The proof term is not
  checked by the kernel. The kernel itself runs the check only for the small files in
  [Controls.lean](../../checker/HairyCairoChecker/SourceSierra/Controls.lean).
- **The words of a panic are exact down to CASM** (`Whole.exactWords`), for compiled code that passes the decided
  check `appendsPlaced`. All 10 corpus programs of the class that can panic pass it. The claims without the words
  remain for code that fails the check.
- A program with a gas counter gets a claim about soundness only (24.5): it does not say that a run exists. Down to CASM a
  panic has the words of the source's panic, or the word `Out of gas` where the source reaches a gas site **and the counter at
  the start was below a bound**: the number of gas sites up to this one, times the greatest amount that one withdrawal of the
  program takes. With that much gas or more, only the ending of the source remains. A user panic with exactly that word looks
  like a run out of gas.
- **Without a gas counter, a claim about a source with a loop or recursion speaks only about the runs that
  end.** A Sierra program that never returns satisfies it (`forever_validated`). The report says so for each
  program: `every run stops` or `only runs that end`. `Whole` does not have this
  gap down to CASM, because it gives an accepted run for each call. **`EveryRun` and the claim with a gas counter have it**:
  CASM without any accepted run satisfies them (`idle_sound` in chapter 21). The bound of 2^48 steps for a program with a
  counter is the trace limit of every accepted run and excludes nothing.
- The [transfer receipt](#2422-the-transfer-claim) is opt-in. It does not change the ordinary report
  or the release count.

## 24.1 Modules

| Module | Contents |
| --- | --- |
| [`SourceSierra/CutPoint`](../../spec/HairyCairoSpec/SourceSierra/CutPoint.lean) | Induction on the length of finished Sierra runs, for a table of claims |
| [`Length`](../../spec/HairyCairoSpec/SourceSierra/Length.lean), [`Stops`](../../checker/HairyCairoChecker/SourceSierra/Stops.lean) | The beginning of any run, also one that never returns, and a checked bound on its length |
| [`Term`](../../spec/HairyCairoSpec/SourceSierra/Term.lean), [`Search`](../../spec/HairyCairoSpec/SourceSierra/Search.lean), [`Operation`](../../spec/HairyCairoSpec/SourceSierra/Operation.lean) | Integer terms, facts about them, and the proved arithmetic check. The search for a proof is untrusted |
| [`Reply`](../../spec/HairyCairoSpec/SourceSierra/Reply.lean), [`WideOperation`](../../spec/HairyCairoSpec/SourceSierra/WideOperation.lean) | What a source operation gives on terms: tests, ranges, divisions, and numbers with several limbs |
| [`Machine`](../../spec/HairyCairoSpec/SourceSierra/Machine.lean) | The source evaluator as a machine with small steps |
| [`Symbolic`](../../spec/HairyCairoSpec/SourceSierra/Symbolic.lean), [`Execute`](../../spec/HairyCairoSpec/SourceSierra/Execute.lean), [`Shape`](../../spec/HairyCairoSpec/SourceSierra/Shape.lean) | Source values with unknown numbers, the source steps on them, and all shapes of the arguments |
| [`Recorded`](../../checker/HairyCairoChecker/SourceSierra/Recorded.lean) | The accepted Sierra meaning, where a run can also record its array appends, and the check that compiled code records them |
| [`Rule`](../../checker/HairyCairoChecker/SourceSierra/Rule.lean), [`WideRule`](../../checker/HairyCairoChecker/SourceSierra/WideRule.lean), [`Table`](../../checker/HairyCairoChecker/SourceSierra/Table.lean) | For each library function, the list of all its endings, proved against the registry |
| [`Explore`](../../checker/HairyCairoChecker/SourceSierra/Explore.lean), [`Complete`](../../checker/HairyCairoChecker/SourceSierra/Complete.lean) | The exploration of both programs together, and the proof that it omits no Sierra run |
| [`Purse`](../../checker/HairyCairoChecker/SourceSierra/Purse.lean) | How much gas a run has used after a number of gas sites, and why a failed withdrawal had too little |
| [`Fit`](../../checker/HairyCairoChecker/SourceSierra/Fit.lean), [`Widen`](../../checker/HairyCairoChecker/SourceSierra/Widen.lean) | Cut points that prove each other by induction, and the untrusted search for invariants |
| [`Solve`](../../checker/HairyCairoChecker/SourceSierra/Solve.lean) | The table of cut points for functions and loops. The proposals are untrusted |
| [`Claim`](../../checker/HairyCairoChecker/SourceSierra/Claim.lean), [`ClaimMetered`](../../checker/HairyCairoChecker/SourceSierra/ClaimMetered.lean) | **The statements to review**, without and with a gas counter |
| [`Entry`](../../checker/HairyCairoChecker/SourceSierra/Entry.lean), [`Check`](../../checker/HairyCairoChecker/SourceSierra/Check.lean), [`Report`](../../checker/HairyCairoChecker/SourceSierra/Report.lean) | Endings at an entry, the checker, `check_sound`, and the command |
| [`EndToEnd`](../../checker/HairyCairoChecker/SourceSierra/EndToEnd.lean), [`Whole`](../../checker/HairyCairoChecker/SourceSierra/Whole.lean), [`WholeMetered`](../../checker/HairyCairoChecker/SourceSierra/WholeMetered.lean) | Composition with the CASM passes, and the commands for it |
| [`Controls`](../../checker/HairyCairoChecker/SourceSierra/Controls.lean) | Checks by the kernel, wrong programs, and a run that panics |
| [`Contract/`](../../spec/HairyCairoSpec/Contract) in the specification and [in the checker](../../checker/HairyCairoChecker/Contract) | Entry points of contracts (24.8) |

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
  progress for the composed claims, except `SoundOnly`. So for `EveryRun`, and with a gas counter, nothing excludes a
  program without accepted runs.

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
of this claim. For the claims down to CASM without a gas counter, [chapter 21](21-target-progress.md) also requires a check of the
segment of the pointer (`rcSegment`). No claim compares the pointer.

An entry with both values and `ref` parameters is refused. The reader keeps the two lists apart and not
their order in the file, so a claim about such an entry could exchange two arguments.

**Products and wide divisions.** `u128_guarantee_mul`, `u256_safe_divmod`, `u512_safe_divmod_by_u256` and
`u256_guarantee_inv_mod_n` return tokens. Their relations say something only when the verifiers of the tokens
run. The accepted meaning (`strictMeaning`) gives the arithmetic to the producer if
`pairedAt` finds the verifiers in the same function. The check asks for exactly that, and refuses a token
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

Some rules need a guess. Each guess is checked before use.

| Question | Guess | Check |
| --- | --- | --- |
| Quotient and remainder of a source division, or the turns of a wrapped result | The divisions that Sierra computed on the path, with every sign | `divides_sound`, `unwind_sound` |
| The integer that a felt stands for | An integer that a fact of the path names | `stands_sound` |
| A lower limb without an upper limb | The product itself, so that later terms are powers of the inputs | `remainders_sound` |
| The limbs of a wide result | The limbs that Sierra has, with each carry decided from the lowest limb up | `split_sound`, `limbs_unique` |
| Which products are the same | Zero quotients and their remainders, written as 0 and as the dividend on both sides | `resolved_sound`, `written_sound` |
| A square root | A term that Sierra computed as a root, or the root of a constant | `findRoot_sound` |
| An inverse modulo a number, or that there is none | The inverse or the common divisor that Sierra computed | `findInverse_sound` |

**Numbers with several limbs.** The source speaks about one number and Sierra about its limbs. Limbs below `2^128` are
unique, so one theorem (`split_sound`) says when Sierra's cells are the limbs of the source result, and the row of every
operation on `u256` and `u512` follows from it (`wideRow_of`). On the side of Sierra each library function that returns limbs has
one general rule, which is proved from its relation. Two facts keep both sides on the same case. Equal numbers
have equal limbs (`limbsFacts_sound`), and a number with an inverse has no common divisor with the modulus above one
(`clashFacts_sound`). No rule knows a program.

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
negates a `bool` and counts in a `ref` parameter. On `u256`, `x * 997 * y / 1000` is accepted, but a function that
returns `x * 997 * y` is refused with the upstream front end: Sierra has a product there and the source its lower limb, and
the results are not compared in one form.

The plan for this work had the compiler or a tool propose a script of matching steps. The exploration
makes that unnecessary, also for the loops of the corpus.

## 24.4 From the source to the machine

| Theorem | For | Claim |
| --- | --- | --- |
| `EveryRun.exact` | Programs without a gas counter whose Sierra types have no panic | `SoundOnly` at every placement with equal outcomes |
| `EveryRun.exactWords` | Programs without a gas counter, if `appendsPlaced` holds | `SoundOnly` at every placement with equal outcomes. The words of a panic are read from the memory of the accepted run (`spoken`) |
| `EveryRun.upToPanicData` | Every program without a gas counter that `acceptEvery` accepts | `SoundOnly` at every placement: a panic is a panic, without its words |
| `Whole.exact`, `Whole.exactWords`, `Whole.upToPanicData` | The same, if the reference prover has advice for every statement | Two parts about the same calls: the claim of `EveryRun`, and `EndToEnd` of [chapter 19](19-end-to-end.md) at honest placements, which adds that each call has an accepted run |
| `WholeMetered.wordsSoundOnly` | Programs with a gas counter (24.5), if `appendsPlaced` holds | `SoundOnly` with the words of a panic (`meteredLook`) |
| `WholeMetered.soundOnly` | Programs with a gas counter (24.5) | `SoundOnly`, and a panic without its words can also stand for a run out of gas |

The report names the strongest theorem that applies. The claims without a gas counter start from the source bytes and end at the
platform of accepted runs, with the bound on the steps that [chapter 21](21-target-progress.md) computes. They keep all the
conditions of that platform.

**Why `EveryRun` needs less than `Whole`.** Soundness starts from an accepted run, so nothing has to say how a prover finds it.
`Covered` gives a run of the Sierra program for each accepted run of the CASM (`Covered.reflect`), at every placement, and `Follows`
gives the outcome of the source for that run. `Whole` also needs a run, and only the reference prover gives one. It needs advice
for every statement (section 21.6) and room for its memory. `EveryRun.whole` decides this, and its reason is `no_run` in the
report. `Link.eq` proves that both parts of `Whole` speak about the same calls.

**Why no claim about honest placements alone remains.** The Cairo VM writes its segments one after the other, without gaps.
`Layout.Honest` asks for gaps of `2^60` cells, so such a memory is not honest, but a verifier accepts it. `packed_legal`
shows a placement of this kind.

## 24.5 With a gas counter

By default the compiler puts a `withdraw_gas` into every loop and call cycle, and a run can end there with a panic. Chapter
20 has *gas sites* in the same places and leaves the prices open. `ValidatedMetered` relates the two. For
every call with a counter below `2^64`, every finished Sierra run shows one of these endings
(`EndsMetered`):

1. the ending of the source without a gas limit, or
2. `outOfGas`, at a gas site that the source reaches. If this is site `k`, counted from 0, the counter at the start was below
   `(k + 1) * price`.

`price` is the greatest amount of a `withdraw_gas` in the compiled program (`priceOf`). The report prints it as `gas_per_site`.
So if the source ends after `n` gas sites, every run that starts with `n * price` or more has the first ending
(`EndsMetered.funded`), and the claim then allows nothing else (`sourceMetered_funded`). A program that always
runs out of gas at a site no longer satisfies the claim. A function without a gas site can only have the first ending,
and so can a run that fails after the last site (`metered_ends`). If the source runs forever, only the second one is left.

**Why the bound holds for every program.** One invariant relates the counter to the number of sites
(`Owed`): after `v` gas sites a run still has at least its start minus `v * price`. A paid withdrawal keeps it, because
its amount is at most `price` and it passes at least one site. A `redeposit_gas` only adds. A call hands its counter on, and
a cut point of a function or loop says how many sites it passes at most and at least. A withdrawal fails only if less
than its amount is there, so then the start was below `(v + 1) * price`. The one danger is a counter that passes the prime
and becomes small. So the invariant also has an upper bound, and it leaves room for `2^128` for each site. A
redeposit that could use up this room between two sites is refused. The counter could only get near the prime after
`2^64` sites, and then the bound is above every counter that a call may have. No rule knows a program or a cost table: the check of a
program compares each amount with `price`, and nothing else depends on the numbers.

Read the claim with these limits.

- **Between the real need and `n * price` it does not say which of the two happens.** The source has no amounts, so
  the claim charges the dearest one for each site. The compiler can withdraw less at a site, or skip one, and then
  a run needs less than the bound. That the amounts are right for the CASM is a fact about Sierra (`Priced` in chapter 21).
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
| Panics with `Out of gas` | The source reaches a gas site and the counter was below the bound of that site, or the source panics with this word itself. In the first case the source may also return a value, panic with other words or run forever |

`panic_told` proves the last two rows, in both directions. So a wrong message, or a user panic where the source has
none, is excluded. `only_gas_words` shows it for `down(2)`, which returns 7: a program that panics there satisfies the
claim only with `Out of gas`. `enough_gas` shows that with 300 units, 100 for each of its three sites, no panic is
left. `panic_funded` says the same for every source that ends: a call with `n * price` units panics only if
the source panics, and with its words.

**`Out of gas` as a user message** cannot be told apart. The compiler builds the same payload for it, so the cells of the two
runs are equal. The source must still panic with this word, or reach a gas site with too little gas.

`WholeMetered.soundOnly` is the claim for code without `appendsPlaced`. It reads no memory, so a user panic and
a run out of gas are one outcome, and below the bound any message is allowed (`panic_allowed`,
`any_panic`). No corpus program needs it.

The claim holds at every placement, for
calls whose counter has the **headroom** of the class, which is a premise of the statement and is printed for each
entry. The theorem also gives a call with that headroom, so the premise can be met.

## 24.6 Measurements

`make test-source-sierra` compiles the 100 corpus programs with both front ends and both backends, without
gas and with gas. It compares the result with
[source_sierra.json](../../tools/source_sierra.json). That file has for every program and route the strength or
the first refusal with its place. `make source-report` prints the programs with a claim down to CASM, by
strength and with premises, and ranks what blocks the others. The report is informational and no gate reads it.

| Of 100 programs | Upstream front end | Native front end |
| --- | --- | --- |
| No gas counter, with or without gas: `exact`, and each call has a run | 2 | 2 |
| No gas counter, with or without gas: `exact-words`, and each call has a run | 10 | 8 |
| No gas counter, with or without gas: `every-run-exact` | 2 | 2 |
| No gas counter, with or without gas: `every-run-exact-words` | 1 | 3 |
| Up to panic data, with or without a run | 0 | 0 |
| With a gas counter and headroom: `sound-only-words` | 5 | 5 |
| With a gas counter: sound only without words | 0 | 0 |
| From source to Sierra, without gas | 20 | 20 |
| From source to Sierra, with a gas counter | 5 of 55 with a counter | 5 of 55 |
| Refused by the source reader | 76 | 76 |
| Refused by the compiler without gas, and by the reader with gas | 1 | 1 |
| Refused by this check | 3 | 3 |

The first seven rows are claims from the source to CASM, for every accepted run at every placement of memory. Each program of the
first four rows has its row both compiled without gas and compiled with gas.
Both backends give the same row for each front end. The rows are different claims, so they have no total. The 5
sound-only programs are not proved in the sense of the first two rows: where the source reaches a gas site, the claim
allows a program that always panics with `Out of gas`. They also reach CASM only through closed lists (24.7), so
the 5 say little about loops and recursion in general. Of the 20 programs without gas, 15 have a source without loops and
recursion, and for these every Sierra run stops. The other claims are recorded as `only runs that end`. The slowest check from source to Sierra took
5.4 s on a shared machine (Apple silicon, 2 jobs, 24 December 2026).

| Programs | Source to CASM |
| --- | --- |
| `boolean_ops`, `conversions` | `Whole.exact` on all four routes |
| `div_rem`, `match_enum`, `panic_path`, `small_checks`, `tuple_struct`, `u32_math`, `u64_math`, `u128_math` | `Whole.exactWords` on all four routes |
| `i128_math`, `struct_option` | `Whole.exactWords` with the upstream front end, `EveryRun.exactWords` with the native one. The native Sierra converts with `*_try_from_felt252`, for which the reference prover has no advice |
| `i128_ops`, `sint_ops` | `EveryRun.exact` on all four routes. The reference prover has no advice for a statement (section 21.6) |
| `i8_math` | `EveryRun.exactWords` on all four routes, for the same reason |
| `loop_break`, `loop_sum`, `mutual_recursion`, `recursion_fib`, `u16_math` | `WholeMetered.wordsSoundOnly` on all four routes, compiled with gas. Without gas the source to Sierra part holds, but a call cycle has no price and so no CASM claim |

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
programs that use it have a CASM class. Independent of the reader, missing advice in chapter 21 leaves open that a run
exists for 3 programs on every route and 2 more on the native ones.

An accepted check is a verdict of the compiled checker for one program. It is not one kernel theorem per
program. The theorems are `check_sound` and those of 24.4.

**Runs.** `main` of each accepted program runs in the reference VM, and the result is recorded, so no
accepted claim is about a program without runs.

`tools/check_source_runs.lean` goes further for the programs without a gas counter, also for those of `EveryRun`. The VM runs the CASM of
each route, and Lean puts the memory at three placements: the one of the VM, and two other orders of the segments. At each one
`acceptAt` decides that it is an accepted run, with the proof, and `spoken` reads the outcome of the source semantics, with the words of a panic.
None of these placements is honest. Then the tool changes single cells that a prover chooses. Each changed memory must be refused,
or be an accepted run with the same outcome. On 24 December 2026 it compared the 15 programs on four routes, so 60 runs at 180
placements. Four of the runs panic. Of 8,640 changed memories 5,054 were refused, and 3,586 had the same outcome. These are tests of
the definitions, and not the reason for the claim. `tools/check_cairo_semantics.py` compares the source
semantics with the same VM.

**A program that never returns** is refused for a source without a loop, on both front ends, and accepted with
`only runs that end` for a source with one.

**Wrong programs.** Thirty-four pairs of texts differ in one place. The Sierra of each text must be accepted
for its own text and refused for the other one. They cover operands, constants, panic words, operations,
dropped checks, a division of constants, match arms, payload and struct fields, option arms, negation, signed division, products,
conversions, and for loops and recursion the start value, step, bound, `break`, `continue`, early `return`, loops of
type never, exchanged `ref`s, nesting, the base case and the recursive argument. All pairs are tested without and with
gas. Three changes to the Sierra itself must be refused, and two changes of a
gas withdrawal: both exits at the failure, and exchanged exits. The gas equations refuse those two first, so
`exits_ordered` tests the comparison with the source alone.

**Wrong messages and results, down to CASM.** Nine more pairs (`MESSAGES`) differ only in the message of a panic or in one result.
Six have no gas counter and are tested compiled without and with gas: a wrong word, two exchanged messages, the message of a library function, a
wrong result, and a wrong word and a wrong result in programs for which no run is shown. Three have a counter: a wrong word, two exchanged messages, and a user message
against `Out of gas`. On both front ends and both backends each program is accepted down to CASM for its own text, with
the claim that the table names. These are refused:

| Change | Reason of the refusal |
| --- | --- |
| The source of the other program | `not proved that the Sierra result is the one of the source` |
| The CASM and certificate of the other program | `certificate branch disagrees with the implementation` |
| Only the CASM code of the other program | The code is not the proved code of the statement |
| The costs of the other Sierra file | `the costs belong to another Sierra file`, or the cost table does not fit the Sierra |

Two changes to a Sierra file with gas are refused too, after both backends compiled it: other words for a run out of gas
(`mute`), and panic results without their name (`unnamed_loop`).

**Lookalikes.** Five pairs have the same cells but another result type (`MISREAD`): `(0, 0, c)` against `Ok(c)` of a function that
can panic, the same for `Err`, `c` and `(0, 0, c)` against a user's `Result<(felt252,), (Panic, Array<felt252>)>`, and
`(0, 0, c)` against a panic result without its name. Before 23 December 2026 the check accepted all five, and the third
also down to CASM as `exact`. They are now tested from source to Sierra and down to CASM on both backends, without gas, with
gas, and with a gas counter. With a counter the CASM class refuses most of these small programs before the sources are compared, so there the
source-to-Sierra run tests the reason of the refusal.

The tool also changes one place in the Sierra or in the text of each accepted program: operands, results,
branch targets, the library function, a constant, an operator or a literal. The default run
takes at most eight mutants of each sort per program, front end and gas mode: 682 of 853 are refused. If the Sierra is the
same with and without gas, its mutants are tested once. A run with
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
| Gas | The claim is `SoundOnly` with headroom. A run is out of gas only below a bound that charges the greatest withdrawal for each gas site. Between the real need and this bound the claim leaves both endings open (24.5) |
| `redeposit_gas` | Refused if a path can add more than `2^128` units beyond what its gas sites allow for, for example in a loop without a gas site. No corpus program does this |
| The class with a gas counter | Chapter 21 accepts a panic result type only from a closed list of hashes: for a single loop `felt252`, `u16` and `u256`, with the exact panic words of the corpus programs (`ChargedLayout.shapeAt`), and for a call graph `u32`, `u64`, `bool`, `felt252` and four tuples (`ChargedNetworkLayout.known`). Measured on small programs with the Rust backend: `loop_sum` still passes with `u32`, another operation, an assertion or an argument. It is refused with `felt252`, or if the loop only counts in `u64`. Five other loops, with `u8`, `felt252` or `bool` results, are refused too. The source-to-Sierra part accepts five of these seven |
| Panics with several words | The source-to-Sierra part accepts `panic(array!['a', 'b'])`, and the words would be compared. The CASM class of chapter 21 does not type the array, so there is no claim down to CASM. With gas it refuses every `panic(array![..])` that was tried |
| Array arguments | Refused |
| Bitwise operations | Refused, on every width. Four things are missing. The accepted relation of `bitwise` and `uN_bitwise` says that a record with the two inputs is in memory, and nothing about its outputs. That the outputs are `&`, `^` and `\|` is the contract `air.bitwise` of [chapter 2](02-trust-base.md), an assumption about the prover that is off by default. A rule of this check holds for every memory (`Rule.Sound`), so it cannot use a contract, and the claims have no place that would name one. And the typing gate of chapter 21 has no rule for these library functions. It would need the contract too: without it an output can be any felt, so it does not have the type `u8`. And the contract speaks only about the records of the builtin segment, counted from its base (`Chain`), while for the typing gate the pointer is any felt. So the claim must also know which record a pointer is at. `Provenance` of [chapter 2](02-trust-base.md) finds that, but no theorem connects it with the class of accepted runs |
| Enum arguments | Accepted under any name: an enum with two variants, where the second holds nothing and the first holds nothing or a value that the typing gate reads (`bool`, `Option<u8>`, `enum { A: (u8, u16), B }`), and an enum with three variants that hold an unsigned word up to 128 bits, a pair of that word, and nothing. Its form is read from the declaration (`variantAt`), and it is the form of the enum in `match_enum`. Every other enum is refused as an argument, for example three variants without payloads, `enum { A, B: u8 }` and `Result<u8, u8>`. So `match_enum` says little about enums in general |
| Values and `ref` parameters together | Refused, because the reader does not keep their order |
| Division, square roots and inverses | The result must be one that Sierra computed on the path, for a quotient up to signs, or a quotient of two constants |
| Panic results | Read only for the result types of the typing gate. `Result<u8, u8>` and every other enum whose second variant has a payload are not among them (`Option<u8>` is), and the reason of the refusal says so. A user type with the form of a panic result is refused as a result, also if it never panics. A function that can panic and takes arguments must take a range check first |
| The source fragment | Most corpus programs are refused by the reader. The reason is recorded for each |

The kernel cannot run the check for panic results: the type is found by a Keccak hash whose loops do not
reduce there.

## 24.8 Entry points of contracts

The checker above compares functions. An entry point of a contract is more: the compiler generates a wrapper that reads
the calldata, storage access, events and calls through dispatchers, and the code talks to Starknet. `hc-check
contract-source` compares the entry points of a contract **as they are written in Cairo** with the compiled class.

**This is experimental.** The reader of the source is trusted text. Four reviews before the release found thirteen sources that it accepted with the class of
another contract, and we found two more while we repaired the last two. The fourth review found no such source, but a way round the tool that makes the cross-check. They are repaired, and each is a test now. That the reader agrees with Cairo is tested and not proved, so there can be more. **A positive answer is no defence against
someone who writes the source to deceive you**, because the same person can also choose the class.

```sh
hc-check contract-source counter.cairo sierra.json casm.json cert.json costs.json class-entries.json --json
hc-check contract-source ... --contract NAME --json    # if the file has several contracts
hc-check contract-source ... --at MODULE --module MODULE FILE .. --json    # with components from other files
hc-check contract-source ... --official SIERRA CASM CERT COSTS ENTRIES --json    # the cross-check
hc-check contract-source ... --require NAME --json     # refused unless NAME is accepted
make test-contract-source                              # 24.8.4
```

**Use the cross-check if you have all files of the packages.** `--official` gives a second class: the one that the official compiler makes from exactly these files, with the edition and the settings of the build.
Then an entry point is accepted only if both classes do what our reader understood. A source that the reader misunderstands is refused, unless the official class does what the reader understood.
[`tools/cross_check_contract.py`](../../tools/cross_check_contract.py) compiles the files and asks for this. `cross_check` in the answer says whether it ran. Without it the meaning of the source rests on our reader
alone. `hc-check` does not check where the second class comes from. The tool adds `cross_check.build`: the contract, the packages, the edition, the `cfg` and the digest of the corelib of its build. **One edition is used for all
packages**, the one of `--edition` or else the oldest. If the official compiler does not take the files, the tool prints a note, `ran` is false, and the exit code is still 0 if the class agrees with our reading. **So use
`--require-cross-check` for a source from somebody else.** Also with the cross-check the answer is no defence against its author. It adds one thing: a source that our reader understands in another way than the compiler is refused. [Decision 0079](../adr/0079-components-from-source.md) has the reasons.

Without the cross-check it reads no output of the compiler about the source. Our reader derives the wrapper, the storage addresses, the
selectors and the layouts of events from the bytes of the file, and refuses what it does not know. The class is the
thing that is checked. No contract is known by name.

A contract can use components of other files and packages. `--at` gives the path of the module of the first file, and each
`--module` another file with its path, such as `openzeppelin_token::erc20 packages/token/src/erc20.cairo`. Whoever calls the checker says
which file is which module. The answer repeats every path with the SHA-256 of its file (`source_sha256`), so compare them.
The checker does not know the edition of the package, which decides what a file can use without an import, and the answer says so (`limits`). It is about the editions in which the
source compiles. Our own contracts are compiled with `2024_07`, and the examples of the compiler with its oldest one.

### 24.8.1 What had stopped the checker

These are the reasons that `counter_contract` of the pinned file `new_syntax_test_contract.cairo` was outside the checker
of 24.2.

| Part of the contract | What was missing | Now |
| --- | --- | --- |
| `#[starknet::contract] mod`, interface traits, `impl` with `#[abi(embed_v0)]`, `component!` | The reader for programs has no modules, traits, impls or attributes | [`Surface`](../../spec/HairyCairoSpec/Contract/Surface.lean), [`Parser`](../../spec/HairyCairoSpec/Contract/Parser.lean). The parser is not trusted: its tree must have the tokens of the file |
| `struct Storage`, `self.x.read()`, `self.x.write(v)` | Generated types and traits. The address is `starknet_keccak` of the name | An address and a typed conversion ([`Elaborate`](../../spec/HairyCairoSpec/Contract/Elaborate.lean)). `counter: u128` is one cell that is checked at a read |
| `component!`, `#[substorage(v0)]`, `#[flat]`, `impl X = a::Y<ContractState>;` | Generated structs, traits and wrappers, in several files | [`Project`](../../spec/HairyCairoSpec/Contract/Project.lean) follows paths through the files, and [`Unit`](../../spec/HairyCairoSpec/Contract/Unit.lean) gives each component names, storage and events of its own ([decision 0079](../adr/0079-components-from-source.md)) |
| `Map<K, V>`, `self.x.read(k)`, `self.x.entry(k)`, `self.x.write(k, v)` | Generated traits, and a chain of Pedersen hashes that is reduced to a base address | An address that depends on the keys: `slot` in `Action`. The hash stays a function that the claim names. A path keeps the hashes and the base addresses that the code computed, and an address of the source must be one of them |
| `get_caller_address`, `get_contract_address` | Pointers into the memory of the host | A system call of which the source reads one list. The code must follow the pointers to the same cells |
| Functions with `self` | System calls only in the entry point | Their bodies are put in the place of the call. `return` leaves only the function |
| `__wrapper__*` | Only in the output of the compiler | Written from the signature: withdraw gas, read each parameter, refuse calldata that is left, call the body, write the result |
| Calldata | A list of unknown length. Array arguments are refused in 24.7 | A list as a variable. A path knows only the cells that the code took ([`Source`](../../checker/HairyCairoChecker/Contract/Source.lean)) |
| `storage_read`, `storage_write`, `emit_event`, `call_contract` | No meaning in the source evaluator, no rule in the table | A request to a host and its reply, in the shape of [chapter 26](26-starknet-host.md) ([`Action`](../../spec/HairyCairoSpec/Contract/Action.lean)) |
| Failures: `'Failed to deserialize param #1'`, `'Input too long for arguments'`, the revert data of a system call, an overflow | Panic data as an array that can come from the host | Compared as contents of memory, word by word |
| `withdraw_gas` of the wrapper | The amount is not in the source | A parameter `price` of the claim. The checker reads it from the class and prints it |

### 24.8.2 The claim

The statements to review are `Act.Shows` in [`Action`](../../spec/HairyCairoSpec/Contract/Action.lean), `Contract.Runs` in
[`Entry`](../../spec/HairyCairoSpec/Contract/Entry.lean) and `Follows` in
[`Claim`](../../checker/HairyCairoChecker/Contract/Claim.lean). An entry point is **covered** if its row says `accepted`. Then:

- Take any frame that enters the class at this selector: any caller, transaction, contract address, calldata and gas. Take any
  accepted run of the CASM for it, in any memory and at any placement, whose replies keep the contract of the host in chapter 26.
- **With at least `10000 + price` gas**, the run makes the system calls that the source makes, in the same order and with the
  same arguments. It ends with the same returned data, or with the same panic data. What the source does may
  depend on the replies, and it is compared for every reply, also for failures.
- **With less gas** it makes no system call and panics with `'Out of gas'`. Below the entry charge of 10000 the call is
  turned away.

`compare_sound` proves this for the Sierra code from an accepted comparison, and `follows` puts it behind the class theorem
of chapter 26, so the claim **does compose down to CASM**. A row `sierra-only` means that chapter 26 does not cover the entry point,
and then only the Sierra part holds. The premises are those of
[chapter 26](26-starknet-host.md) and [the assumptions about Starknet](../assumptions.md#calls-of-a-contract). There is no new one.

**The address of an entry of a map is a Pedersen hash.** The claim says that it is the hash that the Pedersen builtin computes, `F.pedersen` of
[chapter 2](02-trust-base.md) with the same `F` as in the class theorem. That the builtin computes the real Pedersen hash is the assumption
`air.pedersen`, which the class theorem has too. The claim does not say that different keys have different addresses.

The trusted reading of Cairo gets larger: what the Starknet plugin generates is now written in `Elaborate`, `Project` and
`Unit`. The compiled checker computes Keccak, as before. The claim is about the files as they were given. It does not say that a
package manager would take the same files.

`Performs` of chapter 26 now also says that the loader gives the cells that the function declares. Without it,
the Sierra side could start with another number of builtins than the entry point has.

**Not in the claim:**

- That a run exists or ends. Only finished runs are compared.
- The amount of gas in a request and the gas that is left. A system call that runs out of gas is a failure in the reply.
- That `price` is a good one. A class that withdraws an absurd amount is accepted and always runs out of gas, so read
  `price` in the report.
- L1 handlers, and entry points of a component that the reader does not know. `unread` names such a component with the reason. `not_in_source` lists every entry point of the class
  that the source does not show, with its kind: external, constructor or L1 handler. `scope` is `every-entry-point` only if both are empty and every row is accepted.
- That the contract is correct. This compares two texts and proves no property of an application.
- That upstream's compiler gives the same code as `hc`. `contract-source` speaks about the CASM file that it gets.

[`hc certify --source FILE`](../certify.md#compare-a-contract-with-its-cairo-source) requires every entry point by default.
Use `--source-entry NAME` to require selected entry points. The comparison is experimental and contributes no release claim.

### 24.8.3 How it works

`walk` follows every path of the Sierra code of the entry point through all functions that it calls, on symbolic cells, with the rules of
24.3. It moves the source next to it. When the code makes a system call, the source must make the same one with
arguments that are equal under the facts of the path. The reply gives new variables to both sides. At a return the data in
memory must be the data of the source. There are no cut points, so an entry point with a loop or a recursion is refused.
The search is not trusted: `walk_sound` proves that an accepted walk covers every execution.

The fragment is small. Storage variables, parameters, event members and results can be `felt252`, `bool`, unsigned integers,
addresses and dispatchers. Storage can also have a `Map`, with one key, a tuple of keys or a map as its value, and `u256` in two cells. Events can have
members with `#[key]`, and the keys come in the order of the members. `Zero::zero()`, `is_zero` and `is_non_zero` need `use
core::num::traits::Zero`. Pure code between the system calls is the language of [chapter 20](20-cairo-source-semantics.md).
Constants are literals or other constants. `Bounded::MAX` works for unsigned types. A `ClassHash` can be a parameter or a member of an event.
Outside are the block and the transaction in the execution information, arrays and `ByteArray`, a `ClassHash` in storage or in a result, system calls inside `match`
or a loop, recursive functions with `self`, structs in storage, and generic code except in components. If the parser cannot
read the body of a function, only the entry points that use it are refused.

**Order.** The operands of a call, an operator or a struct are read at once, from left to right. An element of a tuple is a place, and it is read when the tuple is used: `(a, { a = 5; f() })` has
5 in front. [Chapter 20](20-cairo-source-semantics.md) has this rule, and the evaluator there follows it. Next to a system call the reader refuses a tuple if two of its elements
name the same mutable variable. A `return` in a field of a struct or an event is refused if another field follows.

**Types.** A number without a suffix gets its type from any place in the function. The reader solves the equations between types in a first run and builds the program in a second one, as in
[chapter 20](20-cairo-source-semantics.md). It reads the text behind an `if` once for each branch, so it first makes the types of both branches equal, and each reading gets the common type (`joined`, `joined_reads`). Text
that no run reaches, behind `return`, is read for its equations too. If the common type is not known when the text behind needs it, the function is refused. So `let v = if a { return 0; } else { self.v.read() };` is refused, and the
same with the two branches exchanged is not.

**One kind of wildcard has a checked expansion.** A contract can begin with
`use super::limits::*;` when its file has a single public inline module
`limits` containing only public literal constants. The module must be
nonempty. Names start with an uppercase letter. Values are plain decimal
literals in the range of `u8`, `u16`, `u32`, `u64`, `u128`, or the first
$2^{128}$ values of `felt252`. The expansion copies the types and literal
tokens into private bindings in the contract.

`Project.expandGlob_sound` identifies the unique supplier and accounts
for the complete text after the import. `literal_bindings` proves both
directions of the correspondence for the copied declarations. All names
in the resulting scope have to be distinct and pass the ordinary core
name and generic checks. The usual storage, impl and entry checks then
run on the expanded tree. A second glob, shadowing, a re-export,
an attribute on a constant, another file for the module or an opaque
declaration in the contract keeps the original refusal. This rule does
not infer which methods a trait wildcard brings into scope.

**What depends on a search is refused.** Cairo finds the impl of a trait by a search: in the module of the caller and its imports, in the module of the trait, and in the modules of the types among its
arguments. The reader does not repeat this search. It accepts only what cannot depend on it, and there are four such cases.

- *An impl that a component asks for*, as `impl Hooks: HooksTrait<TContractState>`. The trait stands in the component and has the state as its only argument. Every function on the way from the
  contract has a parameter for the same trait. And **all given files together have exactly one impl of it**, which stands in the contract, in the component, or is imported by the contract.
  Otherwise the functions that need it are refused. So are the ones with a condition on a trait that is not in the given files, except the next case.
  This count excludes an unresolved trait with a different last name and an impl that the parser cannot read. Cairo does not look for hooks in unrelated modules.
  In the contract and the component, `Project.scope` refuses such an impl, an alias of one or an import of one.
- *The condition `+Drop<TContractState>`.* `Drop` has no functions, so no run depends on the impl that Cairo finds. The compiler makes one for the state of every contract. The reader leaves the condition
  out if no given file has another impl of `Drop`, `Destruct` or `PanicDestruct` for any type, an import with one of these names, or text with one of them that the parser cannot read.
  A `derive` is no such impl. A condition with a name (`impl D: Drop<..>`), a negative one (`-Drop<..>`), and one on another type or trait are refused.
- *A constant that the contract chooses*, as `impl Immutable: ImmutableConfig`. The trait stands in the component, has only constants and has no argument. Then Cairo looks only in the module of the trait and
  in the one of the caller with its imports, and both are given. The rule is the one for hooks: one impl in all given files, in the contract, in the component, or imported by the contract, and
  every function on the way asks for it. The reader also checks the trait of every other impl and the target of every alias. Each must resolve or be recognisable as external to the project.
  An unreadable impl rules out the rewrite even in an unreadable module. For example, `use names::*;` could hide an alias of the trait behind another name.
  For `pub(crate) impl` without attributes, the reader can retry the declaration without the visibility prefix. The new tree must reproduce every remaining token
  and identify a different trait in the project. This check keeps an unrelated scoped impl from blocking `decimals` in OpenZeppelin. It grants no access to that impl.
  When the reader cannot exclude a second impl, it refuses only the functions that use the constant.
- *A dispatcher.* It has a meaning only if the module of its interface has nothing that the reader does not know. An impl of `Hash` there would change the key of a map.

No other type of the project can be a key, a stored value or a result. A struct can be an event only with its own `derive`.

**Components.** The body of a function of a component takes the place of its call, and its names keep the meaning of their own
module. Its storage variables have the addresses of variables of the contract, as `#[substorage(v0)]` says. An event has the
selector of the variant of the contract in front, unless that variant is `#[flat]`. `get_dep_component!` and `get_contract` are outside.

**Rewriting.** The two rules for `Drop` and for constants, and the next two, are in [`Rewrite`](../../spec/HairyCairoSpec/Contract/Rewrite.lean). It writes a declaration in another
way that `Unit` already reads, if the conditions hold. Otherwise the text stays, and `Unit` refuses who uses it. `readSource` does this, and `readSource_sound` says that the trees
in front of the rewriting have the tokens of the files. That a rewritten declaration means the same is trusted and tested, not proved.

- *A new class.* `starknet::syscalls::replace_class_syscall(x).unwrap_syscall();` as a statement of a function with `self` is the system call `ReplaceClass`. It has to stand in the body itself and not inside a block.
  The module imports `SyscallResultTrait` from `starknet`, and no given file has another function `unwrap_syscall`. A failure gives the panic data of the host. `ClassHash` has the range and the methods of an address.
- *A method with two meanings.* A contract often has an entry point `upgrade` and calls `self.upgradeable.upgrade(x)`. The compiler gives `self.upgradeable` the type `ComponentState<ContractState>`. It first looks for
  methods of this type. Only if it finds none does it follow `Deref` to the storage of the component. The reader requires `impl X = a::Y<ContractState>;`, which supplies a method for the state of the component.
  A second applicable method for that state causes a compiler error. The reader also checks the other impls in all files. Each competing method must take `ContractState` as `self`.
  A trait with `ContractState` as its argument can still have a method on the state or storage of a component, in which case the reader refuses the call.
  A trait generated with `#[generate_trait]` in the calling contract may have no type argument. Its receiver must pass the same check.
  Only a direct statement in the body of the contract uses the second name. Functions in the component keep calling the original method. If the contract makes no such call, the reader adds no second name.

The Lean theorems `Project.once_witness` and `Project.once_no_hidden` check uniqueness and exclude unreadable impls before the constant rewrite.
`Project.otherTrait_sound` establishes the token and resolution checks for scoped impls.
The one supported opaque destructor must match the complete empty `nopanic` body and a unique, unshadowed import of
`core::traits::Destruct` in that module. `Project.externalDestructor_sound` proves these conditions. The import still blocks
removing a `Drop` bound on the state. This distinction keeps the unrelated `decimals` method readable.
`namesakes_called` and `Project.two_receiver` establish the tests on calls and receivers. `renamed_keeps_both` proves that both spellings have the same body.
`contractOf_clean` proves that the rewritten project exposes no internal `$` marker in a refusal for a contract, entry point or component. These results concern the reader’s checks. They do not prove that Cairo resolves names in the same way.

**Names.** A mistake about the meaning of a name is dangerous. Whoever supplies a contract also picks the class, and can pick one that does
what the reader wrongly understood. The comparison would then accept it. So there is one rule for all places:

- A name is read in the module where its text stands. [`Scope`](../../spec/HairyCairoSpec/Contract/Scope.lean) has the names of one module.
  It is made only by `Project.scope`, which refuses the module if a name with a meaning is declared in it, is a generic parameter,
  or is imported from any path but its own. `use a::b as u128;` is such an import. `Scope.one_meaning` proves this for every scope, so for one module at a time.
- The names with a meaning are `meanings`: the types, traits, functions and variants of the corelib that the reader knows (also the ones of the prelude, such as `None`),
  the names that the compiler makes, and the macros. An import of everything (`*`) is refused, because it does not show its names.
- Types, constants and bodies reach the elaborator only through `Names.typed`, `Names.value` and `Names.body`. They ask `Names.reads` for every name in the text,
  and it refuses one that the module binds and the reader does not know. `Names.reads_sound` proves this. What the reader knows is a list that `Unit` makes, and that this list is right is not proved. To any other name the elaborator gives a meaning only if it is
  in `meanings`: `enumOf_known`, `structNamed_known`, `coreFn_known` and `integer_known`. No local variable can have a name with a meaning.
- A method needs its own trait in scope. If a trait of the given files has a method with the same name, a use of it is refused. All other imports must lead
  to a declaration in the given files, or come from `core` or `starknet`.
- `Project.step` is the only way from a module to a module inside it. Exactly one declaration of the parent may have the name, by itself or by an import, and it is a module without an attribute, except the one of a component or a contract.
  The declarations of a module are always found by such steps from the root of its package, also if a path has `super`. A file is accepted for a module only if they lead to `mod x;`. Only the
  file of the contract can stand alone, and then nothing outside of it has a meaning.

A module that breaks the rule is refused with everything in it. If it is the contract, that is the whole contract. What cannot be resolved is refused where it is used.

**The source must be valid Cairo, and this is not checked.** The claim is about what a source means that the official compiler accepts. The reader refuses some invalid sources,
such as two traits with one method or an enum of events without its `derive`, but not all. Compile the source with the official compiler if you did not get it from
someone you trust. The reader also takes `core` and `starknet` for the corelib of Cairo 2.22.0, and a file for one of these packages is refused.

**Attributes.** They decide which functions are entry points, and the compiler can leave some out without an error. It ignores
`#[external(v0)]` in an impl that has no `#[abi(per_item)]`, and `#[cfg(..)]` can remove an impl or a function. So the
reader has a closed list of attributes for each place in the contract, for the interfaces of the file and for the types that the
contract imports. Any other attribute there refuses the whole contract, and so does an entry point in an impl without
`#[abi(..)]`. In a component it refuses the component, and on a path through files it refuses the path. The lists are `exposure`, `checkItem`, `checkPart`, `checkType`, `checkConst` and `checkFile` in `Unit`, and `passable` in `Project`. An impl with `#[abi(embed_v0)]` gives all
its functions, and one with `#[abi(per_item)]` those with `#[external(v0)]` or `#[constructor]`.

### 24.8.4 Measurements

`make test-contract-source` runs [`check_contract_source.py`](../../tools/check_contract_source.py). The numbers for coverage and changed contracts are of 28 December 2026, the others of 27 December:

**Coverage** ([`coverage.json`](../../conformance/contract-source/coverage.json) has every entry point with its reason). The classes are
the 17 pinned ones of `cairo-lang-starknet` 2.22.0, and the sources are the files from which upstream made them.

| Contract | Entry points | Accepted down to CASM | What stops the others |
| --- | ---: | ---: | --- |
| `new_syntax_test_contract`: `counter_contract` | 4 | **4** | |
| `hello_starknet` | 2 | **2** | |
| `minimal_contract` | 1 | **1** | |
| `erc20` | 12 | **12**, with `transfer`, `approve`, `transfer_from` and the constructor | |
| `with_erc20` | 12 | **12** | |
| `with_ownable` | 5 | **5** | |
| `ownable_erc20` | 14 | **14** | |
| `mintable` | 16 | 15 | `mint`: a condition on a trait of the corelib, and `get_dep_component!` |
| `multi_component` | 17 | 15 | `mint` as above; `upgrade`: a condition on another component (`ownable_comp::HasComponent`), and `ClassHash` in storage |
| `upgradable_counter` | 5 | 4 | `upgrade`: as above |
| `token_bridge` | 7 | 4 | `EthAddress`, a call with named arguments, and an L1 handler |
| `account`, `circuit_contract`, `libfuncs_coverage`, `max_entrypoint`, `proxy`, `test_contract` | 21 | 0 | The reader refuses the file: an attribute of the contract, strings in double quotes, arrays of fixed size |
| All | 116 | **88** | |

So 7 of the 17 contracts are covered completely, and 28 entry points are not covered.

**OpenZeppelin.** `ERC20Upgradeable` of OpenZeppelin Contracts for Cairo 4.0.1, with class hash
`0x02dd4ae358341029b8f2d5a4dee3a36a9ae6a13aecf37a27c98754d57d0f9b3f`, is read from 25 files of 6 packages.
[Its folder](../../conformance/contract-source/openzeppelin/README.md) has the files and the class. **16 of its 19 entry points** are
accepted from the Cairo source down to CASM: `transfer`, `approve`, `transfer_from`, `transferFrom`, the ones that read balances, supply,
allowances and `decimals`, the five functions about the owner, and `upgrade`. Not covered are the constructor, `name` and `symbol`. They use `ByteArray`, whose code has loops, and the walk has no cut points.
It was 9 before the rules for `Drop`, for constants and for a new class. An earlier version accepted `decimals` and the functions about the owner without a rule for the search. This is the class from upstream's compiler.
The class that `hc optimize --contract` makes from it is accepted at the same 16 entry points (24.8.5).

**Changed contracts.** The tool makes 15 changes to [`counter.cairo`](../../conformance/contract-source/counter.cairo), among them swapped
operands, another storage address, a write left out, a write before a panic and two writes in the other order. The compiler builds
each one. The original source with the changed class is refused, and the changed source with the original class, both
at the changed entry points and only there. The changed source with its own class is accepted.
It makes 21 changes to [`token.cairo`](../../conformance/contract-source/token.cairo) in the same way, for maps, events, the caller and helper
functions: the keys of a map in another order, a wrong key, maps nested in another order, the halves of a `u256` swapped, a field of an
event left out, moved or no longer a key, another name of an event, an event left out or before the write, a constant or the contract in the place of the caller, a
test for zero left out or turned round, a helper left out, and the arguments of a helper swapped.
And it makes 19 changes to [`pool`](../../conformance/contract-source/pool/pool.cairo), a contract of ours with two components from another
package: a hook left out, moved or changed, another storage variable of a component, a call of a component left out, `#[flat]` left out or added, other names of
event variants, another constant, and a new class that is not checked, not set or set twice.
For OpenZeppelin it changes only the source, 25 times, and compares it with the pinned class: the keys of the allowance in the other order, an allowance that is
not spent, another balance, a check left out, an event with its parties swapped or not flat, another caller, an owner who is not checked, another number of decimals, and an upgrade by anyone, to zero, without an event or
before the check. Each is refused at the entry points that use the changed place and only there.
Another 14 changes leave the reader without an answer, and it refuses exactly the entry points that need one: a second impl for the decimals, also in a module that nobody uses, a trait of the same name, an impl of `Drop`
or one of `Destruct` under another name, `-Drop<..>`, a second method `upgrade` or `unwrap_syscall`, and another type as `ClassHash`.
The compiler cannot make a wrong wrapper, so [`wrapper.cairo`](../../conformance/contract-source/wrapper.cairo) is one written by
hand. It is accepted for the constructor. It is refused if it accepts calldata that is too long, does not check the
parameter, has another panic text or address, or returns a word: 7 changes.

**Entry points that the compiler leaves out.** The tool makes 4 sources that compile without an error to a class with fewer
entry points than functions that look like one: an impl without `#[abi(per_item)]`, and `#[cfg(test)]` on an impl, on an
external function and on the constructor. The reader refuses each source, with its own class and with the class that has all entry
points. With `#[abi(per_item)]` the same contract is accepted completely.
The suite also checks 29 valid sources with constructs that the reader does not know, such as `#[rename(..)]` on a storage variable, a
method `is_zero` of the contract itself, or `#[cfg(test)]` on a file, a component, a hook or an export.
Each is refused with its reason at exactly the entry points that use it, with its own class and with the unchanged one. If the construct can change every entry point,
all are refused. The suite checks that the compiler and the reader reject 10 more, such as a second impl for the hooks or for a constant of a component.
Three more changes of `pool` give a function of a component the name of an entry point, and all entry points are still accepted.

**Names with another meaning.** [`check_contract_names.py`](../../tools/check_contract_names.py) takes each name that the reader knows and each place where a source can use it: the contract, a component, the file of
an interface, the module of an event, a module of constants, a parameter, a local variable and a generic parameter. There it gives the name another meaning, by a
declaration, by `use .. as`, by `use` of everything or by a trait with the same method. That makes 9810 sources. The official compiler rejects 6963 of them, and
1924 do what the unchanged contract does. The other 923 do something else. The reader refuses 918 of them and accepts 5, each only with its own class. No
source is accepted with the class of the unchanged contract if it does something else. The reader accepts 200 of the 218 unchanged contracts, so a refusal there says less for the other 18.
Seven more sources were found in a review, and an earlier version accepted them with the wrong class. They are refused, and so is the unchanged contract with their class.
[`names.json`](../../conformance/contract-source/names.json) has the result of every source. The test compiles one in 40 again, and gives the reader all those that do something else.
This is a search with a fixed list of declarations. It does not prove that no other source is misread.
**20 of its 77 groups show nothing**, because the compiler rejects each of their sources or makes the same class: the 12 groups about methods, and the impls of `Add`, `Bounded`, `Deref`, `Event`,
`Into`, `PartialOrd`, `StorePacking` and `Zero` for types that already have one. The tool lists them (`SILENT`) and fails if the list is wrong.

**Sources that were misread.** [`misread`](../../conformance/contract-source/misread) has the four sources of the second review, for the order in a tuple, two searches for an impl and the hash of a key.
Each is refused with its own class and with the class of what the reader once understood. So are three for the second fault of the third review, a module that is there twice. Four are for its first fault: the type of a number that comes from another
branch, and one from text that no run reaches, which we found during the repair. The reader understands these now: it accepts each with its own class and refuses it with the other one.
A last one has an L1 handler and a component that the reader does not know, and the answer names both.
[`branches.cairo`](../../conformance/contract-source/branches.cairo) has 12 more functions with such numbers. All are accepted, and their calls agree with the class.

**The cross-check.** The tool gives each file to the compiler at the place of its module, and nothing else. The fourth review found module paths for which a later file took the place of the contract, so the answer spoke about a class
of another file. Now two modules never share a file, also not on a system that ignores upper and lower case, and the tool compares the digests of the files after the build with those of the answer. The test gives it such paths, and each has to be an error.
It also has a file with two contracts, which the tool finds by their path. The compiler cannot make a class that differs from its own source, so the tool gives the classes of the 21 changes of `token.cairo` in the place of the official one. Each time exactly the changed
entry points are refused with the reason `cross-check`, and the others keep their answer. An official class with one more entry point takes away `every-entry-point`, and one that the checker refuses takes away everything.

**Random contracts.** [`check_contract_random.py`](../../tools/check_contract_random.py) writes random contracts in the language that the reader accepts: nested blocks with assignments, reads,
writes, events, tuples, `match`, early returns, `?`, helpers with `ref`, numbers without a suffix whose type comes from another branch or from text behind, maps with every kind of key, conversions, `u256`, and a component with hooks whose impls stand in random modules. Some contracts are a file of a package with several modules,
and some of these modules are there twice, one of them with an attribute that removes it.
The official compiler compiles each one, and the reader compares it with **its own** class. A source that is misread is then refused by the comparison (`sierra:`), unless the class does by chance the
same. The evaluator of the source also gets three random calls for each entry point, and every system call and result must be the one of the class.
On 27 December 2026, 1600 contracts from seed 10 gave this. The compiler rejects 350 of them. The reader refuses 197 as a whole, because a module is there twice or has an attribute. The other 1053 have 9316 entry points: 8445 are
accepted, 843 use something that the reader refuses, and the comparison refuses 28, each for a limit in the table below. All 25419 calls agree, and 14800 of them return.
An earlier run with the same seed led to the rule on a `return` in a field of a struct (24.8.3).
On 28 December the generator also learned a constant that an impl gives to a component, with the impls in random modules, and conditions on `Drop`. Then 400 contracts from seed 10 had 127 with such a constant.
The compiler rejects 124 of the 400. The other 276 have 2223 entry points, also counting 46 contracts that the reader refuses as a whole. Of these entry points 1820 are accepted, and the comparison refuses 3, each for a limit in the table. All 5469 calls agree.
The search fails if a call differs, or if the comparison refuses for a reason that is not one of these limits of the walk. The tool compiles a function for each limit, and shows that it is refused and that its calls agree:

| Limit | Example |
| --- | --- |
| A quotient of a constant | `0_u128 / x` |
| A quotient of a number and itself | `let a = x / x; a * a` |
| A sum in a product of `u256` | `(x + 1) * (x + 2)` |
| A number from a constant that is not reduced | `((-1_felt252) * (-1_felt252) + 0).try_into()` |
| A product of a product, or of constants, in `u256` | `x * x * x`, `3_u256 * 5_u256` |
| A number or a `u256` from a negative constant | `(-1_felt252).into()` |
| `?` in a function with `self` | `let y = odd(x)?;` in a helper |
| A loop | `while i > 10 { i -= 1; }` |
| A map with the key `()` | `Map<(), u128>` |
| `&`, `\|` and `^` on integers and `u256` | `x & 3` |

The random contracts have nothing of the last four rows, so the search says nothing about how the reader reads them.

The rows about products, negative constants, a quotient of a number and itself and the key `()` can give the same reason as a misread source. They count only for an entry point with such an operation, and for these only the calls say something (439 of them).
**Would it have found the known mistakes?** We gave it the reader as it was before the second review. The first version of the generator did not find the mistake about tuples in 400 contracts, because
it almost never changed a variable next to its use. The next version does this often. It showed two misread entry points in 300 contracts when only the repair for tuples was undone, and with the whole
old reader calls differed in 20 of 500 contracts, most of them for the hash of a key. For the two mistakes about impls we then had to teach it the shape. After that it found the impl for another type in
3 of 1400 contracts, and the impl that Cairo finds in the component in one, together with an impl for another type. So the search finds these four, but we knew them when we wrote it.
The version before the third review had no plain numbers and no modules that are there twice, so it could not find the mistakes of that review. We taught it both shapes. Then we undid one repair at a time, for 500 contracts each: calls differed in
11 contracts without the common type of two branches, in 3 without the rule about modules that are there twice, and in 10 without the reading of text that no run reaches. That does not say that the search
finds other mistakes, above all other ones about where Cairo looks for an impl. One of our rules, on a field with a `return`, came from it and not from a review.
`make test-contract-source` runs 24 of these contracts with a fixed seed. A random search finds faults and does not show that there are none.

**Runs.** The testing host of cairo-lang-runner runs sequences of calls on one state, with much gas and at `10000 + price`
and one below. The evaluator of the source (`Act.run`) makes the same calls on a storage of its own. Every system call, reply
and result is compared. This is a comparison of concrete calls and no proof.

| Contract | Calls | That return | System calls |
| --- | ---: | ---: | ---: |
| `counter.cairo`, ours | 76 | 33 | 65 |
| `counter_contract` | 71 | 31 | 97 |
| `erc20` | 104 | 47 | 246 |
| `token.cairo`, ours | 56 | 29 | 124 |
| `hello_starknet` | 12 | 8 | 14 |
| `pool`, ours | 56 | 22 | 147 |
| `branches.cairo`, ours | 189 | 78 | 199 |
| `ERC20Upgradeable` of OpenZeppelin | 78 | 35 | 209 |

The storage addresses of maps are part of the comparison, so the tool computes the Pedersen hash itself. The constructor of
`ERC20Upgradeable` is not compared. Its writes are taken from the run and are the state in which the other calls start.

Every accepted entry point returns in some run. `decrease_counter` calls another contract, and the runner knows only one class. So the
other contracts are instances of the same class, where one more row of the entry table sends `decrease_allowed` to
`get_counter`. The code of the class does not change. With a counter of 1, 0 or 2 they answer `true`, `false` or no `bool`:
`decrease_counter` subtracts, writes and emits, or returns without a write, or panics. It is also called where the other
contract does not exist, and with an amount that is too large.

The claim is about something for this class: `check_contract_class.py --class counter_contract.contract_class.json --scenario`
replayed one finished run of each of its four entry points, and one with calldata that is too long. Each met the premises of
the class theorem. Three of the four returned. `decrease_counter` panicked, because the other contract did not exist there.

#### Metadata and the constructor

The three remaining selectors have three linked checks.

* **For arbitrary arrays in the model**, [the codec](../../spec/HairyCairoSpec/Contract/ByteCodec.lean) proves the exact
  accepted wire representation, including the unconsumed calldata suffix. [The constructor parser](../../spec/HairyCairoSpec/Contract/ByteArguments.lean)
  consumes two arrays, both limbs of the supply and two addresses. [The cursor](../../spec/HairyCairoSpec/Contract/ByteLayout.lean)
  advances by one full word even on a carry from offset 255. [The storage reader](../../spec/HairyCairoSpec/Contract/ByteStore.lean)
  returns an array precisely when the required cells hold its representation. [The journal](../../spec/HairyCairoSpec/Contract/ByteJournal.lean)
  accounts for later writes to the same address. It assumes no hash separation. [The behaviour](../../spec/HairyCairoSpec/Contract/ByteMetadata.lean)
  gives the ordered requests of successful deployments and getters, and witnesses that both can return.
  [The length proof](../../spec/HairyCairoSpec/Contract/ByteBounds.lean) shows the model always has an answer
  for calldata up to 65,536 cells. Parsing any accepted input of that size already bounds both byte counts.
* **For the pinned source**, [the route check](../../spec/HairyCairoSpec/Contract/BytePaths.lean) requires ten parsed
  methods. It compares the initializer, ownership transfer, mint, update and both mixin and component getters with
  their expected declarations. It checks the component bindings, storage and event fields, empty hooks and panic
  constants. [The wrapper interpreter](../../spec/HairyCairoSpec/Contract/ByteProgram.lean) lowers the actual constructor,
  ERC20 initializer and four getter bodies. It follows their argument order, field writes and forwarding calls.
  [The helper interpreter](../../spec/HairyCairoSpec/Contract/ByteEffects.lean) extracts the pending-owner reset,
  owner read and update, event and both credits from the other four methods. The mint wrapper supplies a literal
  zero sender and checks that the recipient is nonzero. This selects the supply addition and the recipient balance
  addition in `update`. The checker verifies both storage destinations and the matching read, key, operand and
  addition for each. It recomputes the selectors of `ERC20_balances` and `Transfer`. This interpretation of
  `update` covers minting only. ABI checks, checked arithmetic, storage and the host use the operations of the
  reference model. The script and model agree as partial functions on arbitrary inputs and initial storage.
  This includes cases where both decline an oversized byte count. The constructor is total within the
  65,536-cell calldata bound above.
  [The source binding](../../checker/HairyCairoChecker/Contract/ByteSource.lean) proves that the script and selector reader
  use the same syntax trees, with the tokens of the supplied files. It checks the selector sets in both directions,
  including the constructor kind, and rejects duplicate selectors, unread components and any L1 handler on this preset.
  [The complete roster check](../../checker/HairyCairoChecker/Contract/ByteCoverage.lean) requires the exact 19
  method names and kinds. For the same source files and code image, all 16 methods outside the script must pass
  the general source comparison down to CASM. A Sierra-only answer fails the check. Removing the class answers
  must produce the missing CASM evidence diagnostic. `Coverage.tables` relates the two dispatch tables to those
  source entries in both directions. For two images checked against the same files, `Coverage.crossed` gives the
  same script for the three metadata paths and the same source action for each ordinary method, with independent
  entry prices. The two forms of evidence keep their separate requirements.
* **For specific executions**, `make test-openzeppelin` runs [the metadata cases](../../tools/check_oz_bytes.py) on both the
  original and optimized classes. [ByteWitness.verify](../../checker/HairyCairoChecker/Contract/ByteWitness.lean) checks
  the selector, entry, placement and machine execution. It requires every public cell and every CPU read
  to be present in the proposed memory, including words with value zero.
  [Concrete.Checked.firstReturn](../../checker/HairyCairoChecker/Starknet/Concrete.lean) gives the same
  first return, step count and final registers on any extension of that sparse memory.
  The additional check in `Concrete.observe` reads the System records, referenced spans and return values
  directly from the sparse memory. `Concrete.read_extension` proves that a successful read gives exactly
  the same trace, data and gas on every extension. The builtin and price rules still apply to the selected
  completion. A different completion could violate those rules.
  [ByteReceipt.check](../../checker/HairyCairoChecker/Contract/ByteReceipt.lean)
  checks the same calldata, exchanges and ending against the behaviour, replays gas and replies on the testing host,
  and applies commit or rollback. A later getter starts in that resulting world. For **each frame**, `Verified.fromSession` derives a
  [Sierra execution](../../checker/HairyCairoChecker/Starknet/ReplyWitness.lean) with the **same trace and outcome**,
  settlement and a bound of 2^48 machine steps. `ByteSource.Certificate.observe` also relates that execution to the
  script from the supplied files, on the same exchanges, ending and committed world. It identifies the selected
  declaration in the source reader by its name, kind and selector. `Coverage.replay` combines these results.
  Every extension yields the same script execution, Sierra outcome and committed state when the result is
  decoded at the first return. The [history checker](../../checker/HairyCairoChecker/Contract/ByteCoverage.lean)
  uses one set of source files, one class, one host and the same builtin functions across a finite sequence.
  It derives each next world from the previous checked record and rejects a missing result or a failed check.
  A checked panic continues from the rolled-back state.

[The state theorems](../../checker/HairyCairoChecker/Contract/ByteWorld.lean) apply to **every successful receipt**.
A getter preserves the whole world. A deployment commits exactly the ownership writes, both metadata fields and both
limbs of the supply and balance, and appends the two events in order. `readback_iff` characterizes exactly when both
fields can be read back from that world. It checks the last write to each required cell, including possible collisions
with addresses written by the mint. For a successful constructor followed by successful `name` and `symbol` calls
at the same address, `checked_readback_iff` applies that criterion to the actual returned data of the three linked
receipts. Both getters leave the deployment world intact.

The ordinary checker can lose the bound on gas after a syscall. In the metadata paths this prevents typing a later
withdrawal, for example at statement 4288 of the original class. The replay starts at the frame's actual System pointer.
[The chain check](../../checker/HairyCairoChecker/Starknet/ReplyChain.lean) follows every next record and requires an
answer with at most the request gas. It rejects a garbled reply or an extra record after the fuel runs out. For a memory
passing this check, guarding replies by that inequality preserves all returns and all ill-typed executions.
[The typing proof](../../checker/HairyCairoChecker/Starknet/ReplyTyping.lean) uses this bound and exact prices for
withdrawals and refunds. A [search](../../checker/HairyCairoChecker/Starknet/ReplyProposal.lean) proposes prepaid
amounts for functions and loops. The checker verifies every reachable successor, including recursive calls, and checks
that the initial gas bound leaves space for the proposed credit. The getter runs also pass this check with a table
that admits any initial gas below 2^64. The guarantee about replies applies to the actual checked memory.

The constructor needs a further invariant at statement 5483 in the original image. The number of full words accumulated
by the deserializer must fit a `u32` before multiplication by 31. The field subtraction in `array_len` gives no bound by
itself. [A span annotation](../../checker/HairyCairoChecker/Starknet/Span.lean) tracks both pointers from `array_new`,
through appends and the recursive call, across success and failure variants, and into the storage writer. At loop entry,
the field distance plus the activation's gas bound is less than 2^32. An append can increase the distance by one.
The next call must keep at least one unit of gas in the caller to re-establish the invariant. The check uses
the same debit as the ordinary gas proof. Returning the array retains the strict length bound.

[The span checker](../../checker/HairyCairoChecker/Starknet/SpanTyping.lean) verifies each write to an annotated variable,
including moves and temporary stores. Function and variable numbers only propose annotations. It checks both branches
of the conversion of the byte count back to a `u32`. [The replay session](../../checker/HairyCairoChecker/Starknet/SpanWitness.lean)
requires the post-entry gas counter plus the proposed initial gas credit to be **less than 2^32**. The test starts with
100,000,000 gas. It checks each frame's counter directly. The ordinary class theorem and source comparison keep their
original requirements.

[The dispatch proof](../../checker/HairyCairoChecker/Starknet/SpanClass.lean) checks **all 19 entries** together on
each class. Both the constructor and external table have distinct selectors within their group. Every entry needs its
signed function, offset, widths and pointer plans. The entry decision agrees for every selector, including an unknown
one. For calls admitted at up to 100,000,000 gas **after** entry, the same table applies to every smaller counter.
Given an accepted machine run from a finite memory, conforming replies and the checked System chain, the Sierra
class then gives the same calls and outcome with settlement and the step bound. A refusal before entry needs no
chain. This theorem is conditional on the gas ceiling and memory check. It does not establish a source comparison.
The metadata receipt check has further restrictions. The model excludes internal gas withdrawal failures.
For getters with empty calldata and a stored length below 2^32, the checker refuses a trace with fewer
exchanges than the declared number of full words, even on an early failure.

The table records the full replay with sparse CPU reads **before** the addition of the sparse
result check and the finite history checker. Each image ran the same 50 scenarios, including a name
of 512 full words followed by 30 pending bytes. Two of the changed witnesses deleted zero-valued
words from the code and stack. Separately, 12 edits to the actual Cairo files exercised swapped
arguments, wrong fields, a different mixin, a changed mint call, bad credit arithmetic and altered
event keys. Each edited file set still parsed and failed the route check.

| Image | Frames | Sierra executions | Panics | Checked steps | Changed witnesses refused |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original | 87 | 87 | 37 | 290,830 | 16 |
| Optimized | 87 | 87 | 37 | 290,553 | 16 |

A separate Lean test of the sparse result reader accepted three intact examples and refused all
59 single-word deletions. They cover an event, a failed storage read and execution information,
including payloads behind pointers and the final return or panic data. The history test also
requires rejection of two valid getter witnesses placed after the wrong deployment. One follows
a commit, the other a rollback. These checks are outside the counts in the table.

The test VM can start its price table in the last two unused output cells of a Poseidon record. The test proposes
a new placement of the table, completes the record and checks the resulting execution against the original observations.
It computes finite Pedersen and Poseidon tables in Python. The proofs use the corresponding builtin functions as parameters.
The wrapper interpreter uses a specific model of the called operations. The proof about those wrappers does not derive
full Cairo or corelib semantics. The replay does not establish compiler correctness or that all possible executions implement
the model. The general source comparison above still excludes these three methods.

### 24.8.5 From the source to optimized CASM

The claim of 24.8.2 is about the class that you give, and that can be an optimized one. The checker compares the optimized Sierra with the source itself. So a
property that is proved once for the source of an entry point holds for the CASM at each entry point whose row is accepted, and no proof about the optimizer is needed.
[Decision 0080](../adr/0080-source-to-optimized-casm.md) says why this way was chosen.

[`Contract/Calls`](../../checker/HairyCairoChecker/Contract/Calls.lean) states it with the calls of [`Calls/Call`](../../spec/HairyCairoSpec/Calls/Call.lean), as in
[State a property of a contract](../guide/properties.md):

```lean
theorem Link.carry (l : Link p c b P e) (listed : l.gap = none) {φ : Calls.Property}
    (proved : ∀ a, e.act = .ok a → ∀ H, Small H → ∀ call, call.WellFormed → Allows P a H call → φ H call) :
    Keeps p b e.make e.selector φ
```

- `l` and `listed` say that the row of the entry point `e` is `accepted`, for the Sierra program `p` and the class `b`.
- `proved` is about the source alone. `Allows` says that the source shows this call, or that the call ran out of gas before its first request. `Small` says that each hash is
  a word.
- `Keeps` is the result. Take any frame that enters at this selector, any placement, and any memory of an accepted run whose replies keep the contract of the host. Then
  the run is a well-formed call with the property. A frame with less than 10000 gas is turned away, and that is no call.

The premises about a run are those of 24.8.2, which the row lists as `premises`. They are not those of
[the comparison with the original](../guide/properties.md#the-premises-about-a-run). The theorem does not say that a call ends, that a run exists, or how much gas it uses. That the text means what the
reader says is tested and not proved, as in all of 24.8.

One accepted entry point is enough for the result `accepted` and exit code 0. So look at the rows, or name the entry points that you need: with `--require NAME`, which can be
repeated, the answer is `refused` unless every entry point with this name is accepted, and there is one. A broken class can have an accepted answer. The test has a class whose
transfers subtract the wrong way round: compared with itself as `--original`, it gives exit code 0, and `transfer`, `transfer_from` and `transferFrom` are refused.

A property cannot speak about the block or the transaction. `answerIn` drops ten of the eleven lists of the execution information, and only the caller, the contract and the
selector stay.

**The original class.** `--original SIERRA COSTS SIGNATURES` gives the program from which the class was optimized. Then the same Sierra, CASM and certificate must also pass the
check of [chapter 25](25-improvement.md), and if they do not, no entry point is accepted. `original` in the answer has the result: `accepted`, `refused`, or `not-run` if an earlier
check failed. This adds that the CASM never costs more than the
original, under the premises of that chapter. `Link.carry_optimized` has both parts. The comparison goes by function ids and does not look at the entry points of the original class. The part about the source does not need it.

**OpenZeppelin.** [`Contract/OpenZeppelin`](../../checker/HairyCairoChecker/Contract/OpenZeppelin.lean) proves that the source of `transfer`, `approve`, `transfer_from` and `transferFrom` runs
the [summaries](../../spec/HairyCairoSpec/Calls/Erc20.lean). The proof is about a copy of what the reader gives, and each run compares the copy with the source. A row
with this source has the name of its summary in `summary`, and `summarized` is the theorem. `transfer_only_balances` is an example: `transfer` writes nothing but balances, in every finished call of the CASM. An
accepted row without `summary` has another source text. It does not say that something is wrong.

`hc certify NEW --original OLD --source FILE` runs this command on the files that it checked, and
[puts the answer into its report](../certify.md#compare-a-contract-with-its-cairo-source). The options `--source-entry`, `--source-contract`, `--source-at` and `--source-module`
stand for `--require`, `--contract`, `--at` and `--module`. There is none for `--official`. To run the command yourself, take the files that `-o DIR` writes. `class-entries.json` has all
three lists of entry points. A version of `hc` before this option left `l1_handler` out. `contract-source` refuses such a file, because a missing list is not an empty one. `make test-openzeppelin` runs [`check_source_calls.py`](../../tools/check_source_calls.py):

- The original and the optimized class are accepted at the same 16 of 19 entry points.
- A broken class on one side, a changed source, the optimized class of another contract, and entry points that are missing, exchanged or unknown are refused at the entry points
  that they change. If the comparison with `--original` fails, every entry point is refused.
- Seven finished runs of the optimized class, from the runner of cairo-lang 2.22.0, meet all premises of `summarized`. Compiled Lean checks this (`Keeps.shown`), and not the kernel. So the theorem is
  not empty for `transfer`, `approve`, `transfer_from` and `transferFrom`.
