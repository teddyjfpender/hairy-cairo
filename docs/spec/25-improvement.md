# 25. Programs that never cost more gas

`hc optimize --contract` keeps a rewrite only at the call sites where a checker shows that the new
program never costs more gas than the old one, on any path, up to the point where the old program
runs out of gas. After that point the claim says nothing about cost: the new program may run on and
use more. `hc-check optimization CERT --costs OLD NEW` gives the verdict on the whole chain of
rewrites and `hc-check sierra-improves` on one pair of programs.
`HairyCairoChecker.Improve.improves_sound` is the Lean theorem behind both, and
`HairyCairoChecker.Optimization.check_improves` ties the first to it. `--allow-dearer` turns the
comparison off. [Chapter 27](27-optimizer.md) describes the engine.

## 25.1 The claim

For the old program `p` and the new program `q`, the theorem gives two relations from
`spec/HairyCairoSpec/Improve/Relation.lean`.

- `Cheaper` covers every accepted run, including runs of a dishonest prover. Each run of `q` has a
  run of `p` with the same requests, replies, ending and data. At each request, each reply and
  the end, `q` has at least as much gas as `p`. The comparison stops where `p` lacks gas: it fails
  a withdrawal, or a called contract reports that it ran out of gas. After that point `q` still
  does only what `p` could do with enough gas.
- `Realizes` covers the reference prover. Each honest run of `p` that does not lack gas is also a
  run of `q`, with at least as much gas throughout.

Both hold for all arguments, budgets, builtin prices and hosts, and for each meaning of the
operations that the verifier does not interpret. Improvements compose (`Cheaper.trans`,
`Realizes.trans`).

The verdict says so in each place where it appears. `hc-check` prints

    never costs more in value-level Sierra up to where the old program runs out of gas (38 entry points, ...)

and a line of JSON with the fields `claim`, `semantics`, `until`, `entries` (the function ids of the
entry points that were compared) and `theorem`. The report of `hc optimize --contract` copies that
object into `never_dearer`. For Cairo source, its field `not_compared` has the names of the entry points that are not in
the comparison, because they need a builtin before they withdraw gas. For Sierra it is `null`: there, the caller lists the
entry points.

**The exception.** Where `p` runs out of gas, `q` can run on. It can then succeed, make requests that
`p` never reached, or fail later and use more gas than `p` did. "Never costs more" in this
repository always means up to that point. [350 probes](../../bench/contracts/REPRICE.md#low-budgets) at tight
budgets show it: 231 failed in both programs, and 28 of those used more gas in the new one, for
example 702,217 in place of 10,000. In 24 of the 28 the effects before the failure differ too. A
program for which that matters should keep the original charges.

## 25.2 What the claim is about

The subject is the meaning of Sierra on values, in `Improve/Values.lean` and
`Improve/Operations.lean`. Two links are still open, and a receipt must not suggest otherwise:

1. from this meaning to the Sierra that a class carries, whose names `Improve/Read.lean` interprets
   and whose type rules this checker does not check;
2. from Sierra to CASM. The lowering proofs of this repository cover their own claims. [Section
   25.6](#256-from-the-casm-of-the-new-program-to-the-old-one) joins the two, under premises about
   the run. No receipt uses it yet.

The price of each gas statement comes from the solver in `Gas/Solve.lean`, with local costs from
the table of `hc-oracle gas-costs`. The entry points are the functions in the price file. The
prices of each builtin stay variables, so two paired gas statements have to use the same counts of
builtins.

One premise is about the host: `Lossless` says that a contract that is called with more gas answers
the same and returns the extra gas, unless it had run out. A callee can violate it by reading its
own gas. The premise is an argument of the theorem. It is needed because a request hands over all
the gas that is left.

A program that can read its remaining gas in any other way is refused. In 2.22.0 these are
`get_unspent_gas`, `get_available_gas`, `gas_reserve_create`, `gas_reserve_utilize` and the coupon
operations. A reserve is refused because its creation branches on the gas that is left: with more gas
a program can take the other branch and give another answer.

`felt252_dict_squash` gets 4,050 gas back for each repeated access. The model adds an unknown
amount to the wallet there (`Decl.squash`) that depends on the operands alone, since the dictionary
contains the log of its accesses. Both programs squash equal dictionaries, so they get the same
amount.

`hc-oracle libfuncs --gas` finds each libfunc of the pinned compiler that has the gas counter in its
signature. `tools/check_improvement.py` requires that the reader refuses all of them, except system
calls and the four that it models: `withdraw_gas`, `withdraw_gas_all`, `redeposit_gas` and
`felt252_dict_squash`.

The claim covers the functions in the price file and what they call. The checker refuses a pair if
other code changed: a function that no listed entry point reaches, and everything that it calls up
to the next listed entry point, has to be the same in both programs (`Improve/Cover.lean`). So a price file
that leaves out an entry point does not hide a rewrite. The new program may have more functions.
This is a check on the input, without a theorem.

## 25.3 The checker

An untrusted builder walks both programs in step and proposes a graph
(`checker/HairyCairoChecker/Improve/Build.lean`). A node pairs a statement of each program and
records:

- which variables of each program hold which values. Values are numbered, so two variables with one
  number are equal, within a program or between the two;
- ranges for the limbs of a value, and names: this value is a constant, a struct of those values, or
  the result of this operation on them;
- calls that only one program has opened, which is how an inlined body meets its call;
- the least amount by which the new wallet is ahead, and the same at the return of the function. It
  has one entry for gas and one for each builtin with its own price, compared entry by entry
  (`Improve/Lead.lean`), so the result does not depend on those prices;
- the next move: the same operation, the same call, a replaced call, a return, a step of one
  program alone, a line, or a refund that only the new program makes.

One program may step alone in these cases (`Improve/Names.lean`):

- The step only moves values, or makes a constant, a struct or a variant.
- It computes a value that already has a name: a hash, a short division (`u128_safe_divmod` and the
  other integer types) or a bitwise operation. So the new program may drop the second one on equal
  operands, but not the first. A wide product cannot be dropped this way, since its result counts only after
  a later check.
- An equation gives its outcome (`Improve/Equations.lean`). After `a - b` without borrow, `(a - b) + b` does
  not overflow and gives `a`. The names of the operands contain the first operation and its branch. An
  equation is a statement about one operation with its proof, for all values. `Rules.library` has
  those that the checker uses, and the theorem holds for every other list.
- It takes a struct apart that was built before, or it matches on or negates a variant that a name describes
  (`Improve/Shapes.lean`). The match has one way out then, and the other ways are not compared.

The builder first compares equal matches with each other. If that fails it tries again and lets
each program pass its known matches alone. Classes with the same name count as one class, so it does
not matter which of them a node uses (`Node.fits`).
[Chapter 29](29-same-behaviour.md) uses the same graph to compare behaviour without gas.

A line is a short straight piece of each program (`Improve/Line.lean`). The checker runs both on
symbols and requires equal values and equal conditions: if one can finish, so can the other. It
writes a division of a `u256` by a constant as long division, limb by limb, which is a theorem
(`longDivision_sound`), and uses ranges to remove reductions modulo the prime.

`Improve/Graph.accepts` checks each node with its successors. A withdrawal may cost more than before
only by the amount that the wallet is ahead. At a request and at the return of an entry point that
amount must not be negative. `Improve/GraphSound.accepted` proves that an accepted graph gives both
relations, including for loops and recursion.

A replaced call needs a law, which is a proof that two decision trees agree under stated ranges
(`Improve/Laws.lean`). There are 15, for a wide product with
short or equal operands, in limbs or in the field. The checker
runs each replaced function symbolically and compares the tree with that of the law. A product
claim counts only after the statement that checks it, because a prover can choose any product
before.

## 25.4 Refused sites

The search starts with all sites of a rewrite and splits the set while the checker refuses it. Each
candidate is compared with the original program. A site that can cost more on one path is dropped
and reported on standard error. Its savings on other paths do not count.

`hc verify` takes the programs and witnesses from the bundle, derives the prices of the entry points
from the original program again and asks the checker once. It runs no rewrite.

The checker covers all rewrites except `tail`, which needs `--allow-dearer`.

### Division by a constant

`u256_safe_divmod` proves a product with a divisor that may have any value.
`divisions` replaces it where the divisor is a constant below `2^122`, or such a constant
times `2^128`. Two short divisions of bounded integers do the same, one is enough for a multiple of
`2^128` or a dividend of one limb, and none for `2^128` itself. If a mask and a shift divide the
same value, both take their half from one division. The rule is the line above. The pass has no
structural certificate, so it cannot be used with `--allow-dearer`.

The new program declares types of bounded integers. `hc-oracle class-repack` accepts new types and
declarations that only compute values with `--compute`.

### Equal hashes and storage addresses

`reuse` keeps the result of a Pedersen hash, a Hades permutation or a storage base address
for later computations with equal operands in the same function
([ADR 0054](../adr/0054-reuse-hashes.md)). The rule is the step of one program alone: the new program
drops the second computation because its value already has that name. The name survives joins and the
end of its operands as long as some value still stands for each part. Requests keep their order,
number and operands, since the graph pairs each one.

### Constants and repeated operations

`known` replaces an operation on constants by its outcome, and `again` one that has already run on the
same operands. Both are steps of one program alone. Here an operation may have several branches: the
new program goes on at the branch that the operands fix. For constants, `Decl.folded` computes the
branch and the results in the checker, and `Names.constants` also names constant members of structs.
For a repeat, `Decl.again` finds them among the names, which also hold the branch that the first run
took. That works for operations with a meaning, except claims
of the prover, and for those in the list `functions` of `Improve/Read.lean`, whose results depend on
their operands alone.

### Rules of a user

`hc optimize --contract --pattern FILE` takes rules as text ([guide](../optimization-lab.md)). They have no
certificate of their own. The checker accepts a use if one of the steps above covers it. For a rule
that follows from an equation, `hc rule --lean spec` writes the equation and proves it.

### Copies of the code after a join

`joins` gives each way into a join its own copy of the short code after it
([ADR 0058](../adr/0058-joins.md)). The graph pairs each copy with the original rows. The pass has no
structural certificate, so it cannot be used with `--allow-dearer`.

### Versions of the front end

`front` replaces the whole program by another version from the same source
([ADR 0059](../adr/0059-front-versions.md)). The comparison is the only check that covers it.

## 25.5 Unused gas of a branch

A function pays for its dearest path. If it does not hold the gas counter, a cheaper path burns the
difference. `refund` passes the counter through such functions and adds `redeposit_gas`
where a cheaper branch starts. It runs last, so that the savings of the other passes can pay for the
extra stores.

A refund raises the new wallet by the amount that the solver assigns to it, and by nothing in the old
program. `Improve/Reserve.lean` adds this move to the account, and `Improve/Lockstep.lean` shows that
the refund changes no request, reply or value. The kernel tests in `Improve/Controls.lean` accept an
extra refund, and refuse one that is overstated or that comes after the request it should pay for.

The dearest path gets no refund and still pays for storing the counter. Such a site is therefore
accepted only if that path became cheaper elsewhere. The estimates that rank the sites are not part
of the claim. The search tries at most 32 sets of sites, first those that seem to pay for themselves.

Most branches that end in a panic save too little to pay for longer code. After the search, a site
whose estimated saving is below 100 gas for each new statement (`--refund-yield`), or 5,000 if it only
helps failing calls, goes again, unless the checker refuses the program without it: the comparison also covers failed calls, and there such a refund can
pay for the store of the counter.

This pass has no structural certificate. It cannot be used with `--allow-dearer`: the
comparison of the final program with the original is what covers it. It changes the signature of internal
functions, which `hc-oracle class-repack` accepts only with `--pass-gas`: such a function takes and
returns the counter last, and no selector addresses it. A test on a class must also check that it
stays below the bytecode limit of the network, since the pass adds code. The
[Starknet documentation](https://docs.starknet.io/learn/cheatsheets/chain-info) gave 81,920 felts of
bytecode and 4,089,446 bytes of Sierra class on 23 December 2026, for version 0.14.4.

## 25.6 From the CASM of the new program to the old one

The network runs CASM. The theorem that a user wants is therefore: the CASM of the new contract does
what the old Sierra program does, and never costs more, up to where the old program runs out of gas.
`HairyCairoChecker.Improve.Joined` (`checker/HairyCairoChecker/Improve/Join.lean`) states it, and `joined`
(`Improve/JoinRun.lean`) proves it. `JoinedTyped` (`Improve/JoinTyped.lean`) also says that the run never applies
an operation to operands outside its precondition. It needs a premise about types only for the few
operations without a rule ([Types](#types)). `joined_typed` proves that one.

There are two meanings of Sierra to join. In the raw one, which the CASM theorems use, a value is a
list of cells, arrays are pointers into the memory of the run, and gas is a number in a variable. In
the other, which section 25.2 describes, a value is its contents and gas is a number beside the
program. `Improve/Cells.lean` reads the cells of a type as contents (`Shape.read`).

### Comparison

*Same* means equal by definition, *lemma* that both agree and a proof has to show it, and *premise* that
they differ, or can differ, unless something about the run is assumed.

| | Raw Sierra | Values | |
| --- | --- | --- | --- |
| Statements, jumps, calls | `Matching.listing` | `Matching.listing` | same |
| Operation that the comparison does not interpret: most operations on arrays, boxes and dictionaries, other integers | its relation | any relation | same: the statement takes the raw relation in the memory of the run (`Join.others`) |
| Moves, copies, constants, structs | cells stay | contents stay | lemma |
| Enums | a selector and padding; above two variants the selector is a jump offset | the index of the variant | lemma: `ok` checks that the selectors can be told apart |
| Sums, differences, divisions, comparisons | relation on field elements | function on numbers | lemma; the raw precondition gives the bounds |
| Functions of the operands (`functions` in `Improve/Read.lean`): casts, tests, truth values, wide products, `array_len`, `array_get` | relation on cells | the branch and results that the implementation gives (`Join.outcome`) | lemma; the pointers of an array are part of its contents |
| `u256_safe_divmod` | quotient and remainder, with an unchecked product | the same, as a claim | lemma |
| `u128_guarantee_mul` | any two cells and a guarantee of four | any two numbers and a claim | lemma |
| `u128_mul_guarantee_verify` | the product is right | the claim is true | lemma |
| `u256` taken apart, `u128_is_zero`, `u256_is_zero`, `bitwise` | go on with a limb of `2^128` or more | stuck | premise `typed` in `Joined`, lemma in `JoinedTyped` |
| Bitwise, Pedersen and Poseidon results | cells of a builtin segment | function of the operands | premise `builtins` |
| Builtin cursors | a cell that moves | not visible | same requests; the *use* of builtins is not compared, only its price in gas |
| `withdraw_gas`, `redeposit_gas` | adds to a cell, in the field | adds to the wallet, in the integers | lemma: one live counter, equal to the wallet (`Join.types`), and amounts too small to wrap (`Join.priced`) |
| Builtin prices | read from the table of the runner | variables | premise `costs`; then the variables are the cells of that table |
| Failed withdrawal | second branch, counter unchanged | second branch, wallet unchanged | lemma |
| Gas of `felt252_dict_squash` | follows from the log in memory | depends on the operands | premise `refunds` |
| System calls | a record in memory | question and answer of a host that sees the history | premise `host`: the records hold the answers of one host |
| Panics | an ordinary result | an ordinary result, which `decode` can name | same |
| Out of gas | not a state: a failed withdrawal, then the panic of the program | the same, with a mark | same; the claim about cost ends at the mark of the *old* program |
| Runs that do not finish | no claim | no run | not joined |
| An operation outside its precondition | no claim (`IllTyped`) | no run | stays in `Joined`; excluded in `JoinedTyped` |
| Existence of runs | no claim | a reference prover | not joined: `Joined` is about accepted runs |

The comparison refuses programs that read the counter (`get_unspent_gas` and the others of section 25.2).

### The statement

`Joined` says: let `improves` accept a pair, `Join.ok` accept its declarations, and the CASM checker accept
the new program with a complete certificate. Take any accepted
run of the CASM, from an entry point to its return, on arguments of the declared types. Then either

- some operation of the raw run got operands outside its precondition (`IllTyped`), or
- the run has a list `L` of raw invocations, and under the premises below the *old* program has a run with
  the same requests, answers and results, which never has more gas left than the CASM has, up to where the
  old program lacks gas (`Upto`).

The gas of the CASM is the number in its own gas counter: at each system call, and in the results.

What a user has to supply, besides loaded code and total memory that is indexed by field elements:

| Premise | Says | In the trust base |
| --- | --- | --- |
| `Ranged` | range-checked cells are below `2^128`. Either from the contracts `RcAir` and `RcTail`, if the check of the range-check segment passes, or for each statement of the run | `air.range_check`, `starknet_os.program_tail`; the second form as in `V1.check_sound` |
| `Honest.typed` | each result is a value of its type. We expect that only cells from memory or from the host can violate it, and have not proved that | new |
| `Honest.builtins` | records of the other builtins are right | `air.*` |
| `Honest.costs` | the price table has small numbers | `runtime.builtin_costs` |
| `Honest.refunds` | equal operands of a squash give equal refunds | the same assumption as in section 25.2 |
| `Honest.host` | the records of the system calls are the answers of one host | `starknet_os.syscall_io`, `starknet_os.syscall_gas` |
| `Lossless` | a called contract returns extra gas | as in section 25.2 |

The conclusion speaks of the rows and prices of the old program in the pair. `Pair.read` takes them from
its Sierra.

### Types

`Joined` assumes `Honest.typed` for every result and allows an ill-typed run. `JoinedTyped` has neither. It
concludes that the run has a list of raw invocations, each of which the CASM run performs, and that the old
program has the run described above. It rests on four parts:

- `Ty.Good` (`Improve/Types.lean` in the specification) says when cells are a value of a declared type, together
  with everything that their pointers lead to: the elements of an array, the content of a box. Memory never changes,
  so such a value stays one.
- `Infer.infer` (`checker/HairyCairoChecker/Improve/Infer.lean`) computes types of the results of an operation from
  the types of its operands, and `Infer.ready` decides whether the types of the operands imply the
  precondition. Both are proved against the raw relations of Sierra (`infer_sound`, `ready_sound`).
- `Join.banked` (`Improve/Account.lean`) bounds the gas counter. A refund adds to it, but returns only what the
  program withdrew before or had at the start. The check gives each statement an amount that covers the refunds after it,
  up to the next withdrawals. The counter and the amount together never grow, so the counter stays below `2^128`
  if the caller gives less than `2^127`.
- `V1.check_sound_performed` (`SierraCasm/Performed.lean`) says where the CASM run performs each
  invocation. So every premise below is about the CASM run, also in the proof that no operation
  breaks its precondition.

These premises take the place of `Honest.typed`, `Honest.builtins` and `Honest.costs`:

| Premise | Says | In the trust base |
| --- | --- | --- |
| `Ty.Goods` for the arguments | the arguments are values of their types with what their pointers lead to. For numbers and for arrays of field elements this is no more than `Joined` asks (`goods_of_fit`) | caller |
| gas at the start | the caller gives less than `2^127` | caller |
| `Supplied.results` | a result that no rule covers is a value of its type | new, for the operations listed under Measurement |
| `Supplied.operands` | an operation whose types do not imply its precondition gets operands that satisfy it | new, for the same operations |
| `Supplied.replies` | a system call gives back at most the gas that it got | `starknet_os.syscall_gas` |
| `Supplied.curve` | the EC builtin returns points of the curve | `air.ec_op` |
| `Supplied.builtins`, `Supplied.costs` | as in `Honest` | `air.*`, `runtime.builtin_costs` |

`Join.settled`, `Join.counted` and `Join.prepared` compute for which statements the two new premises are empty.
If they are empty for the whole program (`Join.closed`), only the premises about system calls, builtins and prices
remain (`supplied_of_closed`).
The gas account does not cover a program that squashes a dictionary, since what a squash returns depends on the
run. In such a program the counter after each refund, squash and system call belongs to `Supplied.results`.

`Join.ok` is a computation on the new program. It finds the type of each live variable, requires at most
one gas counter among them, and compares each interpreted operation with its raw relation, its types
and its amounts. The table of signatures comes from `hc-oracle signatures` and is not trusted for these
operations. For the others it says how the claim reads their cells.

### The proof

`joined` in `Improve/JoinRun.lean` proves `Joined`, with the standard axioms of Lean only. It has three parts.

- `Improve/JoinCases.lean` proves each row marked *lemma* above and the functions, one operation at a time
  (`Join.agrees_pure`, `Join.agrees_withdraw`, `Join.agrees_refund`, `Join.agrees_function`).
- `Join.lifts` is the induction over the raw run: a raw run is a run on contents, with the same marks,
  results and gas. Along the run each live variable has its type, the other machine holds its reading, the
  live counter is the wallet, and each pointer to prices is the one of the runner.
- `joined_of_lifts` puts `V1.check_sound_recorded` before it and `improves_sound` behind it.

`joined_typed` puts an induction over the CASM run before `Join.lifts`: each live variable holds a value of its type
(`Ty.Good`), and the counter stays within the account. It proves the premise `Honest.typed` of
`Join.lifts` and excludes `IllTyped`.

The proof led to two corrections of `Join.ok`. `withdraw_gas_all` reads its prices through a pointer, so an
entry point must not take such a pointer as an argument (`Join.entrance`). And the compared rows must be those
of the Sierra program that the CASM checker accepted.

Still open:

- types of the operations without a rule: dictionaries, Blake, the evaluation of circuits and some others.
  The length of an array stays a premise, because only the size of memory bounds it, and so does the data that a
  system call returns behind a box;
- the gas counter of programs that squash dictionaries;
- the use of builtins, about which the theorem says nothing;
- runs that the reference prover can make: `Joined` starts from an accepted run and does not give one;
- the check of the range-check segment, which refuses some `enum_match` (see the measurement).

### Properties that carry

A property of the original holds for the optimized CASM without a new proof, if it belongs to one of two classes
(`spec/HairyCairoSpec/Improve/Carry.lean`). A property is a predicate on what a finished call shows: the exchanges with the
host and the ending, each with its gas.

- `Rising` properties stay true when any of these amounts grows. `Cheaper.carry` gives such a property for the new
  program, or a run of the old one that lacks gas (`Lacked`). `rising_iff` says that no larger class has this theorem
  for all pairs of levels. It is about the definition `Cheaper` and not about pairs that the checker accepts.
- `GasBlind` properties do not depend on gas. `Cheaper.carry_blind` has no exception and no premise about the host. The
  property must hold on all paths of the old program, whatever each gas test says, and whatever Starknet would answer to
  the same request at another gas level (`Level.free`). `Upto` says nothing after the old program lacks gas, and `Same`
  does. `CarryControls.other_answers` has a property that holds only for the answers at the gas of the old program, and it
  does not carry.

`Cheaper.invariant` lifts the second form to finite histories of calls, one after another. The user of the theorem says how
a call changes the world (`next`) and which calls are possible (`calls`). Nothing compares these with Starknet.

`Improve/Carry.lean` of the checker has the same for each pair with `Optimized.Valid`. `joined_run` gives the run of the new
program on contents, `Optimized.Valid.carry` and the others its properties, and `accept_reads` says from which files the
meaning of the original comes. All of this is about Sierra functions. That a selector leads to the same function in both classes is
checked by `hc certify --original` and not in Lean. The kernel does not evaluate `accept`, so these theorems have no example with
concrete CASM. The example in `Improve/CarryControls.lean` is on contents.

### The receipt

`hc-check optimized-casm ORIGINAL SIERRA CASM CERT ORIGINAL-COSTS COSTS SIGNATURES --json` runs every check that
`joined_typed` asks for on one pair of programs (`Improve/Optimized.lean`). `Optimized.Valid` says what an accepted pair
has passed, and `Optimized.Valid.sound` derives the conclusion of `JoinedTyped` for it (`Join.Replaces`). Three
checks tie the pair to the files: the compared rows are those of the original program, an entry point is the same
function on both sides, and the two cost tables give every operation of the original the same price. The last one
is not part of the theorem. It refuses a table that makes only one side dearer.

The receipt has the digest of each of the seven files. Its field `until` says that the claim ends where the original
runs out of gas. `types` counts the statements for which `Supplied.results` or `Supplied.operands` says something, by
operation. No theorem covers this count, which is a guide to the premises. `range_segment` says which form of `Ranged`
is needed, `curve` and `squashes` whether `Supplied.curve` and `Hosted.refunds` are about this program, and `builtin_use` that
the use of builtins is not compared.

`hc certify NEW --original OLD` makes the claim `optimized-to-original` from it. The receipt knows functions and no
selectors, so `hc` compares the entry points of the two classes itself, and it builds the expected receipt from the files.
`tools/test_certify.py` tries another original, another new program, exchanged entry points, changed prices, and
receipts of other pairs.

### Tests

`tools/check_join.py` looks for counterexamples. It runs the corpus in the Cairo VM, reads each raw
invocation off the certified references, and lets the machine of the comparison compute along. All 95
programs that `ok` accepts agree at each of 137,244 invocations, with 3,895 withdrawals; the other five read
the gas counter or use the cheatcode. Each interpreted operation occurs in some run. The test also changes a
result, a price, an operation, a type, a row, the number of counters, the table of prices or the amount of the
refunds, and notices 776 such changes. It lets one pass that has no effect on its run. For the 27 system
calls it writes records of its own, with both outcomes. The first version of the statement also required that
appends have no offset (`fixedAppends`). Two example contracts fail this, and memory that is indexed by field
elements makes it unnecessary.

The same runs test the premises of `JoinedTyped`. Every result is a value of its declared type, with what its
pointers lead to, and no system call gives back more gas than it got. For 778 results of these runs the type is a
premise; the theorem gives the others. The gas account accepts each program that squashes no dictionary.

### Measurement

For the 12 recorded public classes and the 17 example classes, each optimized by `hc optimize --contract`, we
checked the premises that do not depend on a run. All 29 pass: `improves` accepts the pair, `Join.ok` accepts
every statement, and the CASM checker accepts the new program with a complete certificate. The check of the
range-check segment passes for 22. In three of the other seven we looked for the cause: the check does not follow
the code of some `enum_match`. Those seven need the second form of `Ranged`.

The other columns count statements of the new program and say which premises about a run a class needs:
`Honest.builtins` for the listed records, `Honest.host` for system calls, `Honest.refunds` for squashes, and
`Honest.typed` and `Honest.costs` for all. Calls, jumps and returns are in the total only. No premise about a
run was checked for these classes.

The column Types is about `JoinedTyped`. It counts the statements for which `Supplied.results` or
`Supplied.operands` says something. These are 952 of the 298,211 statements that apply an operation, and 493 of
265,711 in the public classes. Four classes have none. All 29 have types that the theorem can read
(`Join.typable`), and the gas account covers all but `libfuncs_coverage` and `test_contract`, which squash
dictionaries. The operations are:

| Operation | Public classes | Examples | Premise |
| --- | --- | --- | --- |
| `get_execution_info_v3_syscall` | 253 | 41 | what the returned box points to |
| `array_len` | 240 | 12 | the length is below `2^32` |
| `redeposit_gas` in a program that squashes | 0 | 327 | the counter |
| others, most of them in `libfuncs_coverage` | 0 | 79 | see `tools/check_join.py --measure` |

| Class | Entry points | Statements | Interpreted | Uninterpreted | Gas | System calls | Squashes | Types | Builtin records | Segment |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| death-mountain-renderer | 20 | 10,940 | 8,008 | 566 | 418 | 45 | 0 | 16 | pedersen, poseidon | yes |
| ekubo | 38 | 38,202 | 29,420 | 1,044 | 1,181 | 142 | 0 | 26 | bitwise, pedersen | yes |
| golden-token | 38 | 23,965 | 17,141 | 2,270 | 701 | 127 | 0 | 37 | bitwise, pedersen, poseidon | yes |
| number-guess | 40 | 30,060 | 23,379 | 1,370 | 786 | 141 | 0 | 103 | pedersen, poseidon | yes |
| openzeppelin | 19 | 6,091 | 4,475 | 244 | 207 | 40 | 0 | 11 | pedersen, poseidon | yes |
| openzeppelin-account | 15 | 4,877 | 3,569 | 266 | 149 | 31 | 0 | 22 | ec op, pedersen, poseidon | yes |
| openzeppelin-erc721 | 27 | 9,660 | 7,089 | 436 | 309 | 60 | 0 | 22 | pedersen, poseidon | yes |
| openzeppelin-multisig | 22 | 7,916 | 5,921 | 327 | 205 | 66 | 0 | 22 | pedersen | yes |
| prediction-market-clob | 67 | 51,282 | 40,624 | 1,649 | 1,304 | 271 | 0 | 60 | bitwise, pedersen, poseidon | yes |
| prediction-market-controller | 14 | 24,414 | 18,252 | 1,027 | 854 | 90 | 0 | 68 | bitwise | yes |
| vesu | 53 | 58,487 | 45,777 | 2,345 | 2,063 | 177 | 0 | 55 | bitwise, pedersen, poseidon | yes |
| vesu-v2 | 53 | 48,924 | 37,616 | 1,588 | 1,762 | 179 | 0 | 51 | bitwise, pedersen | yes |
| account | 5 | 1,226 | 815 | 101 | 30 | 6 | 0 | 7 | ec op | yes |
| circuit_contract | 1 | 225 | 144 | 30 | 2 | 0 | 0 | 2 | add mod, mul mod, range check96 | yes |
| erc20 | 12 | 3,228 | 2,332 | 175 | 121 | 28 | 0 | 5 | pedersen | yes |
| hello_starknet | 2 | 260 | 174 | 14 | 7 | 3 | 0 | 0 | - | yes |
| libfuncs_coverage | 1 | 12,727 | 8,600 | 1,085 | 311 | 33 | 3 | 372 | add mod, bitwise, ec op, mul mod, pedersen, poseidon, range check96 | no |
| max_entrypoint | 1 | 848 | 608 | 87 | 7 | 0 | 0 | 6 | add mod, bitwise, ec op, mul mod, pedersen, poseidon, range check96 | yes |
| minimal_contract | 1 | 52 | 32 | 4 | 2 | 0 | 0 | 0 | - | yes |
| mintable | 16 | 4,407 | 3,184 | 250 | 156 | 40 | 0 | 7 | pedersen | no |
| multi_component | 17 | 4,855 | 3,490 | 302 | 168 | 46 | 0 | 8 | pedersen | no |
| new_syntax_test_contract | 4 | 831 | 575 | 46 | 27 | 11 | 0 | 0 | - | no |
| ownable_erc20 | 14 | 3,587 | 2,576 | 200 | 130 | 33 | 0 | 6 | pedersen | no |
| proxy | 4 | 309 | 209 | 10 | 10 | 7 | 0 | 0 | - | yes |
| test_contract | 9 | 888 | 578 | 71 | 37 | 5 | 1 | 35 | - | yes |
| token_bridge | 7 | 1,891 | 1,323 | 143 | 58 | 21 | 0 | 3 | - | no |
| upgradable_counter | 5 | 1,023 | 709 | 68 | 30 | 14 | 0 | 1 | - | no |
| with_erc20 | 12 | 3,243 | 2,341 | 181 | 121 | 28 | 0 | 5 | pedersen | yes |
| with_ownable | 5 | 699 | 484 | 33 | 20 | 10 | 0 | 2 | - | yes |
