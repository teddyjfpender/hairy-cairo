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
`Improve/Operations.lean`. The verdict of `hc optimize` leaves two links open, and its receipt must not suggest otherwise:

1. from this meaning to the Sierra that a class carries, whose names `Improve/Read.lean` interprets
   and whose type rules this checker does not check;
2. from Sierra to CASM. The lowering proofs of this repository cover their own claims. [Section
   25.6](#256-from-the-casm-of-the-new-program-to-the-old-one) joins the two, under premises about
   the run. Only the [receipt of `hc-check optimized-casm`](#the-receipt) uses it, and so the claim `optimized-to-original`
   of `hc certify NEW --original OLD`.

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
(`longDivision_sound`), and uses ranges to remove reductions modulo the prime. A line may go through
a call that returns before the line ends, and through a branch that the values decide. It computes
what depends on constants alone.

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

### Calls on constants

`hc-opt known-calls` replaces a call by its results if the arguments are constants, apart from builtin
cursors, and the called code only computes ([chapter 27](27-optimizer.md#calls-on-constants)). A typical one is
`SCALE * SCALE`, which the pinned compiler computes at run time. The rule is the line above: the
checker follows the old call to its return (`Walk.step` in `Improve/Line.lean`) and compares the results with the constants
of the new program. A product claim inside the call counts only with its check. The builder pairs such a call with
one or more statements of the new program, so nothing in the new program needs a mark.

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
- `Infer.infer` (`checker/HairyCairoChecker/Improve/Typing.lean`) computes types of the results of an operation from
  the types of its operands, and `Infer.ready` decides whether the types of the operands imply the
  precondition. Both are proved against the raw relations of Sierra (`infer_sound` in `Improve/Infer.lean`, `ready_sound`
  in `Improve/Ready.lean`).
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
- runs that the reference prover can make, outside the class `Repeats` (see *From a proof about the CASM of the original*):
  `Joined` starts from an accepted run and does not give one;
- the check of the range-check segment for programs with the old operation `enum_match` on three or more variants. Its
  code jumps by a number from memory, and the check reads only the code, so it does not know where the run goes on. It
  also refuses an `enum_match` on a type without variants. Current compilers write `enum_match_v2`, which it follows.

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
checked by `hc certify --original` and not in Lean. The kernel does not evaluate `accept`. The example in
`Improve/CarryControls.lean` is on contents, and the next one is about compiled classes.

### A property of a real token

`Improve/Erc20.lean` has a property of `transfer` of the class `erc20__erc_20` in the Cairo 2.22.0 release. `hc optimize
--contract` changes the statements that `transfer` reaches. `Transferred` says: the call writes nothing but the two balances
of the caller and the recipient, also if it panics later. If it returns, neither of them is zero, the amount is at most
the balance of the caller, the new balance of the recipient stays below 2^256, and the requests are the ten that are
listed, with both new balances. The last one is an event, and its data are not part of the statement.

| Part | Who checks it |
| --- | --- |
| All paths of a literal copy of the statements have the property (`transfer_checked`) | Lean's kernel, by evaluation |
| So has every path of each original with these statements (`transfer_paths`) | Lean's kernel, a general proof |
| `accept` accepts the pair, and the copy is that of this class (`Join.reads`) | Lean code that runs on the files, not the kernel. `make test-property` runs it in the interpreter |
| The two classes have the same selectors | `hc certify --original` |

`transfer_both` gives the property for the CASM of the original, by joining the original with itself, and for that of the
optimized class, from the one proof. If the recipient is the caller, the two balances are the same cell, and the statement says only which
requests are made in which order. It says nothing about calls that do not end, about gas, or about the host.

`Paths.explore_sound` is the general tool: a finite list has all paths of an entry point without loops, with the conditions of
each branch. It follows the arrays that a program makes one element at a time (event keys and data, panic data, the returned
words), the reason of a failed system call, and the length of the calldata. It leaves out a branch if two of its tests
exclude each other. A loop, and an array that is read at a variable index, are outside of it.
`make test-property` also has a token that subtracts the wrong way round. It is refused as a successor, its
statements are not those of the copy, and the check of its paths fails (`swapped_refused`).

### Complete summaries of a real token

`Improve/OpenZeppelin/Erc20.lean` says which requests are made, in which order, and how the call ends, for one call of `transfer`, `approve` and `transfer_from` of the
[pinned OpenZeppelin ERC20](../../conformance/openzeppelin-erc20/README.md), and of `transferFrom`, which has a function of its own.
The statement is in a format without Sierra ([guide](../guide/properties.md), [decision](../adr/0078-properties-of-calls.md)):

```lean
theorem transfer_answers (h : x.Valid old new c cert) (reads : x.join.reads transferCode = true)
    (leads : x.leads cert doors transferSelector transferCode.entry = true) :
    x.Answers c cert doors transferSelector (Follows transfer)
```

`Answers` says: the table `doors` has a row for the selector, there is a function at the offset of each such row, and every accepted
run of the CASM `c` from there that satisfies the premises of `Join.EveryRun` is a `Call` that is `WellFormed` and runs `Erc20.transfer`.
The results are read as an entry point returns them (`endingIn`). The summary is a program of a few lines in
[`Calls/Erc20.lean`](../../spec/HairyCairoSpec/Calls/Erc20.lean).

`callOf` reads a run as a call, and is the definition to review. The calldata, the returned words and the panic words are arrays.
An array is two pointers, and its words are the memory cells from the first one up to the second one (`Shape.span`). The number of cells is their
difference as field elements. Of the execution info, `callOf` leaves out the first two words, because they are pointers.

**The premises about a run**, in the words of [the guide](../guide/properties.md#the-premises-about-a-run). `Join.EveryRun` has them exactly:

- The CASM is loaded so that it ends, with `2^32` words after it, below `2^64`. The run starts at the function with its arguments below the frame, and
  returns with the frame of its caller. `ap` stays below `2^64`. Memory is total, and an address and its remainder by the prime are the same cell.
- The arguments are `Ty.Goods`: values of their types, with what their pointers lead to. The caller gives less than `2^127` gas.
- `Join.Supplied.results`: a result that no typing rule settles is a value of its type. **This premise is not empty here.** `Join.closed` is false for this class.
  Each of the four entry points reaches one such statement, a `get_execution_info_v3_syscall`: statement 789 in `transfer`, 1270 in `approve`, 1009 in
  `transfer_from` and 1933 in `transferFrom`. So it is assumed that the box behind the caller's address holds the declared type.
- `Join.Supplied.replies`: a system call gives back at most the gas that it got.
- `Join.Supplied.builtins` and `Ranged`: the records of the builtins are right, and the range-checked cells are below `2^128`.
- `Join.Supplied.costs`: the runner gave a table of prices, each below `2^32`.
- `Join.Supplied.operands`, `Join.Supplied.curve` and `Join.Hosted.refunds` are about operations without a rule, elliptic curves and dictionaries. These
  entry points use none of the three.
- `Join.Hosted.host`: the records of the system calls hold the replies of one host, in the order of the run.

`Improve/ReadingExample.lean` has one run that satisfies all premises together, and the kernel checks it (`exists_reading`). It is
`fn main(x: felt252) -> felt252 { x + 1 }` with the argument 41. This program has no gas counter, no system call and no builtin. So it does not show that the
premises about those can hold. **That is a gap: for no entry point of a contract do we have a proof that a run satisfies all premises.** Such
a proof needs a run of some hundred steps with its records, and the table lookups and checks of a whole class in the kernel, where hash tables do
not reduce. The recorded runs below are real runs, but nothing compares them with these premises.

| Entry point | Paths of the original | What its summary has |
| --- | --- | --- |
| `transfer` | 72 | calldata, gas test, the caller, zero addresses, balance of the sender read, checked and written, balance of the recipient read, checked and written, event with keys and data |
| `approve` | 15 | calldata, gas test, the caller, zero addresses, allowance written, event |
| `transfer_from`, `transferFrom` | 486 | as `transfer`, and before that: the allowance is read first. The largest `u256` is an allowance without a limit, and then nothing is written for it. Otherwise the amount must be at most the allowance, and the rest is written with an `Approval` event, before anything about balances is checked |

| Part | Who checks it |
| --- | --- |
| All paths of a literal copy of the statements follow an outline (`Outline.covers`) | Lean's kernel, by evaluation |
| The outline is the summary (`transfer_matches` and the others), for all values, answers and hash functions | Lean's kernel, a proof |
| Every path of the original is one of these paths, and its property holds for the CASM (`Original.of_outline`, `Optimized.Valid.on_calls`) | Lean's kernel, general proofs |
| `accept` accepts the pair, the copy is that of the class (`reads`), and the selector leads to it (`leads`) | Lean code that runs on the files, not the kernel. `make test-openzeppelin` runs it in the interpreter |
| The table of selectors and offsets is that of the class file | `hc certify`, in Rust |

Pedersen is any function here, and no theorem says that two storage addresses are different. `approve_spares` shows how to use that as a premise
(`Apart`). The summaries also do not say what Starknet answers, apart from the form of an answer in `WellFormed`, whether a call ends, or what happens to the writes of a call that panics. Conservation of the supply is about
many calls, and is not proved.

`make test-openzeppelin` has three broken classes: a caller may take more than the allowance, the balance is subtracted the wrong way
round, and no event is sent. Each is refused as a successor of the real class. As its own original it is
accepted, and its paths can be listed, but the entry points that it breaks do not follow their summaries. The other ones still do.

The test also **compares** the summaries with calls that were recorded from the runner of cairo-lang. That is a test on some calls and proves nothing. [The
results](../../conformance/openzeppelin-erc20/summaries.json) are in the repository.

| Recording | What it has |
| --- | --- |
| `recorded`, 20 calls | An ordinary history of the token: calls that return, a balance or allowance that is too small, a zero recipient or spender |
| `recorded_wrong`, 68 calls | Calldata that is too short, too long or out of range. A zero caller and a zero sender. Too little gas for the gas test, and for each request in turn, so that this system call fails. An overflow of a balance, and cells that are no `u128`. For these two the test wrote to the storage first, because the contract itself cannot get there |

Each recorded call must be `WellFormed` and admitted by its summary. Then copies with one change are tried:

- **2248 copies with a request, an ending or the form of an answer changed. All are refused.** A request is left out or gets another address, value, key or
  data. The ending gets one more word or the other kind. An answer gets one more result, one more word in its results, or turns from success into failure or
  back.
- **One word of the calldata or of an answer is changed.** All 127 copies of calls that returned are refused. Of the 455 copies of calls that panicked,
  181 are admitted. That is right for these: a balance that is one larger can still be too small. Of the execution info only the caller is changed, because the
  summaries do not use the other two words.

The recordings have no system call that fails for another reason than too little gas. The runner repeats all calls on both classes. With enough gas both do the
same. With little gas the optimized class gets further: in 6 calls it returns where the original runs out of gas. The summaries admit all that it does there.

### From a proof about the CASM of the original

A property that was proved about all accepted runs of the CASM of the original says nothing about a Sierra path without such
a run. `Improve/Realized.lean` states what is missing. `Join.Realized` says of one content that some accepted run shows it however
one reads the run, and `realized_iff` that this is the same as: each property of all accepted runs holds for it.

- `Optimized.Valid.from_casm`: each property of all accepted runs of the CASM of the original is one of the optimized CASM, on
  one condition. Take any accepted run of the optimized CASM and any reading of it (`Join.Reading`). The original must realize each
  of its paths for the same call that shows the same, where a path may ignore what the gas tests say. So the arguments fit
  their types, and the replies are those of a real run.
- `Join.Realized.fits`: only arguments that fit the declared types are realized. So a condition about all inputs would be false
  for each original with a path from other arguments, and a theorem with that condition would say nothing about it.
- `Join.Realized.needed`: if all properties carry, then the original realizes all that the optimized CASM realizes. So the
  condition cannot be dropped. The two conditions are not literally the same: the first one is about contents that some
  reading of a run shows, and the second one about contents that a run shows in each reading.
- **Without the condition the transfer fails.** `Improve/RealizedControls.lean` has a model with two gas tests, of 100 and then 150.
  No run passes the second one after it failed the first, at any amount of gas. The accepted improvement
  charges 90 there, and with 95 it returns a value that the original never returns. This is about Sierra values. No CASM was
  compiled for it.
- `Repeats.realized` proves for a class of programs that each path from arguments that fit is realized, with the runs of the reference
  prover ([chapter 21](21-target-progress.md)). `Repeats.premise` derives the condition of `from_casm` from it, and
  `Optimized.Valid.from_original` then has no premise about paths. The way in which the property reads the results must
  not look at cells that a prover chooses (`Reads`).

The class `Repeats` has only decidable checks and one consequence of the typing gate. The reference prover has a plan
for every statement. Each function takes numbers, field elements, a range-check pointer or a gas counter. There is no gas test,
no system call, no dictionary, no builtin but range checks, and no open type. Two runs of the original on the same
arguments end alike (`Grips.runs_agree`): no branch depends on a value that a prover chooses. **No entry point of a contract is in
this class**, because each of them withdraws gas and most call the system. For a contract, `from_casm` is a theorem with an open condition: we have
proved the condition for no contract. Prove the property about the Sierra of the original instead, as for the token above.

`Improve/Repeat.lean` runs these checks on files, and `Accepted.carries` is the theorem for them. `make test-property`
compiles a small program without a gas counter, lets `hc optimize --contract` rewrite it, and gets the theorem for that pair. This
shows that the class is not empty. It does not measure how many programs are in it.

### The receipt

`hc-check optimized-casm ORIGINAL SIERRA CASM CERT ORIGINAL-COSTS COSTS SIGNATURES --json` runs every check that
`joined_typed` asks for on one pair of programs (`Improve/Optimized.lean`). `Optimized.Valid` says what an accepted pair
has passed, and `Optimized.Valid.sound` derives the conclusion of `JoinedTyped` for it (`Join.Replaces`). Three
checks tie the pair to the files: the compared rows are those of the original program, an entry point is the same
function on both sides, and the two cost tables give every operation of the original the same price. The last one
is not part of the theorem. It refuses a table that makes only one side dearer.

The receipt has the digest of each of the seven files. Its field `until` says that the claim ends where the original
runs out of gas. `places` lists the statements for which `Supplied.results` or `Supplied.operands` says something, and
`types` counts them by operation. No theorem covers this list, which is a guide to the premises. `range_segment` says which form of `Ranged`
is needed, `curve` and `squashes` whether `Supplied.curve` and `Hosted.refunds` are about this program, and `builtin_use` that
the use of builtins is not compared.

`hc certify NEW --original OLD` makes the claim `optimized-to-original` from it. The receipt knows functions and no
selectors, so `hc` compares the entry points of the two classes itself, and it builds the expected receipt from the files.
For each entry point the report counts the places in the functions that it can reach by calls (`open_assumptions`).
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

We gave the 12 recorded public classes and the 17 example classes to `hc optimize --contract`. It changed 18 of
them. For the other 11 the new program is the original, so the comparison says nothing about the optimizer there
([list](#entry-points)). For all 29 we checked the premises that do not depend on a run. All 29 pass: `improves` accepts the pair, `Join.ok` accepts
every statement, and the CASM checker accepts the new program with a complete certificate. The check of the
range-check segment passes for all 29 too. The example classes are the ones that the Cairo 2.22.0 release contains. When
the same contracts were compiled with the older operation `enum_match`, seven of them did not pass it.

The other columns count statements of the new program and say which premises about a run a class needs:
`Honest.builtins` for the listed records, `Honest.host` for system calls, `Honest.refunds` for squashes, and
`Honest.typed` and `Honest.costs` for all. Calls, jumps and returns are in the total only. No premise about a
run was checked for these classes.

The column Types is about `JoinedTyped`. It counts the statements for which `Supplied.results` or
`Supplied.operands` says something. These are 940 of the 297,356 statements that apply an operation, and 493 of
265,226 in the public classes. Four classes have none, and the optimizer changed none of the four. All 29
have types that the theorem can read (`Join.typable`), and the gas account covers all but `libfuncs_coverage` and `test_contract`, which squash
dictionaries. The operations are:

| Operation | Public classes | Examples | Premise |
| --- | --- | --- | --- |
| `get_execution_info_v3_syscall` | 253 | 41 | what the returned box points to |
| `array_len` | 240 | 12 | the length is below `2^32` |
| `redeposit_gas` in a program that squashes | 0 | 315 | the counter |
| others, most of them in `libfuncs_coverage` | 0 | 79 | see `tools/check_join.py --measure` |

| Class | Entry points | Statements | Interpreted | Uninterpreted | Gas | System calls | Squashes | Types | Builtin records | Segment |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| death-mountain-renderer | 20 | 10,944 | 8,144 | 434 | 418 | 45 | 0 | 16 | pedersen, poseidon | yes |
| ekubo | 38 | 38,159 | 29,768 | 696 | 1,179 | 142 | 0 | 26 | bitwise, pedersen | yes |
| golden-token | 38 | 23,967 | 17,420 | 1,995 | 706 | 127 | 0 | 37 | bitwise, pedersen, poseidon | yes |
| number-guess | 40 | 30,054 | 23,763 | 983 | 786 | 141 | 0 | 103 | pedersen, poseidon | yes |
| openzeppelin | 19 | 6,091 | 4,533 | 186 | 207 | 40 | 0 | 11 | pedersen, poseidon | yes |
| openzeppelin-account | 15 | 4,877 | 3,625 | 210 | 149 | 31 | 0 | 22 | ec op, pedersen, poseidon | yes |
| openzeppelin-erc721 | 27 | 9,651 | 7,200 | 319 | 309 | 60 | 0 | 22 | pedersen, poseidon | yes |
| openzeppelin-multisig | 22 | 7,910 | 5,998 | 248 | 204 | 66 | 0 | 22 | pedersen | yes |
| prediction-market-clob | 67 | 51,207 | 41,135 | 1,092 | 1,297 | 271 | 0 | 60 | bitwise, pedersen, poseidon | yes |
| prediction-market-controller | 14 | 24,158 | 18,349 | 782 | 821 | 90 | 0 | 68 | bitwise | yes |
| vesu | 53 | 58,324 | 46,091 | 1,928 | 2,059 | 177 | 0 | 55 | bitwise, pedersen, poseidon | yes |
| vesu-v2 | 53 | 48,720 | 37,851 | 1,213 | 1,759 | 179 | 0 | 51 | bitwise, pedersen | yes |
| account | 5 | 1,226 | 844 | 72 | 30 | 6 | 0 | 7 | ec op | yes |
| circuit_contract | 1 | 208 | 141 | 25 | 2 | 0 | 0 | 2 | add mod, mul mod, range check96 | yes |
| erc20 | 12 | 3,220 | 2,368 | 131 | 121 | 28 | 0 | 5 | pedersen | yes |
| hello_starknet | 2 | 260 | 179 | 9 | 7 | 3 | 0 | 0 | - | yes |
| libfuncs_coverage | 1 | 12,435 | 8,720 | 728 | 299 | 33 | 3 | 360 | add mod, bitwise, ec op, mul mod, pedersen, poseidon, range check96 | yes |
| max_entrypoint | 1 | 814 | 611 | 68 | 7 | 0 | 0 | 6 | add mod, bitwise, ec op, mul mod, pedersen, poseidon, range check96 | yes |
| minimal_contract | 1 | 52 | 32 | 4 | 2 | 0 | 0 | 0 | - | yes |
| mintable | 16 | 4,398 | 3,248 | 177 | 156 | 40 | 0 | 7 | pedersen | yes |
| multi_component | 17 | 4,787 | 3,525 | 198 | 168 | 45 | 0 | 8 | pedersen | yes |
| new_syntax_test_contract | 4 | 831 | 585 | 36 | 27 | 11 | 0 | 0 | - | yes |
| ownable_erc20 | 14 | 3,579 | 2,624 | 144 | 130 | 33 | 0 | 6 | pedersen | yes |
| proxy | 4 | 309 | 213 | 6 | 10 | 7 | 0 | 0 | - | yes |
| test_contract | 9 | 888 | 580 | 69 | 37 | 5 | 1 | 35 | - | yes |
| token_bridge | 7 | 1,901 | 1,356 | 114 | 60 | 21 | 0 | 3 | - | yes |
| upgradable_counter | 5 | 1,023 | 725 | 52 | 30 | 14 | 0 | 1 | - | yes |
| with_erc20 | 12 | 3,235 | 2,380 | 134 | 121 | 28 | 0 | 5 | pedersen | yes |
| with_ownable | 5 | 699 | 493 | 24 | 20 | 10 | 0 | 2 | - | yes |

### Entry points

`bench/contracts/original.py` asks for the claim as a user does: it optimizes the class file, packs the new class, and runs
`hc certify NEW --original OLD`. *Changed code* counts the entry points that can reach a function which the optimizer changed.
*Same class* means that it changed nothing. [The record](../../bench/contracts/original.json) has each entry point by name, with the
operations that leave a type open.

| Class | Entry points | With the claim | Changed code | No open type | Reply | Length | Both | Other | Other premises of the class | Seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| death-mountain-renderer | 20 | 20 | 10 | 9 | 5 | 4 | 2 | 0 | - | 2 |
| ekubo | 38 | 38 | 29 | 21 | 15 | 0 | 2 | 0 | - | 11 |
| golden-token | 38 | 38 | 21 | 13 | 11 | 5 | 9 | 0 | - | 6 |
| number-guess | 40 | 40 | 23 | 20 | 0 | 17 | 3 | 0 | - | 7 |
| openzeppelin | 19 | 19 | 9 | 7 | 9 | 3 | 0 | 0 | - | < 1 |
| openzeppelin-account | 15 | 15 | 9 | 5 | 1 | 2 | 7 | 0 | `curve_points` | < 1 |
| openzeppelin-erc721 | 27 | 27 | 16 | 10 | 10 | 5 | 2 | 0 | - | 1 |
| openzeppelin-multisig | 22 | 22 | 18 | 9 | 6 | 3 | 4 | 0 | - | 1 |
| prediction-market-clob | 67 | 67 | 42 | 33 | 17 | 9 | 8 | 0 | - | 22 |
| prediction-market-controller | 14 | 14 | 5 | 6 | 0 | 0 | 8 | 0 | - | 7 |
| vesu | 53 | 53 | 43 | 11 | 6 | 2 | 34 | 0 | - | 28 |
| vesu-v2 | 53 | 53 | 42 | 14 | 4 | 4 | 31 | 0 | - | 19 |
| account | 5 | 5 | same class | 1 | 0 | 0 | 4 | 0 | `curve_points` | < 1 |
| circuit_contract | 1 | 1 | same class | 0 | 0 | 0 | 0 | 1 | - | < 1 |
| erc20 | 12 | 12 | 4 | 7 | 5 | 0 | 0 | 0 | - | < 1 |
| hello_starknet | 2 | 2 | same class | 2 | 0 | 0 | 0 | 0 | - | < 1 |
| libfuncs_coverage | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | `curve_points`, `dictionary_refund` | 3 |
| max_entrypoint | 1 | 1 | same class | 0 | 0 | 0 | 0 | 1 | `curve_points` | < 1 |
| minimal_contract | 1 | 1 | same class | 1 | 0 | 0 | 0 | 0 | - | < 1 |
| mintable | 16 | 16 | 6 | 9 | 7 | 0 | 0 | 0 | - | < 1 |
| multi_component | 17 | 17 | 6 | 9 | 8 | 0 | 0 | 0 | - | < 1 |
| new_syntax_test_contract | 4 | 4 | same class | 4 | 0 | 0 | 0 | 0 | - | < 1 |
| ownable_erc20 | 14 | 14 | 4 | 8 | 6 | 0 | 0 | 0 | - | < 1 |
| proxy | 4 | 4 | same class | 4 | 0 | 0 | 0 | 0 | - | < 1 |
| test_contract | 9 | 9 | same class | 0 | 0 | 0 | 0 | 9 | `dictionary_refund` | < 1 |
| token_bridge | 7 | 7 | same class | 4 | 3 | 0 | 0 | 0 | - | < 1 |
| upgradable_counter | 5 | 5 | same class | 4 | 1 | 0 | 0 | 0 | - | < 1 |
| with_erc20 | 12 | 12 | 4 | 7 | 5 | 0 | 0 | 0 | - | < 1 |
| with_ownable | 5 | 5 | same class | 3 | 2 | 0 | 0 | 0 | - | < 1 |
| **public** | 406 | 406 | 267 | 158 | 84 | 54 | 110 | 0 |  |  |
| **examples** | 116 | 116 | 25 | 63 | 37 | 0 | 4 | 12 |  |  |

**Only 292 of the 522 entry points are evidence about changed code**: 267 of 406 in the public classes and 25 of 116 in the
examples. For the others the claim holds too, but it compares equal code. This is **counted**, by comparing the
code of each function that the entry point can reach by calls. Names of variables and the place in the program do not count. The
optimizer changed nothing in 11 classes with 44 entry points: `account`, `circuit_contract`,
`hello_starknet`, `max_entrypoint`, `minimal_contract`, `new_syntax_test_contract`, `proxy`, `test_contract`,
`token_bridge`, `upgradable_counter`, `with_ownable`.

All 522 entry points have the claim `optimized-to-original`, with its one strength, `same calls and result, never dearer,
until out of gas`. This is **proved** by `Optimized.Valid.sound`, under the premises. No entry point was refused. The columns say which
premises about types a call can need, and they are **counted**: a statement counts for an entry point if it is in a
function that the entry point can reach by calls. No theorem covers the count.

- **No open type** (221, and 65 of them can reach changed code): only the premises that every use of the claim has,
  on Starknet, the caller, builtins and prices.
- **Reply** (121): what the box of `get_execution_info_v3_syscall` points to has its declared types.
- **Length** (54): the length of an array is below `2^32`, at `array_len`.
- **Both** (114): the last two.
- **Other** (12): operations in four example classes, namely dictionaries, circuits, Blake, and the gas counter of a program that
  closes a dictionary. No public class has one.

So two operations stand behind all open types of the public classes. We did not prove rules for them, because neither
follows from the program:

- Starknet writes the data behind the box. A rule for it would be a premise about Starknet with another name.
- An array is a pair of pointers. An accepted run bounds them by the size of the memory, which can be more than `2^32`. A bound on
  each array would have to come from the arguments, from the replies and from the number of appends in the run.

The last column is the time of `hc-check optimized-casm` alone, **measured** once for each class on a machine that did other work. The whole
command also compiles twice and runs the other checks. It took from less than a second to 161 seconds.

### What is missing for a deployed contract

The claim is about two class files and one call. A statement about a contract on the network needs more:

1. **The code on the network.** The network compiles the new class itself. The report has the compiled class hash of the certified
   code. Somebody has to compare it with the one on the network, and the original with the class at the address. This is a
   comparison and no theorem.
2. **Starknet around the call.** The operating system of Starknet starts the entry point, supplies the arguments, the builtins and the
   prices, and answers the system calls. The premises `same_network`, `typed_caller` and `field_addresses` say that it does so correctly. Nothing here proves it,
   and nothing proves that the two contracts see the same state.
3. **More than one call.** No theorem joins calls to a history of transactions, in which each contract reads what it wrote before. A
   replaced contract also has another class hash, which others can see.
4. **Calls that lack gas.** The claim ends where the original runs out of gas.
5. **That a call ends.** The claim is about runs that the verifier accepts, and does not give one.
6. **The fee.** The claim is about the gas counter. It does not compare the use of builtins, steps or data.
7. **The source.** It starts at the Sierra of the original. That this Sierra does what its Cairo source says is another question.
8. **The check itself.** The theorem is about the Lean definitions. You trust the compiled `hc-check`, and the table of types and
   prices from `hc-oracle`.

## 25.7 What is left in a token call

An ordinary token call pays mostly for requests to Starknet. The claim keeps their number, order and data, so no accepted
rewrite can save that part. The table splits the measured gas of the successful calls of the pinned ERC20 of
OpenZeppelin (`conformance/openzeppelin-erc20`). A request pays about 10,000 for itself, and the host charges
extra for storage and events. "Rest" is all that is no request and no hash.

| Call | Class | Gas | Requests | Of it paid at the host | Hashes | Rest | If hashes and rest were free |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `transfer` | original | 196,330 | 149,400 | 42,000 | 21,840 | 25,090 | 23.9% |
| `transfer` | `hc optimize` | 184,650 | 149,400 | 42,000 | 10,920 | 24,330 | 19.1% |
| `transfer` | unfolded | 173,800 | 149,400 | 42,000 | 10,920 | 13,480 | 14.0% |
| `approve` | original | 76,430 | 55,000 | 12,000 | 9,710 | 11,720 | 28.0% |
| `approve` | `hc optimize` | 76,430 | 55,000 | 12,000 | 9,710 | 11,720 | 28.0% |
| `approve` | unfolded | 72,830 | 55,000 | 12,000 | 9,710 | 8,120 | 24.5% |
| `transfer_from` | original | 306,170 | 224,300 | 63,000 | 41,260 | 40,610 | 26.7% |
| `transfer_from` | `hc optimize` | 294,250 | 224,300 | 63,000 | 30,340 | 39,610 | 23.8% |
| `transfer_from` | unfolded | 278,110 | 224,300 | 63,000 | 30,340 | 23,470 | 19.3% |
| `balance_of` | original | 43,540 | 31,400 | 10,000 | 5,460 | 6,680 | 27.9% |
| `balance_of` | `hc optimize` | 43,510 | 31,400 | 10,000 | 5,460 | 6,650 | 27.8% |
| `balance_of` | unfolded | 41,980 | 31,400 | 10,000 | 5,460 | 5,120 | 25.2% |

The last column is the ceiling: the saving if only the requests cost anything. No compiler reaches it. The hashes of
storage addresses have to be computed, amounts and addresses have to be checked, and an operand of a request has to be in a cell.

`hc optimize` drops the hashes that a transfer computes twice, and little else. `hc-opt unfold`
([ADR 0081](../adr/0081-unfold-entry-points.md)) writes an entry point as one tree. In a `transfer` it saves the same hashes, and
45% of what `hc optimize` leaves as rest. The call costs 11.5% less than the original and 5.9% less than after `hc optimize`.
This recorded call moves an amount below 2^128 between balances below 2^128, and the pass favours this case. With a balance of
2^128 or more, a `transfer` saved 10.3% (196,080 to 175,800) and a `transfer_from` 7.9% (305,670 to 281,410) in our test.

The unchanged checker accepts each new class whole. `hc certify NEW --original OLD --require optimized-to-original` also
compares the CASM of the new class with the original Sierra. We ran it on four of the classes, `openzeppelin`,
`openzeppelin-account`, `openzeppelin-erc721` and `openzeppelin-multisig`. All four are certified with this claim, under
[its premises](#the-receipt). On the other five we did not run it. The next table has the recorded calls of nine classes. All give the same results, requests and effects, and none costs more.
`hc optimize` did not run on these classes.

| Class | Entry points unfolded | Calls | Gas before | Gas after | Saved | Sierra felts | CASM words |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| death-mountain-renderer | 6 of 20 | 9 | 2,349,643 | 2,342,963 | 0.28% | 6,715 to 7,148 | 15,167 to 16,447 |
| golden-token | 18 of 38 | 11 | 1,137,103 | 1,125,603 | 1.01% | 14,995 to 16,218 | 32,648 to 35,852 |
| number-guess | 18 of 40 | 10 | 2,015,488 | 2,015,488 | 0.00% | 15,759 to 15,994 | 35,777 to 36,560 |
| openzeppelin | 16 of 19 | 11 | 1,195,932 | 1,132,782 | 5.28% | 3,402 to 18,917 | 8,604 to 30,592 |
| openzeppelin-account | 10 of 15 | 5 | 237,510 | 234,210 | 1.39% | 2,614 to 4,650 | 6,118 to 10,303 |
| openzeppelin-erc721 | 13 of 27 | 12 | 2,001,704 | 1,986,864 | 0.74% | 5,236 to 6,040 | 13,866 to 16,332 |
| openzeppelin-multisig | 5 of 22 | 14 | 1,750,370 | 1,728,700 | 1.24% | 4,181 to 5,065 | 10,787 to 12,931 |
| vesu | 14 of 53 | 14 | 998,410 | 954,910 | 4.36% | 29,301 to 30,126 | 70,551 to 72,646 |
| vesu-v2 | 17 of 53 | 15 | 1,083,080 | 1,052,080 | 2.86% | 25,017 to 25,880 | 62,881 to 65,433 |

- **The code gets longer**, for the token from 8,604 to 30,592 words of CASM and from 3,402 to 18,917 felts of Sierra. Both
  are part of what is declared, so such a class costs more to declare. The limit of the network for the CASM is 81,920.
- About 15,400 of the added words are two copies of one function, `transfer_from` and `transferFrom`. With `--words 20000`, `tools/unfold_class.py`
  puts these two back. The class then has 15,200 words, `transfer` is still unfolded, and `hc certify` accepts this class too.
- A version without the refunds that return next to nothing makes a `transfer` cheaper by another 1,100. The checker refuses it, because its
  search for a graph does not pass a refund that only the old program makes.
- **Do not combine it with `hc optimize`.** We tried both orders on the token. `hc certify NEW --original OLD` accepts the class of each tool
  alone, and it **refuses** both combined classes against the original, at the same helper function (`the checker rejects the
  graph`). It accepts each step against the class before it, but no command joins two such claims. The combination saves little more. With `hc optimize`
  second, all recorded calls together cost 1,127,052 gas in place of 1,132,782. Nearly all of that is in the constructor.

### Why other classes save less

Two things keep an entry point as it is. The table splits the gas of the recorded calls before the change by what
happened to the entry point that was called. We matched calls and entry points by selector. No script in the repository makes this table.

| Class | Gas before | Unfolded | Kept: a loop | Kept: refused by the checker |
| --- | ---: | ---: | ---: | ---: |
| death-mountain-renderer | 2,349,643 | 152,700 | 1,517,563 | 679,380 |
| golden-token | 1,137,103 | 341,720 | 323,913 | 471,470 |
| number-guess | 2,015,488 | 54,330 | 1,961,158 | 0 |
| openzeppelin | 1,195,932 | 848,970 | 346,962 | 0 |
| openzeppelin-account | 237,510 | 96,160 | 141,350 | 0 |
| openzeppelin-erc721 | 2,001,704 | 315,020 | 1,316,234 | 370,450 |
| openzeppelin-multisig | 1,750,370 | 306,210 | 1,261,080 | 183,080 |
| vesu | 998,410 | 307,470 | 617,240 | 73,700 |
| vesu-v2 | 1,083,080 | 235,130 | 783,950 | 64,000 |

- **A loop.** An entry point with a loop stays as it is, also if the loop is in a function that it calls. This holds for 68% of
  the gas in the eight classes other than the token: for nearly all of number-guess, and for the constructors of most classes. A later version could keep the loop as a call.
- **The checker refuses the unfolded entry point.** This holds for 16% of the gas in these eight classes, and it happens to ordinary calls without any loop. For the ERC721 these are
  `transfer_from` and `is_approved_for_all`. For the renderer they are `mint`, `approve` and `transfer_from`, for golden-token
  `royalty_info`, for the multisig `is_signer`, and for both Vesu classes `delegation`. The checker gives one of two reasons. "The programs differ" means that it could not match
  the two programs from some place on (`transfer_from`, `approve`, `mint`, `royalty_info`). "Can cost more" means that it found
  places where the new program can cost up to 100 gas more (`is_approved_for_all`, `is_signer`, `delegation`). We did not look for the cause of each refusal.

The report of `tools/unfold_class.py` names the reason for each function. An entry point that is unfolded can also save nothing.

To repeat it, with the files of [the measurements](../../bench/contracts/REPRICE.md#reproduce) and `HC_OPT` set:

<!-- not run: it needs the public classes -->
```sh
python3 -I bench/contracts/unfolded.py --ekubo "$CLASSES" --decoded build/decoded-ekubo --ecosystem "$work" \
  --only openzeppelin --save build/unfolded --out build/unfolded.json
python3 -I bench/contracts/spending.py --ekubo "$CLASSES" --decoded build/decoded-ekubo --ecosystem "$work" \
  --only openzeppelin --saved build/unfolded --ceiling bench/contracts/spending.json --out build/unfolded-spending.json
```
