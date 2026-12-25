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
2. from Sierra to CASM. The lowering proofs of this repository cover their own claims, and nothing
   connects them with this theorem yet.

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
