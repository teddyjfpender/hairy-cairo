# 25. Programs that never cost more gas

`hc optimize-sierra --never-dearer` keeps a rewrite only at the call sites where a checker shows
that the new program never costs more gas than the old one, on any path. `hc-check
sierra-improves` gives the verdict, and `HairyCairoChecker.Improve.improves_sound` is the Lean
theorem behind it.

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

`q` can succeed where `p` ran out of gas. A program for which that matters should keep the
original charges.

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

A program that can read its remaining gas in any other way is refused.

The claim covers the functions in the price file and what they call. A rewrite in a function that
no entry point reaches is not checked.

## 25.3 The checker

An untrusted builder walks both programs in step and proposes a graph
(`checker/HairyCairoChecker/Improve/Build.lean`). A node pairs a statement of each program and
records:

- variables that hold the same value, by class, and ranges for the limbs of a class;
- calls that only one program has opened, which is how an inlined body meets its call;
- the least amount by which the new wallet is ahead, and the same at the return of the function;
- the next move: the same operation, the same call, a replaced call, a return, or a step of one
  program alone that only moves values.

`Improve/Graph.accepts` checks each node with its successors. A withdrawal may cost more than before
only by the amount that the wallet is ahead. At a request and at the return of an entry point that
amount must not be negative. `Improve/GraphSound.accepted` proves that an accepted graph gives both
relations, including for loops and recursion.

A replaced call needs a law, which is a proof that two decision trees agree under stated ranges
(`Improve/Laws.lean`). There are four, for a wide product with short or equal operands. The checker
runs each replaced function symbolically and compares the tree with that of the law. A product
claim counts only after the statement that checks it, because a prover can choose any product
before.

## 25.4 Refused sites

The search starts with all sites of a rewrite and splits the set while the checker refuses it. Each
candidate is compared with the original program. A site that can cost more on one path is dropped
and reported on standard error. Its savings on other paths do not count.

`--verify` takes the sites from the certificate, rebuilds the program and asks the checker once.

The checker covers `--specialize-products`, `--inline`, `--inline-branches` and the removal of
jumps. The option conflicts with the other rewrites, which have no rule here yet.
