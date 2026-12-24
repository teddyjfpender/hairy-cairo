# 29. Programs that do the same

`hc-check sierra-same OLD NEW I:J...` compares function `I` of one Sierra program with function `J`
of another, for example after a refactoring, a Cairo upgrade or a new compiler pass. The two
programs may come from separate compilations. The answer for each pair is one of two:

- `same`, with the evidence `proved`: the Lean theorem `HairyCairoChecker.Same.same_sound` covers it;
- `not decided`, with the statement of each program where the search stopped and the reason. This
  does not mean that the behaviour changed.

The exit code is 0 if all pairs are the same, 2 if one is not decided and 3 on an error. The JSON has the format
`hc-check/same/v1`. With the word `explain` after the pairs, it also has what both programs hold at the
obstacle. The command works on Sierra files.

## 29.1 The claim

[`Alike`](../../spec/HairyCairoSpec/Improve/Alike.lean) says that whatever one function can show, the
other can show too, in both directions: the same system calls with the same data, the same replies in
the same order, the same ending (return or panic) and the same data. It holds for all arguments,
all hosts, all prices and budgets, for the runs of the reference prover and for every run that a
verifier accepts. The reference prover gets stuck in both functions or in neither.

**The exception.** Gas is not compared. A withdrawal of gas may succeed or fail whatever the wallet
holds, so no price occurs in the claim or in the input of the checker. If one run fails a withdrawal,
some run of the other function fails the matching withdrawal. In a real call one program may run
out of gas and the other not. `Alike.agree` reads the claim for two such calls: if both end, neither
runs out of gas, and the replies of the host do not depend on gas, then they show the same.

The amounts of gas that a program hands to a contract it calls, gets back and leaves are not compared
either. [Chapter 25](25-improvement.md) is about gas.

## 29.2 What the claim is about

As in chapter 25 the subject is Sierra on values. The claim does not reach CASM.
What a reader has to trust besides Lean:

- [`Improve/Values.lean`](../../spec/HairyCairoSpec/Improve/Values.lean) and
  [`Improve/Operations.lean`](../../spec/HairyCairoSpec/Improve/Operations.lean), the meaning of
  Sierra on values;
- [`Same/Functions.lean`](../../spec/HairyCairoSpec/Same/Functions.lean), the functions that the checker
  computes: arithmetic, comparisons, conversions between integer types, structs, enums and arrays;
- [`Same/Meaning.lean`](../../checker/HairyCairoChecker/Same/Meaning.lean), which says what each
  libfunc does. Both programs live in one `World`, which gives a meaning to every libfunc that these
  files leave open. The theorem holds in all worlds. `Same/Meaning.functions` lists those that are
  assumed to have a result for all operands of their types that depends on the operands alone;
- the premise `World.Shaped`: a system call can read every reply that is not garbled, and binds as many
  results as its declaration says;
- the reader of the Sierra file.

`tools/check_same.py` compares the number of operands, cursors and results that `Same/Meaning.lean` gives each
libfunc with the signatures of the pinned compiler, on all programs of the corpus.
`tools/check_same_values.py` tests what the checker computes: for each kind of function it runs small
programs on the official runner, at the borders of the types, and the checker has to prove the result of
the run and must not prove another one.

A function that can read the gas that is left, for example with `get_unspent_gas`, is not decided.
Neither is one that uses a coupon or a cheatcode.

Arguments are values, and the claim does not compare the declared types of the parameters. For entry
points of a contract these are fixed, apart from the builtins.

Types count by their contents: a renamed struct is the same type, and two structs with the same
members in the same order are too. Sierra has no operation that depends on the name.

## 29.3 How it is checked

[`Same/Renumber.lean`](../../checker/HairyCairoChecker/Same/Renumber.lean) spells every type and libfunc
out, so that no number is left in it, and gives equal ones a common number. `merge_sound` proves
that both programs keep their meaning. Statements, variables and functions need no common numbers,
because the graph pairs any with any. Only the function in question is an entry point. Unused
functions play no part.

The search ([`Same/Build.lean`](../../checker/HairyCairoChecker/Same/Build.lean) and
[`Same/Join.lean`](../../checker/HairyCairoChecker/Same/Join.lean)) is not trusted. It proposes a graph,
and `accepts` in [`Same/Graph.lean`](../../spec/HairyCairoSpec/Same/Graph.lean) checks it. `same_sound` rests on
the proof in [`Same/GraphSound.lean`](../../spec/HairyCairoSpec/Same/GraphSound.lean).

A node of the graph pairs a statement of one program with a statement of the other. It gives every
variable an expression over names for unknown values, which both programs share, and it lists what the
branches that were taken say about these expressions. Three kinds of steps lead on:

- One program moves alone. It may run any function of known values, also one that can fail or branch, jump,
  enter or leave a function, and take a refund of gas. For a branch the graph has a node for each
  outcome, or only one if the outcome is known. Each program may only make a limited number
  of such moves before both move, so neither can run for ever while the other waits.
- Both make the same operation with equal operands: a system call, a withdrawal of gas, a squash of a
  dictionary, or an operation whose result a prover can choose, such as `u128_guarantee_mul`.
- Both call functions that the graph pairs. The pair has a list of ways to return, each with the results
  of both functions and with what is known then. This works for recursive functions too.

Because pure operations happen alone, their order does not matter. Neither does the order of checks that
fail in the same way. Two expressions are equal if they have the same form after these laws, which
[`Same/Expressions.lean`](../../spec/HairyCairoSpec/Same/Expressions.lean) proves:

- operations on constants are computed. This covers storage addresses that one of the two compilations
  computed;
- sums and products do not depend on the order of the operands. Adding 0 and multiplying by 1 change nothing;
- `x - y` is zero if `x = y`, `x < 1` if `x = 0`, and nothing is below 0;
- a check for the last number of a type is the check that adding 1 overflows;
- after a comparison, the result of a checked addition, subtraction or conversion is the plain one;
- a struct, an enum value or an array that is built and taken apart gives its parts, and the other
  way round.

`enum_match`, `enum_match_v2` and `enum_snapshot_match` have one meaning. The kernel tests in
[`Same/Controls.lean`](../../spec/HairyCairoSpec/Same/Controls.lean) accept each rule once and refuse a wrong
use next to it: other operands, the other branch, a bound that is off by one, two different failures in
another order, a system call moved before a check, and forged facts, results and ranks in the graph.

The search gives up on an entry point after 300,000 nodes and names the place that it reached.

## 29.4 What is not decided

These harmless changes are not proved today:

- another order of system calls, storage accesses or events. The claim itself says that the order is the
  same, so this is a limit of the claim, too. A check that moves over a storage read is an example, because
  a run that fails then shows another list of system calls;
- a loop in another form, such as `while` for `for`, or a loop that one compilation unrolled. The number of
  withdrawals of gas differs, and with little gas one program can stop where the other goes on;
- another order of operations whose result a prover can choose, such as two multiplications of `u128`;
- another set or order of builtins in the signature of the function. The parameters are compared by
  position, so both functions need the same number of them;
- arithmetic identities other than those above, such as another way to bracket a product;
- some pairs of functions where the search does not find how the results belong together.
