# 29. Programs that do the same

`hc-check sierra-same OLD NEW I:J...` compares function `I` of one Sierra program with function `J`
of another, for example after a refactoring, a Cairo upgrade or a new compiler pass. The two
programs may come from separate compilations. The answer for each pair is one of two:

- `same`, with the evidence `proved`: the Lean theorem `HairyCairoChecker.Same.same_sound` covers it;
- `not decided`, with the statement of each program where the search stopped and the reason. This
  does not mean that the behaviour changed.

The exit code is 0 if all pairs are the same, 2 if one is not decided and 3 on an error. The JSON has the format
`hc-check/same/v1`. The command works on Sierra files. There is no command for contract classes yet.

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
- [`Same/Meaning.lean`](../../checker/HairyCairoChecker/Same/Meaning.lean), which says what each
  libfunc does. Both programs live in one `World`, which gives a meaning to every libfunc that this
  file leaves open. The theorem holds in all worlds. `Same/Meaning.functions` lists those that are
  assumed to have a result for all operands of their types that depends on the operands alone;
- the premise `World.Shaped`: a system call can read every reply that is not garbled, and binds as many
  results as its declaration says;
- the reader of the Sierra file.

`tools/check_same.py` compares the number of operands and results that `Same/Meaning.lean` gives each
libfunc with the signatures of the pinned compiler, on all programs of the corpus. It does not test
what a libfunc computes.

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
because the graph of chapter 25 pairs any with any. Only the function in question is an entry point. Unused
functions play no part.

The search ([`Same/Build.lean`](../../checker/HairyCairoChecker/Same/Build.lean)) is not trusted. It
proposes a graph and `Improve.accepts` checks it, without prices. One program may move alone to

- move, copy or drop a value, or make a constant or a struct;
- take apart a struct or match on a variant that was built before, in this program or the other;
- negate a known boolean;
- enter or leave a function that is not recursive, so inlining and helpers do not matter;
- take a refund of gas;
- run a function of its operands, such as a hash or `array_append`. If the other program runs it later
  with equal operands, the results are equal.

`enum_match`, `enum_match_v2` and `enum_snapshot_match` have one meaning. The kernel tests in
[`Improve/Controls.lean`](../../spec/HairyCairoSpec/Improve/Controls.lean) accept each of these moves
once and refuse a wrong one next to it.

## 29.4 What is not decided

These harmless changes are not proved today:

- another order of operations that can fail or that branch, such as two overflow checks or the parts of
  a condition;
- another order of system calls. Another order of two storage writes to different addresses is an example.
  The claim itself says that the order is the same, so this is a limit of the claim, too;
- a loop in another form, such as `while` for `for`, or a recursive function whose state changed;
- taking apart an unknown struct in one program only;
- another set or order of builtins in the signature of the function. The parameters are compared by
  position, so both functions need the same number of them;
- arithmetic identities, such as another order of the operands of an addition.
