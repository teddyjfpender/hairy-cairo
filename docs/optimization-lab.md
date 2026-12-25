# Optimization lab

`hc rule` tries a rewrite of Sierra before anybody builds it into a compiler. You write the rewrite
as a pattern with conditions. One command then says where it applies, what it saves on every path,
whether the proved checker accepts it for all inputs, the smallest input on which it is wrong or
dearer, what is missing for a proof, and how it combines with the rules that exist. `--mine` goes the
other way: it reads programs and proposes operations that a rule could save.

It is for people who work on the compiler, and for Cairo developers who see a costly pattern in their
own contract. A rule that you wrote can be used at once with `hc optimize --contract --pattern FILE`.
That does not extend what is trusted: `hc-check` still compares the whole program with the original
and refuses each use that it cannot show to be right and never dearer.

## Example

```text
rule same-divmod
# A division by the same number has the same quotient and remainder.
given 0(q, r) = u32_safe_divmod(a, b)
find u32_safe_divmod(a, b)
then 0(q, r)
```

```sh
make rs lean
export HC_ORACLE="$PWD/rs/target/release/hc-oracle" HC_CHECK="$PWD/checker/.lake/build/bin/hc-check"
rs/target/release/hc-oracle compile conformance/rules/lab.cairo -o build/lab.sierra.json
rs/target/release/hc rule conformance/rules/samples.rules --on build/lab.sierra.json
```

```text
  0(r1, r2) = u32_safe_divmod(a, 10)
  u32_safe_divmod(a, 10)
    reported  1 use in 1 program
    measured  equal results on 10 inputs
    measured  path 1: 2720 -> 1710 gas with the code around it, 10 inputs
    proved    equal results and never more gas, for all inputs, until the old code runs out of gas. ...
```

The same file has a rule with swapped operands, one that is dearer, one whose proof needs an equation
between two operations, and one that is right but has no proof:

```text
  u8_overflowing_sub(a, b)
    measured  wrong on 28 of 35 inputs. The smallest found: a = 1, b = 0
    measured    before (0, 1), after (1, 255)
    refused   by the checker: OBL-IMPROVE: the programs differ at function 0, old row 0, new row 0
```

In `before` and `after` the first number is the branch, as an enum of the branches stores it, and the
results follow.

## The rule language

A file has one or more rules. A rule starts with `rule NAME`. Lines that are set in continue the line
above. `#` starts a comment, and the report shows the comments directly above and below `rule NAME`. An
empty line separates a comment from the next rule. Operands leave out builtins such as the range check: the engine
passes them on.

| Line | Meaning |
| --- | --- |
| `given B(r, ..) = OP<..>(x, ..)` | This operation has already run on every path, and took branch `B` with these results |
| `find OP<..>(x, ..)` | The one operation that the rule replaces |
| `when ..` | A condition. All of them have to hold |
| `with y = OP<..>(..)` | A new operation with one result, for use further down |
| `then B(x, ..)` | Go on at branch `B` with these results. Nothing runs |
| `then compute` | The operands are constants. Compute the branch and the results now |
| `then OP<..>(..) {0(r) => 1(r), ..}` | Run this instead. Each of its branches goes on at a branch of the old one |

- `OP` is a name, or a capital letter for any operation. `when F in {u8_eq, u16_eq}` limits it.
- `<A, n>` binds types and numbers. `<*T>` binds all that are left, and no brackets means that they do
  not matter. A type can be spelled out, as in `<BoundedInt<0, 255>>`.
- `(a, b)` binds values and `(*x)` all that are left. The same name is the same value. Copies, stores
  and moves in between do not matter. A number stands for a constant.
- Conditions compare numbers with `<`, `<=`, `==` and `!=`. A number is a literal, a value that is
  constant at the use, a generic argument, `min(x)` or `max(x)` for the range of a type, or a sum,
  difference, product, quotient, remainder or power (`^`) of these. `when const x` asks for a constant.

An operation that does not exist, or a branch that it does not have, is an error with the line.

[`library.rules`](../rs/hc-cli/src/engine/library.rules) has the rules that ship, and
[`samples.rules`](../conformance/rules/samples.rules) those of the tests.

## What the report says

| Word | Basis |
| --- | --- |
| `proved` | `hc-check sierra-improves` accepted it: for all inputs the results, requests and replies are equal and no path costs more gas, up to the point where the old program runs out ([chapter 25](spec/25-improvement.md)). Under `proof`, Lean accepted a proof of the equation, which says nothing about gas |
| `measured` | Runs of the pinned compiler's code on its VM |
| `estimated` | Calculated from solved prices. The solved price ranks versions and predicts no call |
| `reported` | Read from the programs: where a rule applies, and how often recorded calls run it |

`refused` gives the reason of the checker. It does not mean that the rule is wrong. `needs` says what
is missing for a proof: a meaning for an operation, [an equation](#prove-a-rule), or another claim,
because the theorem keeps every request to the system. `not run` says why a use could not run by itself,
or why the rule does not rewrite it. A run can also leave before the operation that the rule
replaces, for example at a `given` that needs one exact number. It counts neither as an equal result nor as a saving.
Only if such a run is wrong or dearer, it speaks against the rule. The JSON has the number of all `inputs` and of those that `reached` the operation.

For each kind of use, the lab writes a program with just the lines of the rule. Their operands are its
arguments. It runs the program before and after on the ends of each range, the constants of the use,
their sums and products and the neighbours of all these. Then it looks for inputs that get to each branch of `find`
and to the values that decide there: for `u64_eq(q, 5)` behind a division by 1000 these are 4999, 5000 and 5999. It
makes a counterexample smaller while it still fails. If no run took one of the branches, `open` names the branch, and the rule counts as unknown until a proof or
[a solver](#ask-a-solver) covers it. If the checker ever
accepted a use that a run refutes, the command would stop and say so.

Only runs that come to the line of `find` count, because the others leave at a line of `given` and say nothing about
the rule. The report has their number, for example `13 of 51 inputs get to the lines of find`. If none does, the
use counts as `not run`.

If no program has a use of the rule, the lab makes some from its text. It picks types, constants and
branches that the rule allows, and marks such a use with `made from the text of the rule`. This tests
the rule. It does not show that a contract has the pattern.

`--on` takes Sierra files and directories. `input.entries.json` next to a program has the prices of its
entry points. Without it, functions that nobody calls count as entry points with a high price. A function
without a branch has exactly one price, so the functions that it calls take its place.
`visits.json` says how often recorded calls run each statement, and
[`visits.py`](../bench/contracts/visits.py) writes it for the recorded calls of this repository.
`--json` prints the report as JSON, `hc-rule/v1`, and `--report FILE` writes it to a file.

The answers for each kind of use come first and take seconds. Then `--judge N` tries all uses together
in `N` whole programs, 3 unless you say otherwise, alone and with the default rules. Each program goes
through the whole optimizer several times, which takes minutes for a large contract. `--judge 0`
leaves this out. Progress goes to standard error, with the
result of each of the three steps of a program, and the file of `--report` has the finished parts at any
time. Until the end its `result` is `null`. The field `complete` says whether programs are missing.

| Exit code | Meaning |
| --- | --- |
| 0 | For each rule at least one kind of use ran up to `find` or was proved, no run speaks against it, and no branch of `find` is left open |
| 1 | A run gives another result or costs more, or Lean refuses the file of `--proof` |
| 2 | An error, such as a file that cannot be read |
| 3 | Nothing could be tested for one of the rules, or no run took a branch of `find` and no proof and no solver covers it. `--allow-unknown` makes it 0. |

## Ask a solver

`--solver z3` asks an SMT solver that you have installed whether an input makes the rule wrong. For each kind of
use, the command writes the lines of the rule as arithmetic on whole numbers, with the ranges of the types and the
constants, and runs the program with the name of that file. Any solver that reads SMT-LIB 2 will do. It gets
20 seconds for a question.

```text
    measured  wrong on 9 of 30 inputs. The smallest found: a = 123456789000
    measured  z3 found an input too, and it is among these runs
```

- An input from the solver counts only if the VM shows the mistake too.
- If the solver finds none, the line says `reported`. Nothing here checks that answer, so it is no proof, and no
  program changes because of it. It says nothing about gas. It is a quick reason to go on to `--lean`, or to stop.
- The question knows the types of the operands. So it can answer where [an equation](#prove-a-rule) cannot.
- Operations on bits, conditions on operands that are not numbers, and `then compute` have no form as a question.
  `open` says so.

## Prove a rule

The checker sees that an operation has a known outcome if its operands are constants, if the same
operation has run before, or if its library has an equation for the case. An equation says: where these
operations ran with these branches, this operation takes that branch and gives those results.

```text
rule add-back
# a - b does not borrow, so adding b gives a.
given 0(c) = u128_overflowing_sub(a, b)
find u128_overflowing_add(c, b)
then 0(a)
```

`hc rule FILE --on DIR --lean spec` writes the rule as an equation and lets Lean prove it. `spec` is the
directory of this repository after `make lean`. The output has the text for the library:

```text
proof
  proved    the equation, by Lean: `find` after the lines of `given` always takes the branch and gives the results of `then`. This says nothing about gas
  next      add this to spec/HairyCairoSpec/Improve/Rules.lean, name it in `library` and build hc-check:
     | /-- a - b does not borrow, so adding b gives a.
     | `var 0` is a, `var 1` is b. -/
     | def addBack : Equation where
     |   op := .addOver
     |   args := [res .subOver 0 1 0 [var 0, var 1], var 1]
     |   branch := 0
     |   results := [var 0]
     |   sound := by equation
```

`next` is missing if the checker accepts every kind of use already, as for this rule, which is in the
library. An entry cannot be written down without its proof, so a new one adds nothing to what is
trusted. The checker's theorem holds for every list of equations. After `lake build` in `checker`, `hc rule`
and `hc optimize --contract --pattern FILE` accept the uses that the equation covers.

If the automatic proof does not get through, the report shows the numbers that are left:

```text
  open      the automatic proof does not get through. These are the numbers that are left. ...
            unsolved goals
            ...
            a✝ : x✝ ≤ x✝¹
            ⊢ 0 < x✝¹ ∧ 0 = x✝ / x✝¹ ∧ x✝ = x✝ % x✝¹
```

Here the goal is false for equal numbers, the runs show it too, and the rule should ask for the other
branch.

For a goal that is true, `--proof FILE` writes a Lean file with the statement. `lake env lean FILE` in
`spec` shows what is left. Finish the proof there and run the same command again. Lean then checks that
the file proves the equation of the rule, without other axioms. The statement is compiled apart from the file, so
options, notations and printed text in the file cannot change what it means. The file can import only modules of Lean and of
`HairyCairoSpec`.

**Use only a file that you wrote or have read.** A Lean file is also a program, and it runs with your rights while Lean reads it.
Another process judges the compiled file, but this cannot prevent everything: code in the file could change the built
`HairyCairoSpec`, Lean or `hc` itself, or go on in the background and change files later. Then a wrong proof can be accepted.

For example, this proves that dividing
by `b` and then by `c` gives the same as in the other order:

```lean
  equation_numbers
  constructor <;> simp only [Nat.div_div_eq_div_mul, Nat.mul_comm]
```

The form covers sums, differences and short divisions of `u8` to `u128`, `bitwise`, sums and products in
the field, `u128s_from_felt252` and `u128_is_zero`, with numbers and named values as operands. It has no
conditions and no replacement by another operation.

An operand counts as any value, whatever its type. So the rule that `bitwise(x, 0)` gives 0 is right, and
its goal is still false: nothing there says that `x` is below `2^128`. The same holds for a `u128` that
becomes a `felt252` and comes back. Such a rule can have a proof if an earlier line of `given` has `x` as
an operand of a checked sum or difference. A division gives no such bound: one equation covers the
divisions of all widths. The checker would need the types of the program for more. [A solver](#ask-a-solver) knows
the types, but its answer is no proof.

## Find candidates

```sh
rs/target/release/hc rule --mine --on DIR .. --limit 10
```

The search looks for an operation that runs again on the same operands, that has only constant
operands, whose types leave one outcome, that has 0 or 1 as an operand, for a storage read of the same
address, and for a match on a value that was just computed. It ranks them by the gas of the recorded
calls and by the number of programs. That gas is the price of the operation at its dearest branch
times its runs, so it is an upper bound: the replacement can cost something too, and another line may
still need the operation. Each candidate has its share of the gas of all recorded lines, where each line
counts with its cheapest branch, so that no share is too small. Candidates
that no shipped rule covers come first. The first lines give the sum of these, where an operation that
two candidates name counts once. Where the language can say it, the report has a rule to start from.

## Limits

- A rule replaces one operation. The operations before it stay, unless nothing else needs them.
- The checker sees that an operation of `given` ran by a result of it that is still there. Cairo drops results
  that nobody needs. So a use can be `proved` by itself and `refused` in a program where the result was
  dropped before.
- `then OP(..) {..}` puts one operation in place of another. Its branches have to give the results that
  the old ones gave, in the same order, and each old branch needs one. A result cannot be a constant or
  a value from before. The report gives the line and the reason if a rule asks for more.
- The matcher skips functions with loops inside one body. Sierra from Cairo has none.
- The runs cover numbers, `bool` and structs of nothing. A use with arrays or other values does not run
  by itself, but the checker still decides about it in the whole program.
- The runs are samples, also those that aim at a branch. Only `proved` covers all inputs.
- The checker works on values. It does not show that the compiled CASM is right. That is the subject of
  the [compiler checker](spec/02-trust-base.md).
