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

The same file has a rule with swapped operands, one that is dearer, and one that is right but has no
proof:

```text
  u8_overflowing_sub(a, b)
    measured  wrong on 28 of 35 inputs. The smallest found: a = 1, b = 0
    measured    before (0, 1), after (1, 255)
    refused   by the checker: OBL-IMPROVE: the programs differ at function 0, old row 2, new row 2
```

In `before` and `after` the first number is the branch, as an enum of the branches stores it, and the
results follow.

## The rule language

A file has one or more rules. A rule starts with `rule NAME`. Lines that are set in continue the line
above, and `#` starts a comment. Operands leave out builtins such as the range check: the engine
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

[`library.rules`](../rs/hc-cli/src/engine/library.rules) has the rules that ship, and
[`samples.rules`](../conformance/rules/samples.rules) those of the tests.

## What the report says

| Word | Basis |
| --- | --- |
| `proved` | `hc-check sierra-improves` accepted it: for all inputs the results, requests and replies are equal and no path costs more gas, up to the point where the old program runs out ([chapter 25](spec/25-improvement.md)) |
| `measured` | Runs of the pinned compiler's code on its VM |
| `estimated` | Calculated from solved prices. The solved price ranks versions and predicts no call |
| `reported` | Read from the programs: where a rule applies, and how often recorded calls run it |

`refused` gives the reason of the checker. It does not mean that the rule is wrong. `needs` says what
is missing for a proof: a meaning for an operation, a law for the equation, or another claim, because
the theorem keeps every request to the system. `not run` says why a use could not run by itself.

For each kind of use, the lab writes a program with just the lines of the rule. Their operands are its
arguments. It runs the program before and after on the ends of each range, the constants of the use
and their neighbours, and makes a counterexample smaller while it still fails. If the checker ever
accepted a use that a run refutes, the command would stop and say so.

`--on` takes Sierra files and directories. `input.entries.json` next to a program has the prices of its
entry points. Without it, functions that nobody calls count as entry points with a high price.
`visits.json` says how often recorded calls run each statement, and
[`visits.py`](../bench/contracts/visits.py) writes it for the recorded calls of this repository.
`--judge N` tries all uses in `N` whole programs, alone and together with the default rules. `--json`
prints the report as JSON, `hc-rule/v1`, and `--report FILE` writes it to a file. The exit code is 1 if a run speaks against the rule, and 2 on an error.

## Find candidates

```sh
rs/target/release/hc rule --mine --on DIR .. --limit 10
```

The search looks for an operation that runs again on the same operands, that has only constant
operands, whose types leave one outcome, that has 0 or 1 as an operand, for a storage read of the same
address, and for a match on a value that was just computed. It ranks them by the gas of the recorded
calls and by the number of programs. That gas is the price of the operation at its dearest branch
times its runs. The replacement can cost something too, so it is not a forecast of the saving. Where the language
can say it, the report has a rule to start from.

## Limits

- A rule replaces one operation. The operations before it stay, unless nothing else needs them.
- The matcher skips functions with loops inside one body. Sierra from Cairo has none.
- The runs cover numbers, `bool` and structs of nothing. A use with arrays or other values does not run
  by itself, but the checker still decides about it in the whole program.
- The runs are samples. Only `proved` covers all inputs.
- The checker works on values. It does not show that the compiled CASM is right. That is the subject of
  the [compiler checker](spec/02-trust-base.md).
