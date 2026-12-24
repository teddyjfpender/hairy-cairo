# Operation workbench

`hc op FILE` checks a new or changed Sierra operation. You describe the operation once and say what
it computes. One command then compiles it with both backends, tests it, looks for wrong results
that a dishonest prover could get accepted, checks its price and states what must be proved in Lean.

It is for people who change the compiler: a cheaper template for an operation of Cairo, or an
operation that Cairo does not have. Nothing that it accepts becomes part of the compiler. A
certificate covers an operation only after its proof has joined the checker by hand.

## Example

```text
extension my_operations

# r^2 <= v <= r^2 + 2r.
op my_u64_sqrt()
  in rc+2: RangeCheck, v: u64
  out rc: RangeCheck add, r: u32 tmp(0) ; ap 6 ; cost 8 rc 3
code
  bounded, square, rest, twice, diff, r = tmp
  hint SquareRoot(value=v) -> dst=r
  bounded == r + (RC - 2^32)
  put rc bounded
  square == r * r
  rest == v - square
  put rc rest
  twice == r + r
  diff == twice - rest
  put rc diff

meaning my_u64_sqrt
  like u64_sqrt
  take => sqrt(v)
```

```sh
make hs rs lean
export HC_HS="$(cd hs && cabal list-bin --offline hc-hs)" HC_ORACLE="$PWD/rs/target/release/hc-oracle"
rs/target/release/hc op conformance/operations/recreated.sierra-ops \
  --lean spec --proofs conformance/operations/proofs -o build/operations
```

```text
my_u64_sqrt (conformance/operations/recreated.sierra-ops:42, not part of Cairo)
  compared  backends   the Rust and Haskell backends emit the same 9 words and 1 hint
  compared  signature  the places of 2 outputs and 1 ap change match the code
  compared  price      each price has the steps and range checks of the dearest path, of 1 path
  measured  runs       400 runs on cairo-vm agree with the meaning
  measured  dishonest  none found on 60 inputs. ... This is a search, not a proof
  measured  checks     3 of 3 lines with range checks are needed: ...
  compared  official   400 runs give the same results as u64_sqrt
  compared  official   main costs 1010 gas, u64_sqrt 1180 (other code)
  estimated main       8 steps, 3 range checks, 0 memory holes, price 1010 gas
  measured  main       400 inputs ended here
  proved    each run that ends has the stated meaning, also with a dishonest prover, by Lean. ...
```

If you leave out `put rc bounded`, the tool gives the line and a run that cairo-vm accepts:

```text
FAIL recreated.sierra-ops:48: a dishonest prover can end in main with
[60153992292001128773238055242035448132] for v = 0, and cairo-vm accepts it.
```

## The file

Operations use [the format of the shipped descriptions](../libfuncs/README.md#operation-descriptions).
They can use its functions and procedures. An operation with a shipped name replaces the shipped one
in this run only. Two more blocks say what to test. The backends never see them.

| Block | Meaning |
|---|---|
| `meaning NAME` | What the operation computes, over exact integers. |
| `like NAME` | A shipped operation with the same meaning. Its results and prices are compared. |
| `given c` | Inputs without `c` are not tested, and the Lean goal assumes `c`. |
| `let x = e` | Names a value. |
| `take @Label if c => a, b` | The branch and its output cells, without builtins. The first row that applies counts. The label is empty for the first branch. |
| `try NAME(u8, 5)` | A specialisation to test. An operation without generic arguments needs none. |

The parameters have the names of the `in` line. `/` and `%` round down. `lo(T)` and `up(T)` are the
limits of a type argument. There are also `min`, `max`, `abs`, `sqrt`, `bitand`, `bitor`, `bitxor`,
`felt(x)` for `x` modulo the prime and `inverse`.
An output `_` can have any value. An output `owed(e)` should be `e`, but this operation
does not check it. A later one has to, as `u128_mul_guarantee_verify` does for
`u128_guarantee_mul`.

## What the lines say

| Line | Basis | Meaning |
|---|---|---|
| `backends` | compared | Two independent compilers emit the same words and hints. |
| `signature` | compared | The declared places of the outputs and the `ap` changes match the code. The line counts those that it does not compare, such as an output that is a parameter. |
| `price` | compared | The price of each branch has the steps and range checks of its dearest path. Too low and too high both fail. The line names what it does not compare, such as other builtins. |
| `runs` | measured | Honest runs on cairo-vm give the results of `meaning`. Inputs are the limits of the types, values near the constants of the code, related values and random ones. `--seed` changes them. |
| `dishonest` | measured | A search for memory that passes all assertions and range checks with a wrong result. The basis is `unknown` if the search could not run. The exit code is still 0. |
| `checks` | measured | The same search with one line of range checks left out. |
| `official` | compared | Results and prices of the operation after `like`. |
| the label of a branch | estimated, measured | What the paths of the emitted code cost, and how many inputs ended there. |
| `proved` | proved | Lean accepted a proof of the goal: no run that ends has a wrong result, for all inputs that `given` allows. |

A failure starts with `FAIL`, has the line of the description, and makes the exit code 1. A `note`
fails nothing. An error, such as a file that cannot be read, has the exit code 2.

### The search

The search knows every constraint of a path. It solves linear equations, computes which values pass
the range checks, also where a product wraps around the prime, and tries values at the limits.
Everything that it reports ran on cairo-vm without hints, so a reported run is real. Finding nothing
proves nothing. The output says for how many inputs every choice was tried.

If the search finds no use for a range check, the check may be redundant, or needed only for rare
inputs. The `e` check in [u256_checked_mul](../conformance/operations/u256_checked_mul.sierra-ops) is
of the second kind: the search misses it, and the Lean proof fails without it.

It covers code that uses range checks only. For other builtins the line says so.

### The Lean goal

`--json` prints the report as JSON, `hc-op/v1`, and `--report FILE` writes it to a file.

With `-o DIR`, the tool writes a page, a Lean file for each operation and the same JSON as `report.json`. The Lean
file has the emitted code, `meaning` and `Goal`. The goal says that for every input, and for every
memory that satisfies the assertions, the code leaves by one of its branches with the declared `ap`,
at most the declared steps and range checks, and outputs that `meaning` allows if the range-checked cells are below
`2^128`. [Operation.lean](../spec/HairyCairoSpec/Refine/Operation.lean) defines this.

`--lean spec` lets Lean check the goal and try a proof. It succeeds alone when the code has no
products of unknown cells. Of the 64 shipped specialisations in
[official.sierra-ops](../conformance/operations/official.sierra-ops), it proves 36. For the rest, the
file ends with a start for a proof by hand. Put a finished one into a directory as `NAME.lean` and
pass it with `--proofs DIR`. The proof is then checked against the code of today.
`sorry` and new axioms are refused.

The limits of such a proof:

- The arguments are in the parameter cells of a function. References to other cells or to
  immediates give other instructions, which the goal does not cover.
- It covers the range-check builtin only.
- It assumes that range-checked cells are below `2^128`, as everywhere in this project.
- No certificate uses it.

## Compile a program with it

`hc compile PROGRAM --operations FILE -o CASM` compiles Sierra that uses the operations of a file. It
is off by default, gives no certificate, cannot be combined with the options that ask for one, and says so.

## Samples

| File | Contents |
|---|---|
| [recreated.sierra-ops](../conformance/operations/recreated.sierra-ops) | Three operations of Cairo, written again from what they compute |
| [u256_checked_mul.sierra-ops](../conformance/operations/u256_checked_mul.sierra-ops) | A new operation, not part of Cairo |
| [official.sierra-ops](../conformance/operations/official.sierra-ops) | Meanings of shipped operations |
| [proofs](../conformance/operations/proofs) | Lean proofs by hand |

The three recreated operations agree with the official ones on all runs, and Lean proves all three.
`my_u8_add` came out as the same code and `my_u64_divmod` at the same price. `my_u64_sqrt` needs three range
checks and 1,010 gas, where the official one uses four and 1,180.

The new operation multiplies two `u256` values and leaves by a second branch on overflow. Lean proves
it. On [377 recorded contract calls](../bench/operations/README.md), it would save 8.36% of the gas of
the official compiler's code, and 3.22% on top of `hc optimize --contract`.

`make check-operations` runs the samples and 15 seeded mistakes, such as a missing range check, a wrong
`ap` change, a wrong price and swapped branches. Each must fail at the right line.
