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
  proved    no wrong result, by Lean: for all inputs of its types, every run that leaves the code gives
            what the meaning says, whatever the prover writes. Not proved: that each input has such a run. ...
```

If you leave out `put rc bounded`, the tool gives the line and a run that cairo-vm accepts:

```text
FAIL recreated.sierra-ops:48: a dishonest prover can end in main with
[60153992292001128773238055242035448132] for v = 0, and cairo-vm accepts it.
```

## The file

Operations use [the format of the shipped descriptions](../libfuncs/README.md#operation-descriptions).
They can use its functions and procedures. An operation with a shipped name replaces the shipped one
in this run only. Three more blocks say what to test and what it is for. The backends never see them.

| Block | Meaning |
|---|---|
| `meaning NAME` | What the operation computes, over exact integers. |
| `like NAME` | A shipped operation with the same meaning. Its results and prices are compared. |
| `given c` | Inputs without `c` are not tested, and the Lean goal assumes `c`. The report repeats `c` next to the runs and the proof, and `hc compile --operations` warns that nothing checks it. |
| `let x = e` | Names a value or a condition. `out0`, `out1` and so on are the names of the output cells, and an input with such a name has to be renamed if a row uses it. A name of an input hides a function with the same name. |
| `take @Label if c => a, b` | The branch and its output cells, without builtins. The first row that applies counts. The label is empty for the first branch. |
| `try NAME(u8, 5)` | A specialisation to test. An operation without generic arguments needs none. |
| `replaces NAME` | [The code that it could stand for](#is-it-worth-it), one operation of Cairo per line. |

The parameters have the names of the `in` line. `/` and `%` round down. `lo(T)` and `up(T)` are the
limits of a type argument. There are also `min`, `max`, `abs`, `sqrt`, `bitand`, `bitor`, `bitxor`,
`felt(x)` for `x` modulo the prime and `inverse`. The exception is an output of the type `felt252`: it is compared
modulo the prime, because its cell has no more. So for `a: u128` the code `a * a` agrees with the meaning `a * a`.
An output `_` can have any value of its type. An output `owed(e)` should be `e`, but this operation
does not check it. A later one has to, as `u128_mul_guarantee_verify` does for
`u128_guarantee_mul`. The proof says nothing about the value of such an output, and the report names it.

Every output also has to be a value of its declared type, in the runs, in the search and in the goal: a `u8` is below 256,
a `NonZero` is not 0, a `bool` is 0 or 1. For a type whose values the tool does not know, the line `types` says
`unknown`.

## What the lines say

| Line | Basis | Meaning |
|---|---|---|
| `backends` | compared | Two independent compilers emit the same words and hints. |
| `signature` | compared | The declared places of the outputs and the `ap` changes match the code. A number after `ap` is compared with the change on each path. The line counts those that it does not compare, such as an output that is a parameter. |
| `price` | compared | The price of each branch has the steps and range checks of its dearest path. Too low and too high both fail. The line names what it does not compare, such as other builtins. |
| `runs` | measured | Honest runs on cairo-vm give the results of `meaning`, with outputs that their types allow. If no input meets `given`, that is a failure. Inputs are the limits of the types, values near the constants of the code, related values and random ones. `--seed` changes them. |
| `dishonest` | measured | A search for memory that passes all assertions and range checks with a wrong result. The basis is `unknown` if the search could not run. The exit code is still 0. |
| `checks` | measured | The same search with one line of range checks left out. |
| `official` | compared | Results and prices of the operation after `like`. |
| the label of a branch | estimated, measured | What the paths of the emitted code cost, and how many inputs ended there. |
| `places`, `recorded` | compared, measured | Where the code after `replaces` occurs, and how often recorded calls run it. |
| `worth` | estimated | What the operation would save there. |
| `proved` | proved | Lean accepted a proof of [the goal](#the-lean-goal): no run gives a wrong result. Whether every input has a run is only measured. |

A failure starts with `FAIL`, has the line of the description, and makes the exit code 1. A `note`
fails nothing. One kind of note counts the memory cells that a path skips and the price does not pay for. An error, such as a file that cannot be read, has the exit code 2. A jump that no input took on
one side gets a note with its line, because the code behind it was not tested. The tool solves the conditions of
each path for inputs that reach it, so this is rare. An input that leads to `fail`, or to an assertion that
cannot hold, is a failure: the program has no proof there.

A hint has to exist in the pinned compiler. The message for an unknown name has the list.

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
at most the declared steps and range checks, and outputs that `meaning` and their types allow if the range-checked cells are below
`2^128`. [Operation.lean](../spec/HairyCairoSpec/Refine/Operation.lean) defines this.

`--lean spec` lets Lean check the goal and try a proof. It succeeds alone for most code without
products of unknown cells, also if a path has many sums with a carry
(`operation_linear` takes the reductions modulo the prime one by one). Of the 64 shipped specialisations in
[official.sierra-ops](../conformance/operations/official.sierra-ops), it proves 44.

For the rest the report says that nothing is proved. The file ends with a start for a proof by hand, and
`left_to_prove` in `report.json` has every goal that is left. To finish one:

1. Copy `NAME.lean` from the output directory to a directory of your own. Keep the name. The next run with `-o` writes its files again, so it
   refuses the directory of `--proofs`.
2. Run `cd spec && lake env lean FILE`. Lean shows the open goals with the lines of your file. Each is about
   numbers: what the assertions of one path say, and what the meaning wants.
3. Take the start of the proof out of its comment and replace the open steps until Lean says nothing.
4. Run `hc op` again with `--proofs DIR`. It checks the proof against the code of today and against the
   axioms that Lean itself has. It writes the code, the meaning and `Goal` itself, so a change of these in your copy
   has no effect. The goal is compiled apart from your file, and a small program in Lean gives every
   definition and theorem of your file to Lean's kernel again. So notations, printed text or options in the file
   cannot make a wrong proof count. The file can import only modules of Lean and of `HairyCairoSpec`, because the kernel does not see
   imported modules again. If a proof is missing, a warning names the files in `DIR` that
   belong to no operation.

The limits of such a proof:

- It is about runs that leave the code. An operation without any run would meet the goal. The honest runs and
  the inputs that the tool aims at each path test this. Nothing proves it.
- The arguments are in the parameter cells of a function. References to other cells or to
  immediates give other instructions, which the goal does not cover.
- It covers the range-check builtin only.
- It says nothing about the value of an output that `meaning` leaves open with `_` or `owed`.
- It assumes that range-checked cells are below `2^128`, as everywhere in this project.
- No certificate uses it.
- **It counts only if you wrote the file or have read it.** A Lean file is also a program, and it runs with your rights while Lean
  reads it. `hc` gives each operation a new directory and lets another process judge the compiled file. This cannot prevent
  everything: code in the file could change the built `HairyCairoSpec`, Lean or `hc` itself, or go on in the background and change
  files later. Then a wrong proof can be called `proved`.

## Is it worth it

Say which operations of today the new one could stand for:

```text
replaces u256_less
  u128_overflowing_sub(ah, bh)
  u128_eq(ah, bh)
  u128_overflowing_sub(al, bl)
```

`hc op FILE --on DIR` looks for places in contracts where all of these lines run on the same values. The
first line has to run before the others. A place does not count if other code needs a result that the
new operation does not give, or if an operand there may have values that do not fit its type in the new
operation. The report counts these places. Every operand of the new operation needs its name in one of the lines.
`0(q, r) = u128_safe_divmod(a, b)` gives names to the results of branch 0, for later lines
or because the operation gives them too. If both branches go on with a result, no branch is known, and
`either(low) = u128_overflowing_add(al, bl)` names the result of whichever ran. Lines have the form of [a rewrite rule](optimization-lab.md), so
`downcast<A, B>(x)` fits all types. `DIR` has the same files as for `hc rule --on`:
`input.sierra.json`, and `visits.json` with the runs of each statement in recorded calls.

For an operation that compares two `u256` values with one range check, for 670 or 870 gas, on the
[377 recorded calls](../bench/contracts/REPRICE.md):

```text
  compared  places     84 uses of the code in `replaces`, in 54 functions, in 10 of 12 programs
  measured  recorded   the first of these lines runs 371 times in 377 recorded calls
  estimated worth      345350 -> 248570 to 322770 gas, 3023 -> 2226 to 2968 steps, 615 -> 371 range checks for
            these lines. That would save 22580 to 96780 gas, 0.02% to 0.08% of the gas of all recorded lines. ...
```

On these calls the operation is hardly worth a proof. This is an estimate, and it needs seconds. The gas
of today is the declared price of each branch times its recorded runs. The operation counts with its
cheapest and its dearest branch, so the saving is a range. Stores and jumps around the code are left out,
and no program is changed or run. Nothing checks that the lines compute what `meaning` says. A measurement
needs changed programs, as [for u256_checked_mul](../bench/operations/README.md). `report.json` has the numbers for each program.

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

`make check-operations` runs the samples, forged proofs and seeded mistakes, such as a dead end, a missing range check, a wrong
`ap` change, a value outside its type, a wrong price and swapped branches. Each must fail at the right line.
