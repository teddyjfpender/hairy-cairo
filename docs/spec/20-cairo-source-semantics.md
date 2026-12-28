# 20 Cairo source semantics

**Status on 22 December 2026.** Stage 3 of 3, for Cairo 2.22.0. Lean has a typed core
language, one evaluator, the relation that says what a program may show, and a reader from
the bytes of a file to the core. `meaning` is the source semantics of those bytes. Every accepted
file with an admitted input satisfies `Source.Defined`, by one theorem for all files (20.5). The
reader is **specification**: that it agrees with the upstream compiler is tested, not proved (20.7).
Since 26 December 2026 it also reads entry points of Starknet contracts (20.10). No release count changes. [Chapter 17](17-source-assurance.md) defines the contract,
and issue 46 tracks the end-to-end theorem.

## 20.1 What is defined

| Module | Contents | Role |
| --- | --- | --- |
| [Value](../../spec/HairyCairoSpec/Cairo/Value.lean) | Types, values, `Ty.has` | Trusted specification |
| [Wide](../../spec/HairyCairoSpec/Cairo/Wide.lean) | Limbs of a number, and the integer square root | Trusted specification, with theorems |
| [Primitive](../../spec/HairyCairoSpec/Cairo/Primitive.lean) | The table of corelib operations | Trusted specification, with a proof that the table is total |
| [Core](../../spec/HairyCairoSpec/Cairo/Core.lean) | Expressions, functions, programs, `Program.admits` | Trusted specification |
| [Eval](../../spec/HairyCairoSpec/Cairo/Eval.lean) | `step`, `eval` | Trusted specification |
| [Laws](../../spec/HairyCairoSpec/Cairo/Laws.lean) | Fuel, the equation without fuel, gas | Theorems |
| [Meaning](../../spec/HairyCairoSpec/Cairo/Meaning.lean) | `Behaves`, `Tariff`, `Program.meaning` | Trusted specification, with theorems |
| [Surface](../../spec/HairyCairoSpec/Cairo/Surface.lean) | Tokens, trees, precedence, `toks` | Trusted specification |
| [Lexer](../../spec/HairyCairoSpec/Cairo/Lexer.lean) | Bytes to tokens | Trusted specification, with a proof that no character is lost |
| [Parser](../../spec/HairyCairoSpec/Cairo/Parser.lean) | Tokens to a tree | Not trusted, if no two trees share a text. That is tested, not proved (20.6) |
| [Elaborate](../../spec/HairyCairoSpec/Cairo/Elaborate.lean) | Names, types and the core program | Trusted specification |
| [Check](../../spec/HairyCairoSpec/Cairo/Check.lean) | Types a core program again | Cross-check. `Sound` and `Halts` prove what it gives |
| [Sound](../../spec/HairyCairoSpec/Cairo/Sound.lean) | A checked program is never stuck | Theorems |
| [Halts](../../spec/HairyCairoSpec/Cairo/Halts.lean) | When a run ends | Theorems |
| [Gas](../../spec/HairyCairoSpec/Cairo/Gas.lean) | `Enough`, a linear tariff | Definitions of claims, theorems |
| [Cells](../../spec/HairyCairoSpec/Cairo/Cells.lean) | Values and endings as lists of felts | Trusted specification, with theorems |
| [Reader](../../spec/HairyCairoSpec/Cairo/Reader.lean) | `read`, `meaning` | Trusted specification, with theorems |
| [Equal](../../spec/HairyCairoSpec/Cairo/Equal.lean) | Decides equality of programs | Theorems |
| [Examples](../../spec/HairyCairoSpec/Cairo/Examples.lean) | Six corpus programs written by hand, order probes, controls | Tests |
| [SourceExamples](../../spec/HairyCairoSpec/Cairo/SourceExamples.lean) | The same six programs from their text, refusals | Tests |
| [LoopExamples](../../spec/HairyCairoSpec/Cairo/LoopExamples.lean) | Two corpus files with a loop or recursion, a countdown over `u8`, gas | Tests |

- The integers are `u8` to `u128` and `i8` to `i128`. `usize` is `u32`.
- A struct is a tuple. An enum value is an index and a payload. `bool`, `Option`, `Result`
  and `never` are enums. `Option::Some`, `Result::Ok` and `false` have index 0.
- A snapshot `@T` has the values of `T`. `NonZero<T>` has the values of `T` except 0.
- Two structs with the same field types share one core type. The elaborator checks their names.
- The core has literals, places, tuples, structs, operations, calls with `ref` arguments,
  `match`, `let`, sequences, assignment, `loop`, `break`, `continue` and `return`.
- `if`, `while`, `&&`, `||` and `?` are `match` and jumps in the core.

No named assumption is added.

## 20.2 Outcomes

`Behaves P τ i r` relates an invocation to its ending. The five endings are different values.

| Ending | Meaning |
| --- | --- |
| `returned v refs` | A normal return, with the final values of the `ref` arguments |
| `panicked data` | A panic with exactly this data, which may be empty |
| `outOfGas` | An automatic gas withdrawal failed |
| `refused` | The budget did not cover the entry |
| `diverged` | No amount of fuel is enough |

- **Stuck** is `r = none`. It means that the program or input is ill-typed, and
  `Source.Defined` forbids it. It is never turned into an ending.
- **Low fuel** gives `Res.timeout`. No constructor of `Behaves` accepts it as an answer.
- A program can panic with the data `'Out of gas'` itself. That is `panicked`.
- `Source.Defined` allows `diverged`. A claim that a program ends must exclude it separately,
  with `source_ends` (20.5).

`Program.admits` is the input domain: every function that the unit declares and that is not
generic, all arguments of the declared types, and all budgets below `2^64` (0 in unmetered
mode). It has no condition on how a run ends.

## 20.3 Evaluation order

Upstream does not read a tuple from left to right. With `x = 1`, `(x, { x = 7; x })` is
`(7, 7)`, and `(x + 0, { x = 7; x })` is `(1, 7)`. The reason is that lowering keeps a variable
or field as a place (`LoweredExpr::MemberPath`) and reads it only when the value is needed.
The evaluator has the same rule, as `Opd`:

| Expression | When its places are read | Upstream 2.22.0, `cairo-lang-lowering/src/lower/` |
| --- | --- | --- |
| Variable, field of a variable, `@` of either | When the value is needed | `mod.rs:921`, `mod.rs:1182`, `context.rs:254` |
| Tuple | Each member when the tuple is needed | `mod.rs:1128` |
| Block | Like its last expression. Variables of the block are read at its end. | `mod.rs:536` |
| By-value argument, operand, enum payload | At once, in order | `mod.rs:1740`, `mod.rs:1772` |
| `ref` argument | After all by-value arguments | `mod.rs:1745` |
| Struct field | At once, in written order. Fields from `..base` come last. | `mod.rs:1822` |
| `*` on a snapshot | At once | `mod.rs:1221` |
| `match` and `if` | The scrutinee before the arms, and the result at the end of the arm | `mod.rs:574` |
| `let`, assignment, `break`, `return` | At once, after the right side has run | observed, 20.7 |

`x += e` runs `e` first and then reads `x`. The elaborator writes it that way in the core.

**Known difference.** Extern functions that return an enum are deferred further by upstream
(`LoweredExpr::ExternEnum`). The core has no such calls, and the reader refuses them.

## 20.4 Corelib operations

All rows are in `Prim`. `Prim.sig` gives the types, `Prim.row` the meaning, and
`Prim.upstream` the corelib items. The line numbers are for `corelib/src` of 2.22.0. For
integers they show the `u8` or `i8` item; the tool finds the item of each width.

| Operation | Types | Result | Panic data | Upstream |
| --- | --- | --- | --- | --- |
| `ar` | integers | exact sum, difference or product | `'u8_add Overflow'`. Signed `+` and `-` below the range: `'i8_add Underflow'` | `integer.cairo:375`, `388`, `400` |
| `div`, `rem` | integers | truncated quotient, remainder with the sign of the dividend | `'Division by 0'`, `'attempt to divide with overflow'` | `integer.cairo:2557`, `2564` |
| `divRem` | integer and `NonZero` | both | `'attempt to divide with overflow'` | `integer.cairo:423`, `2394` |
| `neg` | signed | negative | `'i8_neg Underflow'` | `integer.cairo:1969` |
| `overflowing` | integers, signed ones only `+` and `-` | wrapped result and a flag | none | `integer.cairo:3073` |
| `wrapping` | like `overflowing` | wrapped result | none | `num/traits/ops/wrapping.cairo` |
| `wideMul` | 8 to 64 bits | product in twice the width | none | `num/traits/ops/widemul.cairo:63`, `91` |
| `bit` | unsigned | `&`, `\|`, `^` | none | `integer.cairo:273`, `910` |
| `cmp` | integers | `bool` | none | `integer.cairo:330`, `traits.cairo:640` |
| `feltAr`, `feltNeg` | `felt252` | in the field | none | `lib.cairo:156`, `172`, `188`, `202` |
| `feltDiv` | `felt252` and `NonZero` | the felt whose product with the divisor is the dividend | none | `lib.cairo:226` |
| `eq` | types without arrays | `bool` | none | `integer.cairo:323`, `lib.cairo:76`, `228`, `tuple.cairo:684`, `zeroable.cairo:129` |
| `not`, `boolOp` | `bool` | eager | none | `lib.cairo:40`, `49`, `59`, `68` |
| `into` | the 30 widening pairs | same number | none | `integer.cairo:1429`, `1589` |
| `tryInto` | all other pairs | `Option` | none | `integer.cairo:1464`, `1595` |
| `toFelt`, `ofFelt` | integers | residue; `Option` of the integer | none | `integer.cairo:1292`, `1286` |
| `boolToFelt` | `bool` | 0 or 1 | none | `lib.cairo:102` |
| `toNonZero`, `ofNonZero` | integers, `felt252` | `Option`; same number | none | `integer.cairo:417`, `lib.cairo:240`, `zeroable.cairo:114` |
| `expect` | `Option<T>`, message | payload | the message. `unwrap` passes `'Option::unwrap failed.'` | `option.cairo:650` |
| `unwrapOr` | `Option<T>`, `T` | payload or default | none | `option.cairo:762` |
| `assert` | `bool`, message | `()` | the message | `lib.cairo:371` |
| `array`, `append` | any | array | none | `array.cairo:81`, `82` |
| `panic` | array of `felt252` | `never` | the array | `panics.cairo:48` |
| `variant`, `proj`, `desnap` | any | constructor, field, `*` | none | part of the language |

**Numbers with several limbs.** `u256` and `u512` are structs of `u128` limbs with the lowest one first. In
[Wide.lean](../../spec/HairyCairoSpec/Cairo/Wide.lean) `whole` is the number that limbs stand for, and `limbs` gives the
limbs of a number. The limbs of a number are unique (`limbs_unique`), so a row can speak about numbers alone. The rows are in
`WideOp`.

| Operation | Types | Result | Panic data | Upstream |
| --- | --- | --- | --- | --- |
| `ar` | `u256` | exact sum, difference or product | `'u256_add Overflow'`, also for `sub` and `mul` | `integer.cairo:1036`, `1051`, `1066` |
| `div`, `rem` | `u256` | quotient, remainder | `'Division by 0'` | `integer.cairo:2582`, `2583` |
| `divRem` | `u256` and `NonZero` | both | none | `integer.cairo:1143` |
| `divRemLong` | `u512` and `NonZero<u256>` | quotient in `u512`, remainder in `u256` | none | `integer.cairo:1212` |
| `cmp` | `u256` | `bool`. `==` is the row `eq` above, on both limbs | none | `integer.cairo:1072` |
| `overflowing`, `wrapping` | `u256` | wrapped result, the first with a flag | none | `integer.cairo:3118`, `3223` |
| `bit` | `u256` | `&`, `\|`, `^` | none | `integer.cairo:1084`, `1091`, `1098` |
| `into`, `tryInto` | an unsigned integer and `u256` | same number; `Option` | none | `integer.cairo:1603`, `1609` |
| `ofFelt`, `toFelt` | `felt252` and `u256` | same number; `Option`, `None` from the prime on | none | `integer.cairo:1346`, `1352` |
| `mul`, `mulLong` | `wide_mul` on `u128` and on `u256` | product in `u256` and in `u512` | none | `num/traits/ops/widemul.cairo:119`, `127` |
| `narrow` | `u512` to `u256` | `Option` | none | `integer.cairo:1234` |
| `sqrt`, `sqrtWide` | unsigned integers, `u256` | the greatest number whose square is at most the operand (`root_spec`) | none | `num/traits/ops/sqrt.cairo:19`, `54` |
| `mulMod` | `u256`, `u256` and `NonZero<u256>` | the product modulo the last operand | none | `math.cairo:234` |
| `inverse`, `divMod` | `u256` and `NonZero<u256>`, `divMod` with a dividend first | `Option` of the inverse, or of the dividend times the inverse | none | `math.cairo:203`, `220` |

- `Prim.sound` proves that an operation on operands of its signature is never stuck and has a
  value of its result type. `Prim.eval_stuck_iff` proves that all other operands are stuck.
- The least signed value divided by -1 panics also in `%` and `div_rem`.
- `div_rem` has no zero case, because its divisor is a `NonZero`. A zero there is stuck.
- **Array equality is not an operation.** Upstream compares arrays in a loop that can withdraw
  gas. The same holds for any corelib function with a loop: it needs a body in the core.

## 20.5 Theorems

| Theorem | Statement |
| --- | --- |
| `Closed.step` | One case analysis over the language, used by the next four |
| `eval_mono`, `eval_agree` | More fuel never changes an answer |
| `Behaves.unique`, `Behaves.exists` | Each invocation has exactly one ending, or is stuck |
| `den_unfold` | The language satisfies its own equation without fuel |
| `gas_only_stops`, `gas_boundary` | A failed withdrawal can stop a run but never change its result, and the exact boundary |
| `Behaves.free` | Unmetered runs are never refused and never out of gas |
| `Behaves.typed` | A returned value and the final `ref` values have their declared types, for every program |
| `Program.defined_iff` | `Source.Defined` holds exactly when the domain is not empty and no run is stuck |
| `Program.possible_unique` | One observation for each input |
| `panic_path_ends`, `panic_path_defined` | Every admitted run of the transcribed `panic_path` returns or panics |
| `countdown_den`, `spin_diverges` | A loop that ends for every field element, and one that does not end |

`Behaves.typed` holds because a call checks its arguments and results against the declaration.
A program that breaks its declaration is stuck, and the next theorems exclude that.

### Every accepted file

| Theorem | Statement |
| --- | --- |
| `Program.sound` | No admitted run of a program that passes `Program.check` is stuck, in both gas modes and under every tariff |
| `source_defined_iff` | `Source.Defined` of a file holds **exactly** when the file is accepted and has an admitted input |
| `Behaves.ends` | A program without loops and call cycles never diverges, under any tariff |
| `Behaves.ends_metered` | A checked program never diverges in a run whose tariff stops it after some number of gas sites |
| `source_ends` | Under one of these two conditions each input of an accepted file shows exactly one ending, and it is not `diverged` |
| `panic_path_source`, `div_rem_source` and four more | `Source.Defined` for the bytes of the six corpus files, in both modes and under every tariff |
| `panic_path_source_ends`, `div_rem_source_ends`, `six_end` | Each input of these files has exactly one ending, not divergence |
| `loop_sum_source`, `recursion_fib_source`, `recursion_fib_ends` | The same for a loop and for recursion. They end under a finite tariff. No theorem says that their unmetered runs end |

The proofs about single files contain only the text, the core program that the reader gives and
one admitted input. The soundness proof has one case analysis over the language (`step_sound`),
and so has termination (`den_ends`).

- `Program.check` now also refuses a call cycle without a gas site, because `Program.halts` fails.
- `Program.halts` can fail for a program that does end. A loop always needs a gas counter there,
  also `loop { break; }`.
- Unmetered runs of files with loops or recursion are defined, and they may diverge. A
  claim that such a run ends needs its own proof, like `countdown_loop`.

### Gas

The source text does not determine gas. A `Tariff` is published with the artifact and says which
invocations are refused, which gas site fails first and what is left. Unmetered mode ignores it
(`Program.meaning_unmetered`). A finite tariff names a site for every invocation. A budget is
finite and each withdrawal costs gas, so an artifact should have one. That a given tariff is the
one of a given artifact is a claim about the target and is not proved here.

A tariff that refuses everything satisfies `Source.Defined` (`refusing_defined`). So a useful
metered claim has a second part:

| Theorem | Statement |
| --- | --- |
| `Enough P τ e need` | Definition: some admitted budget of entry `e` is at least `need`, and all such budgets give the behaviour without a gas counter |
| `Enough.linear` | If no run of an entry passes more than `v` gas sites, `entry + v * site` is enough under a tariff with these two prices |
| `loop_sum_enough` | 201 gas sites are enough for the bytes of `loop_sum`. With prices 100 and 10, one unit of gas less is out of gas |
| `countdown_enough` | 256 gas sites are enough for a countdown at every `u8` |
| `not_enough_of_refuses`, `not_enough_of_starves` | Controls: for a tariff that refuses or starves every run no amount is enough |

The linear tariff is a model with invented prices. It is not the price list of upstream.

### Cells

`Ty.cells` writes a value as a runner shows it, and `Ending.fold` maps an ending into any type with
lists of felts. Final `ref` values come first and the result last. `Ty.cells_inj` proves that two
values of one type with the same cells are equal, for types without arrays.
The order is that of the results in the Sierra signature. The tool compares it for functions that
can panic (20.7). `Ending.fold_injective` proves that the cells of an ending determine it, with one exception:
`outOfGas` becomes a panic with `'Out of gas'`, as the machine shows it.

## 20.6 The reader

`read` takes the bytes of one file. It gives a core program, or one of three refusals:

| Refusal | Meaning |
| --- | --- |
| `unsupported` | The text uses something outside the fragment, which the refusal names. Cairo may accept it |
| `invalid` | The text breaks a rule of Cairo |
| `mismatch` | A cross-check inside the reader failed |

1. **Lexer.** Only ASCII. `lex_text` proves that the pieces put together are the file.
2. **Parser.** It is not trusted. `Reader.lean` writes its tree back with `toks` and compares
   the tokens with those of the file. A tree that groups operators against the precedence table
   has no text, so such a parser mistake cannot pass.
3. **Elaborator.** Every function is elaborated twice. The first run only solves type
   equations. The second run decides every rule again under that solution, so type
   inference is not trusted.
4. **Core check.** `Program.check` types the result independently and recomputes which
   functions are on a call cycle, because those have a gas site.

| Theorem | Statement |
| --- | --- |
| `read_sound` | An accepted file has a tree whose text is the tokens of the file, and the program is its elaboration and passes the core check |
| `meaning_defined_iff` | `Source.Defined` of the bytes is `Source.Defined` of the program that was read |
| `refused_undefined` | A refused file satisfies no `Source.Defined` claim |
| `meaning_unique` | One observation for each input of a file |
| `read_panic_path` and five more | The reader gives exactly the hand-written program for six corpus texts |
| `panic_path_source`, `panic_path_source_ends` | `Source.Defined` for the bytes of `panic_path`, and every admitted run returns or panics |

**Names and attributes.** These rules hold for whole files:

- A struct or enum `A` with `derive(Copy)` also declares `ACopy`, and so for `Drop` and
  `PartialEq`. A second declaration of such a name is `invalid`.
- The names that the elaborator resolves itself cannot be declared: `core`, `assert`, `panic`, the
  built-in types and the imported traits. Cairo allows some of these declarations, and then the
  name has another meaning. The reader calls them `unsupported`.
- `inline(always)` on a function that lies on a call cycle is `unsupported`. Upstream reports `E3005`,
  unless it never reaches the call that closes the cycle.
- A declared name that starts with `__` is `unsupported`. `array!` declares
  `__array_builder_macro_result__` around its elements, and that name would hide the one of the file.
- `u512` needs a `use`, and the functions on wide numbers need a `use` or their full path. Otherwise they are
  `unsupported`, not `invalid`.
- A tuple has at most 16 members, because the corelib has no `Copy`, `Drop` or `PartialEq` for
  longer ones.
- A variant inside another pattern is `unsupported` in `match`, `if let` and `while let`. In `let`
  it is `invalid`.

**Jumps and loops.** Upstream types a jump and compiles it by two different rules, so the reader
is strict here (line numbers are of `cairo-lang-semantic` 2.22.0, `expr/compute.rs`):

- The head of a `while` or `while let` is outside its loop (2217, 2234). `break` and `continue`
  there are `invalid` without a loop around the `while`, and otherwise `unsupported`. In that case
  upstream types the jump with the outer loop, but the compiled jump leaves the inner one. A loop
  inside the head has its own jumps, and `return` is read.
- A loop body gives no value. Upstream compares the type of its last expression as written (2392).
  If that type is only inferred to be `()`, as in `while c { None.unwrap() }`, the reader calls the
  file `unsupported`. Cairo accepts some of these files.
- `break` with a value that is a jump is `unsupported`, because upstream does not merge its type
  with those of other `break`s (1892).
- A block, `if`, `match` or `loop` without a semicolon whose value is dropped, as in `{ 5_u8 } x`,
  is legal and `unsupported`.
- A right side of `&&` or `||` that gives no value on any path, as in `c != 0 && g({ return false; })`,
  is `unsupported`. The type checker of 2.22.0 accepts it, and then the compiler stops with a Rust panic
  in its borrow check, so there is no reference. `Elaborate.ends` decides this from the text. The left
  side may leave the function.

**Open types.** Upstream infers types with a solver that looks for impls, and at some places it
looks at a type before the solver has found it. The reader does not copy the solver. It has rules
that make the order of inference irrelevant, and it calls everything else `unsupported`:

- **An unknown type ends with the expression that made it.** A variable never has an open type:
  `let y = None;` and `let y = x.into();` need an annotation, also where a later line would fix the
  type. So no other expression can see an unknown that is not solved.
- **Only a number without a suffix may wait longer.** Then the reader refuses every method and
  conversion of a value whose type was inferred for such a number, as `n.wrapping_add(x)` after
  `let mut n = 1; n += x;`. Upstream accepts many of these.
- **A compound assignment has a type for each side** (`AddAssign<Lhs, Rhs>`). By the first rule the
  left side is known or a number, and then only one impl fits.
- `!` needs an operand whose type is known.
- **A type compared as written.** At these places upstream does not ask the solver
  (`expr/compute.rs`), and each has a test:

| Line | What upstream compares | Rule of the reader |
| --- | --- | --- |
| 1853 | A block whose last statement never ends | `never` is never inferred: `unify` refuses it |
| 1893 | A `break` with a jump | `unsupported` |
| 2392 | The end of a loop body | Written `()` or a jump, else refused |
| 3462 | A variant without its payload in a pattern | Upstream only warns (`E2192`), so the reader accepts it |
| 4335 | A variant without its value | The declared payload is written `()`, else `invalid`. So `Some`, `Ok` and `Err` always need a value |
| 4684 | The block of `let .. else` | Outside the fragment |

A top-level free function may start with `fn` or `pub fn`. Its tree retains the
visibility token. All calls in this fragment resolve within one file, so exporting
an item leaves lookup, uniqueness and the core program unchanged. The reader
rejects scoped visibility and visibility on other declarations. The ordinary
attribute restrictions apply to both forms.

For a file named `main.cairo` containing only
`pub fn main(x: felt252) -> felt252 { x + x }`, run
`hc certify main.cairo --no-gas --require source-to-sierra,source-to-casm-honest --json`.
The source checks cover the functions in the unit, including private helpers.
Select the qualified name `main::main::main` in the relevant `proved[].functions`
and compare the receipt's `source_sha256` with the original bytes, including
`pub`. The second claim assumes honest placement of memory.

The fragment has functions, `struct` and `enum` with `Copy` and `Drop`, `ref` and `mut`,
`let` with patterns, `if`, `if let`, `match`, `while`, `loop`, `?`, all operators of
20.4, conversions, `assert` and `panic(array![..])`. A type without both `Copy` and `Drop` is
refused, so the reader needs no rule for moves. Names that start with `exter` are refused too,
because the source lint of this repository reserves the Cairo keyword that starts like that.

**What is not proved about the reader.**

- That no two trees have the same tokens. If two had and the elaborator read them differently, the
  untrusted parser could choose. The tool checks this on small trees only (20.7). A keyword is no
  name in `toks`, so `return (x);` is not also the text of a call of `return`.
- That a call cycle has gas sites exactly where upstream puts them. The reader marks every
  function on a cycle, which can be more than upstream. More sites do no harm: an ending `outOfGas`
  does not say at which site it happened, so a tariff can name the site where upstream stops.
- That upstream accepts what `read` accepts, and gives it the same meaning. This is tested. An
  accepted file that upstream refuses would still satisfy `Source.Defined`. A review of
  22 December 2026 found such files, and each kind is now refused and in the tests: `inline(always)`
  on a call cycle, names of derived `impl`s, and types named `assert`, `panic` or `core`. A search
  after it also found `#[derive]` without a trait and tuples with 17 members. A second review found
  jumps in the head of a `while`. The search after that found loop bodies that end with an inferred
  `()`, a block with an unknown type as a statement, and a `break` with a jump next to other
  `break`s. A third review found open types on the left of a compound assignment, `Some`, `Ok` and
  `Err` without a value, and the variable that `array!` declares. All of these are now refused and
  in the tests. More may exist.

**What a claim about a file needs.** `read` alone does not show that a file is legal Cairo. A claim
about a program of a user must also name an artifact that the pinned compiler made from exactly
these bytes. Then a file that upstream refuses cannot reach the claim. That run of the compiler is
trust, which has to be declared. No theorem of this chapter has this condition yet, because none
speaks about an artifact.

## 20.7 Check against upstream

```sh
make lean rs corpus
python3 -I tools/check_cairo_semantics.py --oracle rs/target/release/hc-oracle
```

The [driver](../../tools/check_cairo_semantics.py) runs the same calls with the
[Lean side](../../tools/check_cairo_semantics.lean) and with programs that the pinned oracle
compiled. Status and all values must agree. A compile error, a stuck run or a missing file is a
failure. The larger recorded runs gave:

| Part | Texts | Calls compared | Panics | Mismatches |
| --- | --- | --- | --- | --- |
| Tables | 386 functions, 382 of them also read from text, 260 corelib items | 13984 | 1134 | 0 |
| Corpus | 100 programs: 23 accepted, 77 `unsupported`, 0 `invalid` | 871, and 8 without a result in the fuel | 167 | 0 |
| Illegal programs | 75, all `invalid` and all refused upstream | | | 0 |
| Random declarations | 1000: 487 accepted, 151 `unsupported`, 362 `invalid` | 5838 | 378 | 0 |
| Random control flow | 1000: 615 accepted, 223 `unsupported`, 153 `invalid`, and 9 that are read but crash the compiler | 4423, and 1142 without a result in the fuel | 286 | 0 |
| Random open types | 1200: 361 accepted, 164 of them with warnings, 589 `unsupported`, 250 `invalid` | 2167 | 245 | 0 |
| Random programs | 400, all accepted | 14611 | 3607 | 0 |
| Mutants | 6000: 517 accepted, 4641 `unsupported`, 842 `invalid` | 9112, and 16 without a result in the fuel | 2180 | 0 |
| Trees | 401428 texts of 533178 trees | | | 0 |

The random programs and mutants are from 21 December 2026, with
`--programs 400 --mutants 6000 --seed 3`. The other rows are from 22 December 2026. In the first run one of 61 illegal
programs was only `unsupported`. It was dropped from the list. The final tool then passed as a whole with its default
settings, which use 60 random programs and 300 mutants.
Of the accepted mutants 8 compile only with warnings. The oracle gives no program for those, so
their calls are not compared. The tool as of 22 December 2026 passed as a whole with
`--programs 100 --mutants 1000 --seed 4`: the first three parts and the trees gave the same counts,
and 3681 calls of random programs and 1492 calls of mutants had no mismatch. After the reader changed on
22 December 2026, the whole tool passed again with `--programs 100 --units 1000 --mutants 1000
--seed 5`: 4342 calls of random programs and 1363 calls of mutants had no mismatch. After the
rules for jumps and loops of 20.6 it passed again with `--programs 100 --units 400 --flows 1000
--mutants 1000 --seed 6`. It took 32 minutes: 4427 calls of random programs and 1638 calls of
mutants had no mismatch. The random declarations of the table are from the run before it. After the
rules for open types it passed with `--programs 60 --units 200 --flows 200 --opened 400 --mutants
300 --seed 7`: 836 calls of random open types, 2635 of random programs and 477 of mutants had no
mismatch. The 1200 open types of the table ran alone with the seed `b`, before a last change that
only refuses more texts. The rules refuse no corpus program that was accepted before. After the rule for
the right side of `&&` and `||` the tables passed again on 23 December 2026, and a run with `--quick --units 100 --flows
400 --opened 200 --mutants 200 --seed 9` had no mismatch: 1924 calls of random control flow, 297 of open
types, 242 of random programs and 191 of mutants. Earlier mutant runs found legal programs that the reader called
`invalid`, and those cases are now `unsupported`.

Square roots and numbers with several limbs came later, on 24 December 2026. The tables of these operations, with the parts that
are not about one operation, had no mismatch in 3943 calls of 93 functions with 458 panics. In that run the
reader called four illegal texts `unsupported` that were listed as `invalid`. They are now among the other refusals. After that a run
with `--quick --seed 24`, which leaves out the tables, passed. It accepted 35 corpus programs and refused 65 as `unsupported`. 1601 calls of these programs agreed, and 32
had no result in the fuel. All 92 illegal texts were `invalid`, and both sides refused the 40 texts of the other refusals. The
random parts were small, with 1114 calls. The larger random runs were not repeated.

The accepted corpus programs are `amm_swap`, `bitwise_ops`, `bitwise_u256`, `boolean_ops`, `conversions`, `div_rem`,
`felt_arith`, `felt_div`, `i128_math`, `i128_ops`, `i8_math`, `integer_sqrt`, `loop_break`, `loop_sum`, `match_enum`,
`mutual_recursion`, `panic_path`, `recursion_fib`, `shifts_pow2`, `sint_ops`, `small_checks`, `struct_option`,
`tuple_struct`, `u128_math`, `u16_math`, `u256_divmod`, `u256_inv_mod`, `u256_math`, `u256_muldiv`, `u32_math`,
`u512_divmod`, `u64_math`, `u8_math`, `uint_narrow` and `wide_mul`. The most common first
reasons for a refusal are `for` (15), `extern` (9), explicit type arguments (8), strings in
double quotes (7) and types with a snapshot (4). `--verdicts` prints the reason for each file.

- **Tables.** Each operation runs at every width it has, at the edges of the type and near
  zero, as a function with run-time arguments. The reader gets the same texts and must give
  the same results as the program written by hand. Four texts use snapshots or
  `Array::append`, which the reader refuses. Each named corelib item must exist exactly once.
- **Corpus.** The files are those of the 2.22.0 profile, checked against its manifest. `main`
  must give the pinned result in `run.json`, and each function runs on up to 60 inputs. A call without a result in the fuel is counted and not compared.
- **Illegal programs.** Each breaks one rule. The reader must say `invalid`, and upstream must
  refuse it.
- **Other refusals and legal texts.** 40 texts that both sides must refuse, for example with a
  type named `core`, and 40 legal texts next to these rules, which must not be called `invalid`.
- **Panics of the compiler.** 9 texts on which the compiler of 2.22.0 stops with a Rust panic. The reader must
  call them `unsupported`. Everywhere, a text that is read and makes the compiler panic is a mismatch,
  because nothing is left to compare with.
- **Random declarations.** Structs, enums and functions with names that may collide with each
  other, with a derived `impl` or with the prelude, any split of `derive`, any `inline`, and random
  calls. The verdicts are compared like those of mutants, and the accepted files also run.
- **Random control flow.** Small functions with nested blocks, `if`, `match`, `while`, `while let` and
  `loop`, where a loop head, a loop body or a value can hold any statement. A few jumps stand where
  Cairo refuses them. The verdicts are compared like those of mutants, and the accepted files run.
  No other part writes a jump in the head of a loop. A legal text can make upstream fail with an
  internal error while it writes Sierra, for example
  `fn f(x: u8) -> u8 { while x > 5 { loop { if x > 9 { continue; } return x; } } x }`. There is
  no program to compare with then. The tool counts these texts, and only in this part. In every
  other part an accepted text that crashes the compiler is a mismatch.
- **Functions with `ref` parameters.** They run directly, with the parameters in their written
  order. The final values must come first and the result last. The runner fails if a function has
  more than one result in Sierra. That happens for a `ref` parameter in a function that cannot
  panic, so the tool counts those calls and leaves them out. In the run with 100 random programs it
  compared 637 calls and left out 140. For functions that cannot panic the layout is thus known
  only from the signature. The runs with a gas counter leave out all functions with `ref`.
- **Random open types.** `None`, `.into()`, `.try_into()`, variants without a value and numbers,
  with every operator and method. What fixes a type stands before the use, after it or nowhere. The
  verdicts are compared like those of mutants, and the accepted files run. The part fails if the
  reader accepts no text, or refuses none for an open type.
- **Random programs.** The [generator](../../tools/check_cairo_semantics_programs.py) mixes
  operators without parentheses, siblings that change a variable, patterns, loops, `ref` and
  conversions. The reader must accept all of them.
- **Mutants.** One token of an accepted text is removed, doubled, swapped or replaced. What the
  reader accepts must compile and agree, and what it calls `invalid` must not compile.
- **Trees.** Every small tree that has a text must come back from the parser unchanged, so no
  two of them have the same text.

Thirteen deliberate faults in a scratch copy were all detected without the tables: strict
tuples, swapped overflow texts, floor division, swapped quotient and remainder, an ignored
`assert`, lost `ref` results, swapped `&&` and `||`, `x += e` that reads `x` first, wrong
precedence of `&` and `|` and of `+` and `*`, an ignored last semicolon, no check of `mut`, and
a `toks` that drops semicolons. This was a manual run and is not part of the tool. The first
generator missed strict tuples and the early read in `x += e`. Every random program now has
functions that show these orders and the final `ref` values.

### Runs with a gas counter

Accepted corpus programs and random programs are compiled again with automatic gas withdrawal. For
each call the tool finds two budgets by bisection: the least one with which the runner starts the
function, and the least one with which the result is the unmetered result. Then it tests both
boundaries, the budget below each, and random budgets in the three ranges. They must give a
refusal, `'Out of gas'` and the unmetered result. The run of 22 December 2026 with
`--programs 100 --seed 4` gave:

| Part | Programs | Calls with both budgets | No result in the fuel | No gas counter | Only Lean has a site | Mismatches |
| --- | --- | --- | --- | --- | --- | --- |
| Corpus | 23 | 33, and 32 of them can run out of gas | 8 | 138 | 0 | 0 |
| Random programs | 100 | 148, and 143 of them can run out of gas | 0 | 771 | 22 | 0 |

- **No result in the fuel.** Lean has no result with the fuel of the tool. Upstream must run out
  of gas with a budget of `10^6`.
- **No gas counter.** Upstream gives a function a counter only if it can withdraw gas. Such a
  function must also have no loop and no call cycle in Lean, or upstream has removed one. The last
  case is counted as "only Lean has a site": upstream folds constants and drops code that is
  never reached. A counter that only upstream has would be a mismatch, and none was found.
- **Gas sites.** If a run passes no gas site in Lean, upstream must not run out of gas at any tested
  budget. For the countdown over `u8` the needed budget was 5110 for one round and exactly 1070
  more for each further round, at 13 starts up to 255. So upstream also has one site in each round.
- **Controls.** The tool must reject a wrong number of sites and a wrong result.

This tests the shape of metered endings. It does not check a `Tariff`, because the gas that is
left and the site that fails first are not compared.

**What the counts do not say.** Before the random declarations existed, no part tested names and
attributes, and a review found ten accepted files that upstream refuses. Before the random control
flow existed, no part tested jumps in the head of a loop, and a review found those. With its default
settings that part finds ten wrongly accepted texts in the reader from before that fix. Before the
random open types existed, no part left a type open, and a review found those. That part finds 15
wrongly accepted texts among its first 200 in the reader from before that fix (seed `a`). "0 mismatches" covers only
the kinds of text that a part writes. Most mutants are refused as `unsupported` and test little.

All these comparisons are evidence for the texts, inputs and budgets tested, and no proof about
upstream. The tool is not part of `make check` yet. `--quick` skips the tables and writes fewer texts. It
took 5.5 minutes on a loaded machine and is meant for such a gate.

## 20.8 Interfaces

- **Contract.** `Program.meaning` is a `Source.Semantics` for one fixed program. The source has
  no witness, so its possible and honest observations agree. The quantifier over adversarial
  witnesses is on the target side of `Source.Preserves`. `meaning` is the instance whose programs
  are source bytes. There `admissible` says that the reader accepts the file.
- **End-to-end statement.** Its endings carry lists of felts and split differently. The mapping is
  `Ending.fold` with its constructors `returned`, `panicked` and `diverged`, and `refused` with a
  reason that the platform fixes. The gas is copied. `outOfGas` becomes a panic, which is what
  the VM shows. It is not the host's `exhausted`. That statement excludes `diverged`, which
  `source_ends` provides. The branch of that track is not merged here, so no theorem connects both.
- **Simulation library.** It reports divergence of a machine as a stuck run. Here `diverged` is
  an ending. Only functions that are proved to end can be connected.

## 20.9 Not covered

- Any translation proof to Sierra or CASM, and any proof that a tariff is the one of an artifact.
- Termination of loops and recursion without a gas counter, except in the examples.
- `~`, `checked_*` and `saturating_*`, and `u512` except for wide products, long division and `try_into`.
- In the reader: snapshots, `extern`, `const`, traits, explicit type arguments, arrays except in
  `panic`, literal patterns, and code that is never reached.
- `Drop` and `Destruct` code, moves, generics, closures, dictionaries, `for`, fixed-size arrays,
  indexing, system calls, circuits, and the explicit `withdraw_gas`.
- `assert!` and `panic!` with formatted text.

## 20.10 Entry points of contracts

The evaluator above has no system calls, and this did not change. [`Contract/`](../../spec/HairyCairoSpec/Contract) puts a
second layer on it: an entry point is an `Act`, with pure expressions of this chapter and requests to a host between them.

| Definition or theorem | Statement |
| --- | --- |
| `Act.Shows` | The traces of requests and replies that an entry point can have for some calldata, and how each ends |
| `readContract` | From the bytes of a file, and of the files with its components, to the entry points of one contract. What the Starknet plugin generates is derived here: the wrapper, storage addresses and conversions, entries of maps, events and dispatcher calls. A function with `self` stands in the place of its call. An attribute outside the list of its place refuses the contract. **Trusted specification** |
| `readContract_sound` | An accepted contract comes from trees whose tokens are those of the files. The parser is not trusted |
| `readSource`, `readSource_sound` | The same for `hc-check`, after `Project.rewritten` has written some declarations in another way ([24.8.3](24-source-to-sierra.md#2483-how-it-works)). **Trusted specification** |
| `Act.Shows.twin` | The source fixes everything but the replies: two runs make the same requests until a reply differs |
| `Act.run_shows` | A run of the executable `Act.run` against any host is one that `Act.Shows` allows |

A system call that reports a failure gives a panic with its revert data. Gas is not modelled: a request and a reply can have any amount, and
the claim about compiled code treats the withdrawal of the wrapper separately. That the reader derives what the plugin
generates is tested, not proved: by the comparison with compiled classes, which would refuse another wrapper, and by runs of the official
runner. The fragment, the claim, the coverage of the example contracts and the runs are in
[section 24.8](24-source-to-sierra.md#248-entry-points-of-contracts).
