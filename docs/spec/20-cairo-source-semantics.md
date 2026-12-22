# 20 Cairo source semantics

**Status on 21 December 2026.** Stage 1 of 3, for Cairo 2.22.0. Lean has a typed core
language, one evaluator and the relation that says what a program may show. There is
no reader yet, so **no theorem here is about source bytes**. The programs in
[Examples](../../spec/HairyCairoSpec/Cairo/Examples.lean) are transcribed by hand.
No release count changes. [Chapter 17](17-source-assurance.md) defines the contract,
and issue 46 tracks the end-to-end theorem.

## 20.1 What is defined

| Module | Contents | Role |
| --- | --- | --- |
| [Value](../../spec/HairyCairoSpec/Cairo/Value.lean) | Types, values, `Ty.has` | Trusted specification |
| [Primitive](../../spec/HairyCairoSpec/Cairo/Primitive.lean) | The table of corelib operations | Trusted specification, with a proof that the table is total |
| [Core](../../spec/HairyCairoSpec/Cairo/Core.lean) | Expressions, functions, programs, `Program.admits` | Trusted specification |
| [Eval](../../spec/HairyCairoSpec/Cairo/Eval.lean) | `step`, `eval` | Trusted specification |
| [Laws](../../spec/HairyCairoSpec/Cairo/Laws.lean) | Fuel, the equation without fuel, gas | Theorems |
| [Meaning](../../spec/HairyCairoSpec/Cairo/Meaning.lean) | `Behaves`, `Tariff`, `Program.meaning` | Trusted specification, with theorems |
| [Examples](../../spec/HairyCairoSpec/Cairo/Examples.lean) | Six corpus programs, order probes, controls | Tests |

- The integers are `u8` to `u128` and `i8` to `i128`. `usize` is `u32`.
- A struct is a tuple. An enum value is an index and a payload. `bool`, `Option`, `Result`
  and `never` are enums. `Option::Some`, `Result::Ok` and `false` have index 0.
- A snapshot `@T` has the values of `T`. `NonZero<T>` has the values of `T` except 0.
- Two structs with the same field types share one core type. The front end must check their names.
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
  as `panic_path_ends` does.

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
| `let`, assignment, `break`, `return` | At once, after the right side has run | observed, 20.6 |

`x += e` runs `e` first and then reads `x`. The front end must write it that way in the core.

**Known difference.** Extern functions that return an enum are deferred further by upstream
(`LoweredExpr::ExternEnum`). The core has no such calls, and a reader has to refuse them.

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
| `overflowing` | unsigned | wrapped result and a flag | none | `integer.cairo:3073` |
| `cmp` | integers | `bool` | none | `integer.cairo:330`, `traits.cairo:640` |
| `feltAr`, `feltNeg` | `felt252` | in the field | none | `lib.cairo:156`, `172`, `188`, `202` |
| `eq` | types without arrays | `bool` | none | `integer.cairo:323`, `lib.cairo:76`, `228`, `tuple.cairo:684`, `zeroable.cairo:129` |
| `not`, `boolOp` | `bool` | eager | none | `lib.cairo:40`, `49`, `59`, `68` |
| `into` | the 30 widening pairs | same number | none | `integer.cairo:1429`, `1589` |
| `tryInto` | all other pairs | `Option` | none | `integer.cairo:1464`, `1595` |
| `toFelt`, `ofFelt` | integers | residue; `Option` of the integer | none | `integer.cairo:1292`, `1286` |
| `boolToFelt` | `bool` | 0 or 1 | none | `lib.cairo:102` |
| `toNonZero`, `ofNonZero` | integers | `Option`; same number | none | `integer.cairo:417`, `zeroable.cairo:114` |
| `expect` | `Option<T>`, message | payload | the message. `unwrap` passes `'Option::unwrap failed.'` | `option.cairo:650` |
| `unwrapOr` | `Option<T>`, `T` | payload or default | none | `option.cairo:762` |
| `assert` | `bool`, message | `()` | the message | `lib.cairo:371` |
| `array`, `append` | any | array | none | `array.cairo:81`, `82` |
| `panic` | array of `felt252` | `never` | the array | `panics.cairo:48` |
| `variant`, `proj`, `desnap` | any | constructor, field, `*` | none | part of the language |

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
A program that breaks its declaration is stuck. That no accepted program is stuck is the
type soundness theorem of stage 3. It is **not proved**.

**Gas.** The source text does not determine gas. A `Tariff` is published with the artifact and
says which invocations are refused, which gas site fails first and what is left. Unmetered
mode ignores it (`Program.meaning_unmetered`). A tariff that refuses everything satisfies
`Source.Defined` (`refusing_defined`), so useful metered claims also need a proof that a stated
budget is enough. That proof is open.

## 20.6 Check against upstream

```sh
make lean rs
python3 -I tools/check_cairo_semantics.py --oracle rs/target/release/hc-oracle
```

The [driver](../../tools/check_cairo_semantics.py) writes Cairo functions for the operations and
probes, compiles them with the pinned oracle, and runs each function directly with run-time
arguments. The [Lean side](../../tools/check_cairo_semantics.lean) evaluates the same calls.
Status and all values must agree. The recorded run on 21 December 2026 gave:

> 10443 calls of 328 functions, 1162 panics, 195 corelib items, 0 mismatches

- Each operation runs at every width it has, at the edges of the type and near zero.
- The corpus programs run through `main` and through their helper, with up to 200 inputs.
- A compile error, a stuck run or a missing result is a failure.
- The tool also checks that each named corelib item exists exactly once, and that `into` has
  exactly the pairs of upstream's `Upcastable` table.
- The tool must also reject one wrong answer, the strict reading of a tuple.

Eleven deliberate faults in a scratch copy were all detected by these calls: swapped overflow
texts, floor division, no check of the least value by -1, an ignored `assert`, `append` at
the front, no negative felts, strict tuples, late operands, early `ref` reads, no `ref`
write-back and strict block results. This was a manual run and is not part of the tool. The
first run missed late operands and strict block results, and new probes now cover them.

The comparison is unmetered. It is evidence for the inputs tested, and no proof about upstream.

## 20.7 Interfaces

- **Contract.** `Program.meaning` is a `Source.Semantics` for one fixed program. The source has
  no witness, so its possible and honest observations agree. The quantifier over adversarial
  witnesses is on the target side of `Source.Preserves`. Static legality is not part of it yet.
- **End-to-end statement.** Its endings carry lists of felts and split differently. The mapping
  must be written once, at that boundary. `outOfGas` becomes a panic with `'Out of gas'`, which
  is what the VM shows. It is not the host's `exhausted`. Values need an encoding that is
  proved injective for each type.
- **Simulation library.** It reports divergence of a machine as a stuck run. Here `diverged` is
  an ending. Only functions that are proved to end can be connected.

## 20.8 Not covered

- Reader, static checker and their proofs (stage 2), type soundness, termination and gas
  sufficiency (stage 3), and any translation proof to Sierra.
- `u256`, `NonZero<felt252>`, `felt252_div`, bitwise operations on integers, `wrapping_*`,
  `checked_*` and `saturating_*`.
- `Drop` and `Destruct` code, moves, generics, closures, dictionaries, `for`, fixed-size arrays,
  indexing, system calls, circuits, and the explicit `withdraw_gas`.
- `assert!` and `panic!` with formatted text.
