# Programs waiting only for a paired source proof

The release gate has no standalone evidence for `function_call`. It accepts
those sites only through the exact paired source proof of the whole program.
A program route is *call-ready* when `function_call` is its only uncovered
operation, so a paired source proof would leave that route with no uncovered
invocation. This page lists every such route for Cairo 2.22.0. It is a
planning aid. It certifies nothing and changes no gate.

[tools/call_ready.py](../../tools/call_ready.py) generates the list. It runs the
checks of [check_release_coverage.py](../../tools/check_release_coverage.py) on
the metered report first, reads every blocker from the lines that gate prints
and refuses a stale report. To regenerate it after
`make conform assurance-coverage`:

```sh
make call-ready CALL_READY_ARGS=--update-doc
```

Without `--update-doc` the command fails when the tables below are out of
date. It also writes `build/conform/call-ready-programs.json`, which is not
committed. That file has, for each route, the uncovered operations, each call
site with its caller, callee and callee entry, and the exact gate lines that
remain.

## List

<!-- call-ready:begin -->
15 programs have 27 call-ready routes with 217 `function_call` sites. The paired source proofs of 8 other programs already account for their calls: `ap_revocation`, `boolean_ops`, `bounded_guarantees`, `bounded_nonzero`, `conversions`, `felt_arith`, `int_consts`, `sn_addresses`.

| Priority | Program | Reference calls | Native calls | Recursive calls (reference, native) | Other blockers on call-ready routes | Differs between routes | Greedy step | Rows finished |
| ---: | --- | ---: | ---: | ---: | --- | --- | ---: | ---: |
| 1 | `sint_ops` | 14 | 14 | 0, 0 | range_check | direct_calls, obligations, statements | 4 | 2 |
| 2 | `i128_ops` | 7 | 7 | 0, 0 | range_check | direct_calls, obligations, statements | 5 | 2 |
| 3 | `mutual_recursion` | 16 | 16 | 3, 3 | allocation, array ownership, gas_metadata, range_check, semantic, typing | nothing | 96 | 0 |
| 4 | `i128_math` | 17 (not ready: bounded_int_constrain 2, downcast 2) | 14 | 0, 0 | allocation, array ownership, deferred, range_check, typing | direct_calls, obligations, functions, statements | 97 | 0 |
| 5 | `tuple_struct` | 15 | 9 | 0, 0 | allocation, array ownership, range_check, typing | direct_calls, obligations, statements | 105 | 0 |
| 6 | `recursion_fib` | 8 | 8 | 2, 2 | allocation, array ownership, gas_metadata, range_check, semantic, typing | nothing | 120 | 0 |
| 7 | `felt_compare` | 7 | 7 | 1, 1 | allocation, array ownership, gas_metadata, range_check, semantic, typing | direct_calls, obligations, statements | 124 | 0 |
| 8 | `felt_div` | 7 | 7 | 1, 1 | allocation, array ownership, gas_metadata, range_check, semantic, typing | nothing | 125 | 0 |
| 9 | `struct_option` | 7 (not ready: downcast 4) | 7 | 0, 0 | allocation, array ownership, range_check, typing | direct_calls, obligations, statements | 129 | 0 |
| 10 | `panic_path` | 5 | 8 | 0, 0 | allocation, array ownership, range_check, typing | direct_calls, obligations, functions, statements | 134 | 0 |
| 11 | `small_checks` | 6 | 6 | 0, 0 | allocation, array ownership, range_check, typing | nothing | 137 | 0 |
| 12 | `snapshots_bytes31` | 5 | 5 | 0, 0 | allocation, array ownership, semantic, typing | nothing | 146 | 0 |
| 13 | `u128_math` | 5 | 5 | 0, 0 | allocation, array ownership, deferred, range_check, typing | nothing | 147 | 0 |
| 14 | `div_rem` | 3 | 3 | 0, 0 | allocation, array ownership, range_check, typing | nothing | 164 | 0 |
| 15 | `wide_mul` | 3 (not ready: store_temp 1) | 3 | 0, 0 | allocation, array ownership, deferred, range_check, typing | direct_calls, obligations, statements | 176 | 0 |

Call sites on call-ready routes, as Sierra statement indices of that route. Names omit the `program::program::` prefix, and `panic 'text'` stands for `core::panic_with_const_felt252` of that short string.

| Program | Route | Calls |
| --- | --- | --- |
| `sint_ops` | reference | `main` to `i8_ops` at 519 524, `main` to `i16_ops` at 530 536, `main` to `i32_ops` at 542 548, `main` to `i64_ops` at 554 560, `main` to `conv` at 564 568 572 576 580 584 |
| `sint_ops` | native | `main` to `i8_ops` at 527 532, `main` to `i16_ops` at 538 544, `main` to `i32_ops` at 550 556, `main` to `i64_ops` at 562 568, `main` to `conv` at 572 576 580 584 588 592 |
| `i128_ops` | reference | `main` to `cmp` at 144 150 156, `main` to `conv` at 160 164 168 172 |
| `i128_ops` | native | `main` to `cmp` at 146 152 158, `main` to `conv` at 162 166 170 174 |
| `mutual_recursion` | reference | `is_even` to `panic 'u32_sub Overflow'` at 20, `is_even` to `is_odd` at 34, `is_even` to `panic 'Out of gas'` at 38, `is_odd` to `panic 'u32_sub Overflow'` at 62, `is_odd` to `is_even` at 76, `main` to `main::{loop#0}{0, 0, }` at 81, `panic 'u32_sub Overflow'` to `core::panic_with_felt252` at 102, `panic 'Out of gas'` to `core::panic_with_felt252` at 106, `main::{loop#0}{0, 0, }` to `is_even` at 116, `main::{loop#0}{0, 0, }` to `main::{loop#0}` at 137, `main::{loop#0}{0, 0, }` to `panic 'Out of gas'` at 147, `main::{loop#0}` to `is_even` at 170, `main::{loop#0}` to `main::{loop#0}` at 207, `main::{loop#0}` to `panic 'u32_add Overflow'` at 215, `main::{loop#0}` to `panic 'Out of gas'` at 241, `panic 'u32_add Overflow'` to `core::panic_with_felt252` at 249 |
| `mutual_recursion` | native | `is_even` to `panic 'u32_sub Overflow'` at 20, `is_even` to `is_odd` at 34, `is_even` to `panic 'Out of gas'` at 38, `is_odd` to `panic 'u32_sub Overflow'` at 62, `is_odd` to `is_even` at 76, `main` to `main::{loop#0}{0, 0, }` at 81, `panic 'u32_sub Overflow'` to `core::panic_with_felt252` at 102, `panic 'Out of gas'` to `core::panic_with_felt252` at 106, `main::{loop#0}{0, 0, }` to `is_even` at 116, `main::{loop#0}{0, 0, }` to `main::{loop#0}` at 137, `main::{loop#0}{0, 0, }` to `panic 'Out of gas'` at 147, `main::{loop#0}` to `is_even` at 170, `main::{loop#0}` to `main::{loop#0}` at 207, `main::{loop#0}` to `panic 'u32_add Overflow'` at 215, `main::{loop#0}` to `panic 'Out of gas'` at 241, `panic 'u32_add Overflow'` to `core::panic_with_felt252` at 249 |
| `i128_math` | native | `poly` to `panic 'i128_add Underflow'` at 372, `poly` to `panic 'i128_add Overflow'` at 379, `poly` to `panic 'i128_sub Underflow'` at 386, `poly` to `panic 'i128_sub Overflow'` at 393, `poly` to `panic 'i128_mul Overflow'` at 434, `main` to `poly` at 442 448, `main` to `panic 'i128_sub Underflow'` at 462, `main` to `panic 'i128_sub Overflow'` at 469, `panic 'i128_add Underflow'` to `core::panic_with_felt252` at 487, `panic 'i128_add Overflow'` to `core::panic_with_felt252` at 491, `panic 'i128_sub Underflow'` to `core::panic_with_felt252` at 495, `panic 'i128_sub Overflow'` to `core::panic_with_felt252` at 499, `panic 'i128_mul Overflow'` to `core::panic_with_felt252` at 503 |
| `tuple_struct` | reference | `manhattan` to `panic 'i64_sub Underflow'` at 20 57 138 159, `manhattan` to `panic 'i64_sub Overflow'` at 31 67 148 170, `manhattan` to `panic 'i64_add Underflow'` at 119, `manhattan` to `panic 'i64_add Overflow'` at 128, `main` to `manhattan` at 184, `panic 'i64_sub Underflow'` to `core::panic_with_felt252` at 213, `panic 'i64_sub Overflow'` to `core::panic_with_felt252` at 217, `panic 'i64_add Underflow'` to `core::panic_with_felt252` at 221, `panic 'i64_add Overflow'` to `core::panic_with_felt252` at 225 |
| `tuple_struct` | native | `manhattan` to `panic 'i64_add Underflow'` at 116, `manhattan` to `panic 'i64_add Overflow'` at 125, `manhattan` to `panic 'i64_sub Underflow'` at 151, `manhattan` to `panic 'i64_sub Overflow'` at 163, `main` to `manhattan` at 177, `panic 'i64_add Underflow'` to `core::panic_with_felt252` at 206, `panic 'i64_add Overflow'` to `core::panic_with_felt252` at 210, `panic 'i64_sub Underflow'` to `core::panic_with_felt252` at 214, `panic 'i64_sub Overflow'` to `core::panic_with_felt252` at 218 |
| `recursion_fib` | reference | `fib` to `fib` at 43 52, `fib` to `panic 'Out of gas'` at 83, `main` to `fib{15, }` at 92, `panic 'Out of gas'` to `core::panic_with_felt252` at 96, `fib{15, }` to `fib` at 107 115, `fib{15, }` to `panic 'Out of gas'` at 144 |
| `recursion_fib` | native | `fib` to `fib` at 43 52, `fib` to `panic 'Out of gas'` at 83, `main` to `fib{15, }` at 92, `panic 'Out of gas'` to `core::panic_with_felt252` at 96, `fib{15, }` to `fib` at 107 115, `fib{15, }` to `panic 'Out of gas'` at 144 |
| `felt_compare` | reference | `count_below` to `count_below::{loop#0}` at 24, `main` to `count_below` at 71, `count_below::{loop#0}` to `panic 'u32_add Overflow'` at 160, `count_below::{loop#0}` to `count_below::{loop#0}` at 180, `count_below::{loop#0}` to `panic 'Out of gas'` at 198, `panic 'u32_add Overflow'` to `core::panic_with_felt252` at 206, `panic 'Out of gas'` to `core::panic_with_felt252` at 210 |
| `felt_compare` | native | `count_below` to `count_below::{loop#0}` at 24, `main` to `count_below` at 71, `count_below::{loop#0}` to `panic 'u32_add Overflow'` at 161, `count_below::{loop#0}` to `count_below::{loop#0}` at 181, `count_below::{loop#0}` to `panic 'Out of gas'` at 199, `panic 'u32_add Overflow'` to `core::panic_with_felt252` at 207, `panic 'Out of gas'` to `core::panic_with_felt252` at 211 |
| `felt_div` | reference | `quotients` to `quotients::{loop#0}` at 10, `main` to `quotients` at 34, `quotients::{loop#0}` to `panic 'Option::unwrap failed.'` at 63, `quotients::{loop#0}` to `quotients::{loop#0}` at 84, `quotients::{loop#0}` to `panic 'Out of gas'` at 90, `panic 'Option::unwrap failed.'` to `core::panic_with_felt252` at 98, `panic 'Out of gas'` to `core::panic_with_felt252` at 102 |
| `felt_div` | native | `quotients` to `quotients::{loop#0}` at 10, `main` to `quotients` at 34, `quotients::{loop#0}` to `panic 'Option::unwrap failed.'` at 63, `quotients::{loop#0}` to `quotients::{loop#0}` at 84, `quotients::{loop#0}` to `panic 'Out of gas'` at 90, `panic 'Option::unwrap failed.'` to `core::panic_with_felt252` at 98, `panic 'Out of gas'` to `core::panic_with_felt252` at 102 |
| `struct_option` | native | `manhattan` to `panic 'u64_add Overflow'` at 67, `manhattan` to `panic 'i64_neg Underflow'` at 107, `main` to `manhattan` at 117 134, `main` to `panic 'u64_add Overflow'` at 155, `panic 'u64_add Overflow'` to `core::panic_with_felt252` at 173, `panic 'i64_neg Underflow'` to `core::panic_with_felt252` at 177 |
| `panic_path` | reference | `checked_div` to `panic 'division by zero'` at 5, `checked_div` to `panic 'Division by 0'` at 15, `main` to `panic 'division by zero'` at 28, `panic 'division by zero'` to `core::panic_with_felt252` at 34, `panic 'Division by 0'` to `core::panic_with_felt252` at 38 |
| `panic_path` | native | `checked_div` to `panic 'division by zero'` at 5, `checked_div` to `panic 'Division by 0'` at 15, `main` to `panic 'division by zero'` at 41, `main` to `panic 'Division by 0'` at 51, `main` to `panic 'u32_add Overflow'` at 72, `panic 'division by zero'` to `core::panic_with_felt252` at 79, `panic 'Division by 0'` to `core::panic_with_felt252` at 83, `panic 'u32_add Overflow'` to `core::panic_with_felt252` at 87 |
| `small_checks` | reference | `score` to `panic 'u16_sub Overflow'` at 27, `score` to `panic 'u16_add Overflow'` at 44, `main` to `score` at 58 70, `panic 'u16_sub Overflow'` to `core::panic_with_felt252` at 94, `panic 'u16_add Overflow'` to `core::panic_with_felt252` at 98 |
| `small_checks` | native | `score` to `panic 'u16_sub Overflow'` at 27, `score` to `panic 'u16_add Overflow'` at 44, `main` to `score` at 58 70, `panic 'u16_sub Overflow'` to `core::panic_with_felt252` at 94, `panic 'u16_add Overflow'` to `core::panic_with_felt252` at 98 |
| `snapshots_bytes31` | reference | `main` to `boxed` at 48, `main` to `snapmatch` at 56, `main` to `consume` at 62, `main` to `b31` at 63, `main` to `boxmatch` at 73 |
| `snapshots_bytes31` | native | `main` to `boxed` at 48, `main` to `snapmatch` at 56, `main` to `consume` at 62, `main` to `b31` at 63, `main` to `boxmatch` at 73 |
| `u128_math` | reference | `mix` to `panic 'u128_mul Overflow'` at 61, `mix` to `panic 'u128_add Overflow'` at 71, `main` to `mix` at 81, `panic 'u128_mul Overflow'` to `core::panic_with_felt252` at 85, `panic 'u128_add Overflow'` to `core::panic_with_felt252` at 89 |
| `u128_math` | native | `mix` to `panic 'u128_mul Overflow'` at 61, `mix` to `panic 'u128_add Overflow'` at 71, `main` to `mix` at 81, `panic 'u128_mul Overflow'` to `core::panic_with_felt252` at 85, `panic 'u128_add Overflow'` to `core::panic_with_felt252` at 89 |
| `div_rem` | reference | `mix` to `panic 'u128_add Overflow'` at 57, `main` to `mix` at 69, `panic 'u128_add Overflow'` to `core::panic_with_felt252` at 73 |
| `div_rem` | native | `mix` to `panic 'u128_add Overflow'` at 57, `main` to `mix` at 69, `panic 'u128_add Overflow'` to `core::panic_with_felt252` at 73 |
| `wide_mul` | native | `mix` to `panic 'u256_add Overflow'` at 54, `main` to `mix` at 68, `panic 'u256_add Overflow'` to `core::panic_with_felt252` at 72 |
<!-- call-ready:end -->

## Reading the priority

The order follows the greedy rule of `tools/obligation_frontier.py` on branch
`codex/obligation-frontier`, applied to all 2.22.0 rows. Each step takes the
blocker that finishes the most rows after the earlier steps. Ties go to the
blocker with more open rows, then more uncovered invocations, then the first
name. *Greedy step* is the step that takes the program's paired proof, and
*rows finished* is what that step completes. Three limits matter when using it.

* An operation ID or premise scope counts as one shared blocker for all
  programs. The gate discharges an indexed scope only per program, through
  `SOURCE_OBLIGATIONS`, so the finished rows assume more than one proof.
* A program that finishes no rows at its step is ranked only by its number of
  calls. The rule does not measure effort. It places `mutual_recursion` high
  although its proof needs induction over recursive calls and rules for
  `withdraw_gas`. Compare the recursion and blocker columns before choosing.
* A route that is not call-ready still needs the operations named in its cell.
  The paired proof covers both routes, so those come first.

## What a paired proof needs beyond the calls

* **Typing.** The registry admits a program only with an entry in
  `TYPED_FLOOR`. A program with a `typing` blocker needs new typing rules
  before its source proof can be registered. The `typing_refusal` field in the
  JSON gives the first refusal.
* **One entry per route.** `SOURCE_CALLS`, `SOURCE_OBLIGATIONS` and
  `TYPED_FLOOR` hold a separate entry for each route. The column *differs
  between routes* lists the facts whose two entries must be written and
  reviewed apart. Adding an entry is a reviewed change to the gate.
* **Premise scopes.** A matching `SOURCE_OBLIGATIONS` entry accounts for the
  indexed scopes, such as `range_check` and `allocation`. The proof must
  establish them. Nothing in the registry accounts for `array ownership`,
  which needs a separate argument.
* **Both releases.** The coverage tool requires a registered program to have a
  source proof in the 2.19.6 profile as well as in 2.22.0.
