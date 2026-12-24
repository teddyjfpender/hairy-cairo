# Overhead census: why modern Cairo costs more than Cairo 0

> **History.** This page was written for Cairo 2.19.6, which is no longer supported. Its numbers,
> commands and paths describe the tree of that time. Commit c04fae98 is the last one that builds it.

Status: research note, measured 2026-12-17 on branch `eff/cairo0`. Every number below was produced
by `docs/research/overhead-census/run.sh` and is stored in
`docs/research/overhead-census/census.json` (machine-readable, schema
`hairy-cairo/overhead-census/v1`). Nothing here is estimated unless marked UNMEASURED.

## 1. Answer in one page

Every executed CASM step of 25 programs (14 conformance programs, 5 bench programs, 6 census
programs) compiled by upstream cairo-lang 2.19.6 was attributed to one of 11 classes. Attribution
is exact: for all 25 programs, the steps charged to statements equal the runner's `n_steps`, and
range-check cells charged to libfuncs equal the VM's `range_check_builtin` count. The one exception
is `felt252_dict_squash` (852 cells in `transfers`, left unattributed).

What separates modern Cairo from hand-written Cairo 0 (cairo-lang 0.14.0.1, same algorithms):

| program | Cairo 2.19.6 steps | same, no auto gas | Cairo 0 steps | ratio | ratio, no auto gas |
|---|---:|---:|---:|---:|---:|
| felt_loop (felt counter, 1000 it.) | 12029 | 7014 | 7010 | 1.716 | **1.001** |
| recursion_fib (fib 15, felt) | 35742 | 16013 | 16018 | 2.231 | **1.000** |
| fib_iterative (u32 counter, 5000 it.) | 75025 | 50014 | 30008 | 2.500 | 1.667 |
| u32_loop (u32 acc and counter) | 18016 | 14009 | 10013 | 1.799 | 1.399 |
| loop_sum (u64, `acc += i*i`) | 4205 | 3399 | 1409 | 2.984 | 2.412 |
| array_sum_index (`*a.at(i)`) | 19551 | 15033 | 8020 | 2.438 | 1.874 |
| array_sum_span (`pop_front`) | 14560 | 9536 | 8020 | 1.815 | 1.189 |
| poseidon_chain (u32 counter) | 6706 | 3863 | 2829 | 2.370 | 1.366 |
| pedersen_chain (u32 counter) | 5934 | 3092 | 4365 | 1.359 | 0.708 |
| transfers (Felt252Dict ledger) | 23642 | 22931 | 29539 | 0.800 | 0.776 |
| u256_add_loop | 20506 | 17002 | 33516 | 0.612 | 0.507 |
| u256_mulmod | 68840 | 68024 | 159018 | 0.433 | 0.428 |

The findings:

1. **Gas metering is the whole gap for felt-only code.** If the automatic `withdraw_gas` is
   removed (the off-chain `#[executable]` configuration), `felt_loop` and `recursion_fib` match
   Cairo 0 to within 4 and 5 steps. The classifier's `gas + panic` share predicts the measured
   saving exactly: 5015 of 5015 steps for `felt_loop`, 25011 of 25011 for `fib_iterative` and
   19729 of 19729 for `recursion_fib`. Gas costs **5 steps per loop iteration**: `withdraw_gas`
   takes 3 steps and 1 range-check cell, and threading the GasBuiltin and RangeCheck pointers
   takes 1 step each. On cycles it also costs **PanicResult wrapping**: the out-of-gas arm makes
   every function in a call-graph cycle may-panic. That is 16.6% of `recursion_fib`.
2. **The remaining gap is integer typing and bounds checks.** Moving the loop counter and
   accumulator from felt252 to u32 doubles the step count after gas is removed (`u32_loop` 14009
   vs `felt_loop` 7014). A checked `+` costs 4 steps where felt costs 1. `i += 1` costs 2 extra
   steps (`bounded_int_trim_max`), and `i != n` costs 2. Indexing with `at(i)` costs 5 steps of
   `array_get` bounds checking per element; `pop_front` costs 2.
3. **Modern Cairo already beats Cairo 0** wherever the libfunc is better than the Cairo 0 library:
   u256 arithmetic (0.43 to 0.61x), dictionaries (0.80x) and builtin calls (`pedersen` is inline;
   Cairo 0 `hash2` is a call).
4. **No class is free in the inner loops.** Copies, alignment holes and frame overhead are 14% to
   34% of every loop program (`copies_align` + `frame`). Cairo 0 pays most of that too, because it
   also lowers loops to `call`/`ret` and also re-pushes arguments. Beating Cairo 0, not only
   matching it, therefore needs codegen that Cairo 0 programmers rarely write by hand: jump-based
   loops, loop-invariant arguments kept out of the per-iteration push, and batched gas.

Aggregate step shares over all 25 programs: useful 24.2%, gas 19.1%, copies/alignment 18.5%,
range checks 13.5%, u256 limbs 9.0%, bounds checks 7.1%, frame 7.0%, panic 1.1%, bounded-int
conversions 0.3%, array/box 0.2%, enum encoding 0.0%. The aggregate is dominated by
`bubble_sort` (319224 of 626210 steps), so use the per-program table (section 4).

## 2. Method

* **Profiler.** `rs/hc-oracle/src/census.rs` and the binary `hc-census` compile one `.cairo` file
  with the pinned upstream front end. They run the entry point through the runner's own two public
  halves, `SierraCasmRunner::prepare_starknet_context` and then `casm_run::run_function`, so the
  relocated trace is kept. Each trace step maps to its CASM instruction and Sierra statement
  through `CairoProgramDebugInfo::sierra_statement_info`. Header and footer steps are skipped
  exactly as `ProfilingInfo::from_trace` does (`cairo-lang-runner-2.19.6/src/profiling.rs`).
  Steps spent in code appended past the bytecode (the builtin cost table getter used by
  `withdraw_gas` when builtins have costs) go to the calling statement. Steps agree with the
  runner's `n_steps` for all 25 programs.
* **Holes.** A hole goes to the statement whose instruction moved `ap` over an unwritten cell.
  This covers every hole except the one the runner's entry code adds in each program, and the 5
  builtin-segment holes in the hash programs (`holes_unattributed` in the JSON).
* **No-auto-gas arm.** `hc-census --no-auto-gas` compiles with `RootDatabase::builder()
  .skip_auto_withdraw_gas()`. That is the flag behind `cairo-lang-lowering-2.19.6/src/
  add_withdraw_gas/mod.rs`. The arm runs without gas metadata. All 25 programs return identical
  values on both arms.
* **Cairo 0 arm.** `docs/research/overhead-census/cairo0/*.cairo` holds idiomatic counterparts
  using the standard library (`uint256_add`, `uint256_mul_div_mod`, `default_dict`, `hash2`,
  `assert_le`). `run_cairo0.py` runs them with `cairo-compile` / `cairo-run` (python cairo-lang
  0.14.0.1, layout `starknet_with_keccak`, isolated venv) and reads `n_steps`, holes and builtins
  from the Cairo PIE. Steps there include main's frame, a few steps of difference. The Cairo 0
  versions use felts where a Cairo 0 programmer would (counters, small accumulators). That is the
  user's comparison: hand-written Cairo 0, not a typed transliteration.
* **Classifier.** `docs/research/overhead-census/classify.py` is a pure function of the
  statement's generic libfunc, concrete libfunc, enclosing function, first type argument's generic
  type, and instruction text. Re-run it over the raw profiles to audit or re-classify.

Reproduce: `WORK=<scratch> CAIRO0_VENV=<venv> docs/research/overhead-census/run.sh`.

## 3. Classes, rules and the upstream code that produces them

Paths are relative to `~/.cargo/registry/src/index.crates.io-*/`.

| class | rule (first match wins, see `classify.py`) | produced by |
|---|---|---|
| `frame` | `function_call`, `return`; subclass `loop_recursion` when the callee is a lowered loop (`name[a-b]`) | loops become recursive functions: `cairo-lang-lowering-2.19.6/src/lower/mod.rs` `lower_expr_loop` (l.1442), `lower_loop_function` (l.388); CASM `call`/`ret`: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/function_call.rs` |
| `panic` | statement in `core::panic*` or libfunc on `core::panics::*`; for `store_temp<PanicResult<..>>` only the variant tag and padding words (payload copies stay `copies_align`, payload arithmetic stays `useful`) | `cairo-lang-lowering-2.19.6/src/panic/mod.rs` `lower_panics` (l.37): may-panic functions return `PanicResult`, and callers `enum_match` it; `enm.rs` `build_enum_init` (l.64), `build_enum_match` (l.165) |
| `gas` | `withdraw_gas`, `withdraw_gas_all`, `redeposit_gas`, `get_builtin_costs`, etc.; copies of `GasBuiltin`/`BuiltinCosts`; the share of RangeCheck-pointer threading proportional to gas's range-check cells | insertion: `cairo-lang-lowering-2.19.6/src/add_withdraw_gas/mod.rs` (l.22, 37); cycles: `graph_algorithms/feedback_set.rs` `needs_withdraw_gas` (l.25); CASM: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/gas.rs` `build_withdraw_gas` (l.34), `build_withdraw_gas_given_cost_table` (l.188); implicit threading: `cairo-lang-lowering-2.19.6/src/implicits/mod.rs` `lower_implicits` (l.32) |
| `range_check` | `u*/i*_overflowing_add/sub`, `*_diff`, `*_safe_divmod`, `*_wide_mul`, `bounded_int_add/sub/mul/div_rem`: all steps but one per invocation (the felt-equivalent op); `bounded_int_trim_min/max`: all steps; RangeCheck pointer threading not charged to gas | `invocations/int/unsigned.rs` `build_small_uint_overflowing_add` (l.19), `int/unsigned128.rs` `build_u128_overflowing_add` (l.45), `int/bounded.rs` `build_trim` (l.235) |
| `bounded_int` | `downcast`, `*_try_from_felt252`, `bounded_int_constrain`, `u128s_from_felt252`, `felt252_div` | `invocations/casts.rs` `build_downcast` (l.31), `misc.rs` `build_unsigned_try_from_felt252` (l.266), `int/bounded.rs` `build_constrain` (l.187) |
| `u256_limbs` | u256/u512 libfuncs (`u128_mul_guarantee_verify`, `u512_safe_divmod_by_u256`, `u256_safe_divmod`, `u128_guarantee_mul`, ...) and every non-copy statement inside a non-inlined corelib `core::integer::u256*`/`u512*`/`core::math::u256*` function | `int/unsigned256.rs` `build_u256_divmod` (l.47), `int/unsigned128.rs` `build_u128_guarantee_mul` (l.89), `build_u128_mul_guarantee_verify` (l.112), `int/unsigned512.rs` |
| `bounds_check` | `array_get`, `array_slice` | `invocations/array.rs` `build_array_get` (l.209): length subtraction, `TestLessThan` hint, branch, `offset+1`, `length-(offset+1)` written to a range-check cell |
| `array_box` | `array_new`, `array_snapshot_pop_front/back`, `array_len`, `span_from_tuple`, `into_box`, `unbox`, ... | `invocations/array.rs` (l.45, 139, 174, 348), `boxing.rs` |
| `enum_encoding` | `enum_init`/`enum_match` on non-panic, non-bool enums; the tag word of `store_temp<Enum>` | `invocations/enm.rs` |
| `copies_align` | `store_temp`/`store_local`/`rename`/`dup` instructions that only copy a cell or materialise a constant (`fat_pointer_copy` for Array/Span); builtin pointer threading (Pedersen, Poseidon, SegmentArena, ...); `branch_align` and `finalize_locals`/`alloc_local` (`ap += k`) | store insertion: `cairo-lang-sierra-generator-2.19.6/src/store_variables/mod.rs` `add_store_statements` (l.46); locals: `local_variables.rs` `analyze_ap_changes` (l.48); CASM: `invocations/mem.rs` `build_store_temp` (l.86), `build_finalize_locals` (l.125); alignment: `invocations/misc.rs` `build_branch_align` (l.104) with values from `cairo-lang-sierra-ap-change-2.19.6/src/compute.rs` `calc_ap_changes` (l.335) |
| `useful` | everything else: felt arithmetic (including deferred arithmetic that `store_temp` materialises), the one felt-equivalent step of each integer op, `u*_eq`, `*_is_zero`, `enum_match<bool>`, `jump`, builtin calls, `array_append`, loads, dict operations and `felt252_dict_squash` | `invocations/felt252.rs`, `misc.rs` `build_is_zero`/`build_jump`/`build_cell_eq`, `pedersen.rs`, `poseidon.rs`, `felt252_dict.rs`, `squashed_felt252_dict.rs` |

Known approximations, all conservative toward "useful":
* An integer op is credited with exactly one useful step. A felt-typed equivalent costs one step,
  and the rest is the price of the type.
* u256 code that the inliner inlines into user functions (`acc + x` in `u256_add_loop`) appears as
  u128 `overflowing_add` + `trim` and is counted as `range_check`, not `u256_limbs`.
* The RangeCheck pointer is shared by gas and integer checks. Its threading steps are split in
  proportion to range-check cells, which makes `gas` an upper bound when both use it. The measured
  no-auto-gas delta is the lower bound. For `u32_loop` the classifier says 4514 for gas and panic;
  the measured removal is 4007.

## 4. Per-program step shares (percent of VM steps; default arm)

| program | steps | gas | range_check | panic | copies_align | frame | u256_limbs | array_box | bounds_check | enum | bounded_int | useful |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| array_ops | 1291 | 23.4 | 19.7 | 0.5 | 8.5 | 10.3 | 0.0 | 5.3 | 0.4 | 0.0 | 7.2 | 24.8 |
| array_sum_index | 19551 | 24.0 | 11.9 | 0.0 | 12.9 | 10.3 | 0.0 | 0.0 | 12.8 | 0.0 | 0.0 | 28.1 |
| array_sum_span | 14560 | 34.5 | 6.9 | 0.1 | 10.4 | 13.8 | 0.0 | 6.9 | 0.0 | 0.0 | 0.0 | 27.5 |
| bitwise_ops | 20 | 0.0 | 0.0 | 0.0 | 25.0 | 15.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 60.0 |
| bubble_sort | 319224 | 15.2 | 15.8 | 0.1 | 24.1 | 5.4 | 0.0 | 0.1 | 13.1 | 0.0 | 0.2 | 26.1 |
| felt_arith | 14 | 0.0 | 0.0 | 14.3 | 14.3 | 21.4 | 0.0 | 0.0 | 0.0 | 0.0 | 7.1 | 42.9 |
| felt_loop | 12029 | 41.7 | 0.0 | 0.0 | 8.4 | 16.7 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 33.3 |
| fib_iterative | 75025 | 33.3 | 13.3 | 0.0 | 13.3 | 13.3 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 26.7 |
| loop_sum | 4205 | 20.8 | 26.8 | 0.1 | 4.8 | 9.6 | 0.0 | 0.0 | 0.0 | 0.0 | 14.2 | 23.7 |
| match_enum | 63 | 0.0 | 20.6 | 17.5 | 22.2 | 11.1 | 0.0 | 0.0 | 0.0 | 12.7 | 9.5 | 6.3 |
| panic_path | 13 | 0.0 | 0.0 | 53.8 | 7.7 | 38.5 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 |
| pedersen_chain | 5934 | 47.8 | 8.6 | 0.1 | 8.8 | 8.7 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 25.9 |
| pedersen_hash | 198 | 55.1 | 0.0 | 2.0 | 8.1 | 9.6 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 25.3 |
| poseidon_chain | 6706 | 42.3 | 7.6 | 0.1 | 7.9 | 7.7 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 34.4 |
| poseidon_hash | 144 | 23.6 | 0.0 | 2.8 | 18.8 | 6.2 | 0.0 | 12.5 | 0.0 | 0.0 | 0.0 | 36.1 |
| recursion_fib | 35742 | 38.6 | 0.0 | 16.6 | 11.0 | 11.0 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 22.7 |
| struct_option | 92 | 0.0 | 37.0 | 8.7 | 23.9 | 5.4 | 0.0 | 0.0 | 0.0 | 2.2 | 8.7 | 14.1 |
| transfers | 23642 | 5.6 | 23.5 | 1.7 | 11.2 | 3.5 | 0.0 | 0.0 | 0.0 | 0.0 | 2.5 | 51.9 |
| u128_math | 65 | 0.0 | 32.3 | 3.1 | 13.8 | 4.6 | 36.9 | 0.0 | 0.0 | 0.0 | 0.0 | 9.2 |
| u256_add_loop | 20506 | 19.5 | 24.4 | 0.0 | 29.3 | 4.9 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 21.9 |
| u256_math | 262 | 0.0 | 6.9 | 0.4 | 14.9 | 1.9 | 71.8 | 0.0 | 0.0 | 0.0 | 0.0 | 4.2 |
| u256_mulmod | 68840 | 1.2 | 3.5 | 0.0 | 11.4 | 1.8 | 81.3 | 0.0 | 0.0 | 0.0 | 0.0 | 0.9 |
| u32_loop | 18016 | 25.0 | 30.5 | 0.0 | 11.1 | 11.1 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 22.2 |
| u32_math | 38 | 0.0 | 50.0 | 5.3 | 15.8 | 7.9 | 0.0 | 0.0 | 0.0 | 0.0 | 7.9 | 13.2 |
| u64_math | 30 | 0.0 | 36.7 | 6.7 | 23.3 | 10.0 | 0.0 | 0.0 | 0.0 | 0.0 | 10.0 | 13.3 |

Exact step counts, subclasses, holes, range-check cells by class and the no-auto-gas breakdown
are in `census.json`. The shares here are `share_by_class` rounded to one decimal.

Memory holes: every attributed hole in the corpus is `copies_align`. They come from
`branch_align` (`ap += k` equalising branch ap-changes; `u256_add_loop` has 1495 holes against 0
in Cairo 0) and from `finalize_locals` reserving locals that a path never writes (`transfers` has
2000 against 0; `recursion_fib` has 987, and Cairo 0's `alloc_locals` version also has 987).
`u256_mulmod` has 1601 holes, 400 of them inside corelib u256 routines, against 4000 for Cairo 0.

## 5. Anatomy of one loop iteration

`felt_loop` (`acc = acc + i; i = i + 1` while `i != n`), steps per iteration measured from the
profile (1000 iterations; totals / 1000):

| steps | what | class |
|---:|---|---|
| 3 | `withdraw_gas`: hint+branch, `gas = rest + cost`, range-check `rest` | gas |
| 1 | `store_temp<GasBuiltin>` (pass gas counter to next iteration) | gas |
| 1 | `store_temp<RangeCheck>` `rc + 1` (only needed because gas used a cell) | gas |
| 1 | `i - n` | useful |
| 1 | `felt252_is_zero` branch | useful |
| 2 | `acc + i`, `i + 1` (deferred, materialised by `store_temp`) | useful |
| 1 | copy of `n` (loop-invariant, re-pushed every iteration) | copies_align |
| 2 | `call` + `ret` (loop lowered to recursion) | frame |
| **12** | total; Cairo 0: 7 (`i - n`, branch, 3 argument pushes, `call`, `ret`) | |

`u32_loop` is the same loop on u32, at 18 steps per iteration. Gas takes 5, as above. `i != n`
(`u32_eq`) takes 2. The checked `acc + i` (`u32_overflowing_add`) takes 4, of which 3 are
overflow checking with 1 range-check cell. `i + 1` overflow (`bounded_int_trim_max`: `i+1 !=
2^32`) takes 2. Three argument pushes take 3 (of these, `i+1` is useful and copying `acc` and `n`
is overhead), and `call` + `ret` take 2. Without gas it is 14 against Cairo 0's 10, and Cairo 0
does 1 range check on the accumulator.

## 6. Classification: what can go

(1) = removable with a proof: a certificate shows the property, so the runtime check is not
emitted. The Sierra safety contract still holds because the check was redundant.
(2) = reducible by better codegen: allocation, fusion, hoisting, batching, layout.
(3) = inherent to Sierra's safety contract on Starknet: removable only off-chain or by a protocol
change.

| class | verdict | why |
|---|---|---|
| gas | **(3) per unbounded cycle, (2)+(1) for the rest** | Sierra requires every call-graph cycle to withdraw gas so the sequencer can stop and still prove a run that runs out (NEEDS VERIFICATION as a statement of Starknet policy). The gas solver rejects a cycle without it: `found an unexpected cycle during cost computation`, observed when running with gas metadata on the no-auto-gas build. Reducible: (2) batch by unrolling, so one `withdraw_gas` pays for k iterations; (1) with a trip-count certificate (loop bound `n` known or bounded), withdraw `n * cost` once before the loop. That also makes the loop function non-panicking, which removes the gas-induced PanicResult. (2) keep GasBuiltin and RangeCheck in fixed slots instead of re-pushing them each iteration. Off-chain (`#[executable]`) all of it goes: measured 100% of the felt-code gap. |
| range_check (overflow) | **(1) mostly, (2) for the rest; inherent only where overflow is input-reachable** | Panic on overflow is Cairo source semantics, not a Sierra artefact, so a check is required unless overflow is impossible. Interval and induction facts prove it impossible for counters (`i` from 0 while `i != n` with `n` a u32 makes `i + 1` safe) and for small accumulators. Prior art: starknet-innovation rounds `induction`, `partition`, `global`, `calls`, `proof` (`ccc/rounds/*/README.md`); fork commits `954aa41`, `58a18fe`, `561d029`, `09d0262` (fuse interleaved checks). (2) choose `trim` (2 steps, 0 cells) over range-check cells, and fuse several checks into one cell (sum-of-limbs tricks). |
| panic | **(2), plus (1) where it is gas-induced** | Sierra requires failure to be a value so failed transactions stay provable, but the encoding is codegen. Today's `PanicResult` carries a variant tag plus padding to `max(payload, 2)` words and costs an `enum_match` at every call site. Options: return the tag in a fixed cell or branch on a distinct return address (2); prove no-panic (1) and drop the wrapper. `recursion_fib` loses 16.6% when no-panic is known. |
| copies_align | **(2)** | Copies come from Sierra's "every argument is a fresh push" calling convention (`store_variables/mod.rs`) and from re-pushing loop-invariant values (`n`, array fat pointers: `bubble_sort` spends 42337 steps on `fat_pointer_copy`). Holes come from `branch_align` equalising ap and from locals reserved on all paths. A certifying compiler can keep invariants in the caller frame (fp-relative), pick branch layouts with equal ap-change, and allocate locals per path. The certificate is an ap/fp layout invariant, not a range fact. |
| frame | **(2)** | Every loop iteration is a `call` + `ret` (`lower_loop_function`). A jump-based loop in CASM costs 1 jump per iteration instead of 2, and makes most argument re-pushes unnecessary. Cairo 0 idioms pay the same 2 steps, so this is where "better than Cairo 0" comes from, not parity. Caveat: on Starknet the CASM comes from the sequencer's own Sierra-to-CASM compiler (NEEDS VERIFICATION), so CASM-level loop shapes are only available if they can be expressed in Sierra that upstream lowers well, or off-chain. |
| u256_limbs | **(2), and (1) when ranges are known** | Already 2.3x better than Cairo 0 (`u256_mulmod` 68840 vs 159018). Limb routines can be fused (prior art: fork `164c62c` "evaluate bounded u256 expression trees with one final split", `dd20f46` "fuse carry checks across full four-word products"). Range facts collapse two-limb ops to one-limb ops (1), for example `ccc/rounds/elision` (high limb zero gives single-word division). |
| bounds_check | **(1), inherent only for untrusted indices** | `array_get` costs 5 steps and 1 cell per access. In `for i in 0..a.len()` the guard proves `i < len`. Prior art: fork `cda1ec4` "advance indexed spans with zero-based range cursors", `a5d1317`, `5249aa0`; `ccc/rounds/checkpop`. Measured: the span-pop version of the same sum is 9536 steps against 15033 for `at(i)` (no-auto-gas arm). |
| array_box | **(2)** | The pop-front protocol builds an `Option<@T>` and tests emptiness. That is 2 steps per element here, and it is the loop test, so it is mostly not overhead against Cairo 0's `n == 0`. Box/unbox are free when deferred. |
| enum_encoding | **(2)** | 0.0% of the aggregate. 12.7% in `match_enum` (tags plus `jmp rel [fp-5]` dispatch). Niche or packed encodings and match-to-branch fusion handle it. |
| bounded_int | **(1)** | Narrowing (`downcast`, `try_into`) costs 3 steps and 1 cell. Range facts that are already known remove it. Prior art: fork `659f6c5` "fuse nested checked integer casts with common failure", `a3c800c`. |
| useful | residual | It includes the felt-equivalent step of each integer op, so it is not all irreducible. Common-subexpression elimination, strength reduction and fusion still apply. |

## 7. What this means for hairy-cairo's north star

To beat Cairo 0 on the loop programs while keeping Starknet validity, the census ranks the work:

1. **Gas batching with certified trip counts** (gas, panic). This is the largest single class on
   every felt and hash loop: 33% to 48% of steps. Parity with Cairo 0 needs all of it removed;
   off-chain that is free. On-chain the floor is one withdraw per unbounded loop chunk, so the
   target is amortising it (one withdraw per k iterations, or per loop when the bound is known).
2. **Range and bounds facts as certificates** (range_check, bounds_check, bounded_int). These are
   7% to 41% of the integer and array loops (`loop_sum` is highest at 41%). They are certificate-friendly: each removed check
   carries an interval or induction proof the Lean checker can verify.
3. **Loop and frame codegen** (frame, copies_align). These are 14% to 34%, and this is the class
   where Cairo 0 has no advantage to match, so going below Cairo 0 has to happen here. It depends
   on whether hairy-cairo's output is Sierra (lowered by the protocol's compiler) or CASM
   (off-chain); see the caveat in section 6.
4. Keep the classes where modern Cairo already wins (u256, dict, builtins) and push them further
   with limb fusion.

UNMEASURED: proving cost (trace cells) per class. The cost table `bench/cost-tables/
stwo-cairo-v0.json` is uncalibrated, so this note ranks by VM steps, holes and range-check cells
only. Starknet storage syscalls and contract entry-point overhead are out of scope; the ledger
programs use `Felt252Dict`.

## 8. Claims needing verification

* That Starknet's sequencer compiles CASM from the declared Sierra with its own pinned compiler, so
  a third-party Sierra-to-CASM backend cannot change on-chain CASM.
* That every cycle must withdraw gas for a class to be accepted on Starknet (observed here only as
  the upstream gas solver's behaviour), and that this is what keeps failed transactions provable.
* The Cairo 0 comparisons use cairo-lang 0.14.0.1 standard-library routines. A hand-optimised
  Cairo 0 `uint256_add` or dict could be faster than the library versions measured here.
