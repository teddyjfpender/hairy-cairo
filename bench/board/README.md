# Off-chain benchmark board

[BOARD.md](BOARD.md) summarises the runs in [results.json](results.json). The
board combines the conformance corpus, benchmark programs, parity cases, seven O1
workloads and four compiler challenge workloads. The driver starts from upstream
Cairo 2.22.0 Sierra and measures optimisation and execution. Native front-end
results are counted separately. The report records `cairo_version`, the corelib
tree digest and the corpus manifest digest. Older reports without a version
were run on 2.19.6.

## Cairo 2.22.0 results

These [measurements](BOARD.md) use the checked optimizer through
`71bb48e`. Each row starts from upstream Sierra. At the published
reference inputs the strict path changed the VM step counts as follows.

| Comparison | Fewer steps | Equal | More steps |
| --- | ---: | ---: | ---: |
| Unmetered vs upstream | 65 | 66 | 0 |
| Unmetered vs the comparison fork | 47 | 47 | 37 |
| Unmetered vs supplied Cairo 0 variants | 18 | 0 | 0 |
| Metered vs upstream | 0 | 132 | 0 |
| Metered vs the comparison fork | 0 | 74 | 58 |

The unmetered geometric mean step ratio to upstream was **0.6021**.
Upstream could not compile `boxed_enum_gas` in this mode. The strict
metered path matched the upstream step counts and all 86 reported gas
measurements. The other 46 cases had no measured gas consumption. The
run used a single budget of 2⁴⁰ for each metered input.

The seven runtime-input kernels used **0.1074** times the supplied
Cairo 0 steps by geometric mean. The two hash chains were much closer.
Pedersen took 417 steps against 463 and Poseidon took 482 against 529.
For the separate recursive Fibonacci example at 20, changing the
algorithm cut 177,712 upstream steps to 63. Recursive Cairo 0 took
177,713. See the proof scope below.

**Costs and limits.** Compared with upstream, the strict unmetered
program used more bytecode words on 46 rows and more memory holes on
three. Relative to Cairo 0, all 11 distinct kernels used larger
bytecode, with geometric mean size ratio 3.5626. Only two met the
joint step, hole and builtin criterion in the stock VM. The other nine
exceeded a zero-hole baseline. A separate VM run without the runtime
cost table met that joint criterion on all 11.

Short inputs and fallbacks can lose steps. For example, the payment
batch fallback cost 33 extra steps with eight accounts, eight rounds
and a starting balance of 88. See the [sampled changes](BOARD.md#checked-algorithms).
The board reports geometric means of positive per-row ratios rounded
to four decimal places. Counts use the raw integers, including zeroes.
These comparisons do not establish a speedup on arbitrary inputs,
a reduction in proving time or a metered speedup.

## Reading the results

| Variant | How the board selects it |
| --- | --- |
| `upstream` | Compile and run with the pinned upstream toolchain. |
| `fork` | Compile with the comparison fork and include rows matching the upstream result. |
| `o1` | Try Sierra rewrites and keep the first configuration whose output can be lowered and matches the tested inputs. Fall back to upstream. |
| `hairy` | Start with `o1`. Keep only O2 candidates accepted by `hc-check casm-o2` and matching the tested inputs. |
| `hairy_strict` | Also require `hc-check o1-loop` for the O1 step. On refusal, try O1 again with range elimination off, then use the upstream program if necessary. |
| `cairo0` | For unmetered rows with matching return values, select the lowest-step Cairo 0 variant, excluding output I/O. |

The board runs `hc-o2 --unchecked` to obtain candidates and calls the checker
itself so it can record each attempt and retry with `--skip`. A rejected O2
candidate never contributes its timings. A row labelled `certified` refers to
the O2 comparison only. The checker assumes the CASM lift is faithful. Complete
Sierra-to-CASM certificates have a separate [coverage report](../../docs/milestones/BREADTH-status.md).

The [final superoptimizer](../../docs/adr/0030-checked-superopt.md)
may combine adjacent stack reservations or simplify a loop after
translation validation. It also runs on unmetered programs where O2
finds no rewrite. Every tested input must preserve all builtin counts
and its status and return values. The board refuses a step or bytecode
increase in this stage.

In unmetered mode both paths first try a [guarded integer fold](../../docs/adr/0023-guarded-integer-folds.md)
on the original Sierra and CASM. This bypasses O1 and O2 for a matching
entry. The guard can change the number of range checks. Every tested
input must still match on other builtins, status and values, including
panic payloads. The recorded samples include code size, short runs and
fallback costs. A fallback enters the original code after doing extra work.

This stage also handles pure felt recurrences of the form
`f(n) = a f(n−1) + b f(n−2) + c` with two constant base cases. The
[checker](../../checker/HairyCairoChecker/Opt/Fold/SecondOrder.lean) walks
the original Sierra, checks both base cases, both recursive arguments and
the affine transition, and regenerates the proposed CASM. Its
`transition_sound` theorem covers the transition and
[`linear_sound`](../../spec/HairyCairoSpec/Opt/SecondOrder.lean) relates a
rolling pair to the recurrence at every felt input. These claims assume
a faithful lift and executable CASM template. A large step reduction on
the recursive benchmark reflects a change from a call tree to a linear
loop. Its supplied Cairo 0 baseline uses the call tree. The seven
runtime-input comparisons exclude that benchmark.

The same stage also checks [array sorting](../../docs/adr/0031-sorting.md).
It accepts repeated adjacent sweeps on unsigned arrays. Extra samples
cover empty, short and odd lengths. The conformance suite also supplies
unrelated arrays and checks every output element.

[Private transfer batches](../../docs/adr/0033-private-transfers.md) can use a
closed form when a runtime check proves that each payment can proceed. The
comparison includes the returned gas token even with withdrawals disabled.
For the reference input both executions refunded 1,069,200. At eight accounts,
eight rounds and an opening balance of 88, the guard fell back and added 33
steps. The recorded 44-step run uses the same code with an opening balance of
100. The test suite also compares the two VMs with a sequential ledger.

Where no fold applies, both paths check for a [wide product with a narrow
factor](../../docs/adr/0024-narrow-product.md) at the original statement
boundaries. The independent checker must accept the shorter verifier and all
changes to branches, range-check indices, stack and hint references. A row
labelled `specialized` runs this code directly. An accepted rewrite does
not determine the scope of its original lowering certificate.

On other unmetered inputs both paths try two further transformations on an accepted
O2 candidate. [Binary powering](../../docs/adr/0014-affine-power.md) targets
pure affine loops. [Unrolling](../../docs/adr/0017-unroll.md) combines pointer
increments across adjacent builtin records. Each has its own Lean replay.
The raw rows record short-input checks, counts before and after, and code
size. Powering can cost more steps at small trip counts. Both passes can
increase bytecode size. Neither is applied to metered code.

Step ratios below 1 indicate fewer VM steps. They describe the reference
input in each row. The comparison fork at `953a81e` contributes only where
it executes with the same result. Each table gives the actual denominator.
The metered run uses a budget of 2⁴⁰. Rows without a reported gas counter
are marked `unmeasured`. The gas column describes the `hairy` path. The
published strict run above predates [metered stack compaction](../../docs/adr/0042-metered-compaction.md).
On the original metered lowering the strict arm now tries this final
pass separately. It requires the same return or panic data, observable
gas and builtin usage, and rejects increases in steps, bytecode words or
memory holes. A lower step count alone does not lower the gas charge.

The separate [metered replay](metered.json) uses the original Sierra
and charges with `--compact-products`. The 132 primary inputs included
74 with fewer steps, 58 ties and no regressions. CASM shrank on 98
programs, 20 used fewer range checks and two had fewer memory holes.
The primary total was 1,344,980 → 1,309,840 steps. For example,
`programs/u256_mulmod` fell from 68,840 to 54,239 and the corpus
`amm_swap` from 3,116 to 2,564. There are also
[contract entry-point results](../contracts/README.md).

The run covers 444 cases including alternate arguments on changed
programs and selected budgets near gas transitions. Of these, 43
were refused at entry and 111 panicked. All 401 executed cases matched
the reference status, values, gas and non-range-check builtins.
No measured resource increased. Fifteen programs could only be
returned verbatim. Their entries copy the reference counts after
checking byte identity. The 117 others used structured CASM.

```sh
export HC_SUPEROPT="$(cd hs && cabal list-bin --offline hc-superopt)"
python3 -I bench/board/metered.py --compact-products --out build/metered.json
```

The resource comparison applies [ADR 0009](../../docs/adr/0009-cairo0-parity-north-star.md)
to each distinct workload. It compares every builtin individually and
retains zero baselines for pass counts. Ratios use only pairs where
both counts are positive. Bytecode size is reported separately.

The unmetered board also records `o2-run run --memory-profile` for the
actual code selected on the strict path. This executes the same program
with and without installing the runtime cost table. The runner compares
the application return or panic, gas counter, steps and all builtin counts.
The `standalone` arm uses the resulting VM memory-hole count directly.
It is reported separately because removing the runtime table changes
the harness. Stock costs stay in all primary comparisons.

The 18 Cairo 0 rows comprise 11 parameterized parity workloads and seven
runtime-input workloads. Those seven have related parity versions. The
separate per-kernel ratio selects the runtime version whenever available
to avoid counting the same algorithm twice. Rows use different argument
layouts, and a small win can be an ABI difference. A step comparison says
nothing by itself about proving time or on-chain acceptance.

## Reproduce

From the repository root, run `make setup` once and then run

```sh
make hs lean runners
python3 -I bench/board/run.py
```

For release evidence, build the pinned comparison fork and set the Cairo 0
interpreter as described in the [O1 instructions](../o1/README.md#reproducing).
Then run the checks from the root.

```sh
python3 -I bench/board/test_run.py
python3 -I bench/board/run.py --release --output-dir build/board/review
```

The release gate requires one row per program in each mode, matching
reference results for the comparison fork, all supplied Cairo 0 variants,
a replay of every selected strict rewrite and paired stock and standalone
measurements. The sole unavailable row is `boxed_enum_gas` without gas,
where the reference corelib disables its gas-reserve API. At each reference
input the strict path must use no more steps than the upstream compiler or
the fastest applicable Cairo 0 variant. It must preserve observable gas.
The standalone VM must meet the joint resource comparison on every distinct
Cairo 0 kernel. The report retains the stock VM counters even when
standalone removes a cost-table hole.

The optional fork comparison uses `O1_RUN_FORK` and `FORK_CORELIB`. Set
`C0_PYTHON` to the interpreter in a Cairo 0 environment for the Cairo 0 rows.
See the [O1 runner instructions](../o1/README.md) for the external toolchains.
The recorded commands use `HC_OPT`, `HC_O2`, `HC_FOLD`, `HC_PRODUCT`, `HC_POWER`, `HC_UNROLL`,
`HC_SUPEROPT` and `HC_CHECK` for the corresponding executables. The driver locates them
automatically in a local build.
Use `--only o1/fib` for a quick check that writes `partial.json` under
`BOARD_WORK` (default `build/board`) and leaves the published results alone.
