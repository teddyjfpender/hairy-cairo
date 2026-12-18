# Off-chain benchmark board

[BOARD.md](BOARD.md) summarises the runs in [results.json](results.json). The
board combines the conformance corpus, benchmark programs, parity cases, seven O1
workloads and four compiler challenge workloads. Upstream Cairo 2.19.6 produces
the starting Sierra. The measurements cover optimisation and execution, with no
measurement of a native Cairo front end.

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
strict path currently has no aggregate speedup in metered mode.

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

The optional fork comparison uses `O1_RUN_FORK` and `FORK_CORELIB`. Set
`C0_PYTHON` to the interpreter in a Cairo 0 environment for the Cairo 0 rows.
See the [O1 runner instructions](../o1/README.md) for the external toolchains.
The recorded commands use `HC_OPT`, `HC_O2`, `HC_FOLD`, `HC_PRODUCT`, `HC_POWER`, `HC_UNROLL` and
`HC_CHECK` for the corresponding executables. The driver locates them
automatically in a local build.
Use `--only o1/fib` for a quick check that writes `partial.json` under
`BOARD_WORK` (default `build/board`) and leaves the published results alone.
