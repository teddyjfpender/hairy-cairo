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

In unmetered mode both paths try two further transformations on an accepted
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
The recorded commands use `HC_OPT`, `HC_O2`, `HC_POWER`, `HC_UNROLL` and
`HC_CHECK` for the corresponding executables. The driver locates them
automatically in a local build.
Use `--only o1/fib` for a quick check that writes `partial.json` under
`BOARD_WORK` (default `build/board`) and leaves the published results alone.
