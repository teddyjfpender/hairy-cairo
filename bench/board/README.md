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
| `hairy_strict` | Also require `hc-check o1-loop` for the O1 step. When it rejects, try O2 on the upstream program. |
| `cairo0` | For unmetered rows with matching return values, select the lowest-step Cairo 0 variant, excluding output I/O. |

The board runs `hc-o2 --unchecked` to obtain candidates and calls the checker
itself so it can record each attempt and retry with `--skip`. A rejected O2
candidate never contributes its timings. A row labelled `certified` refers to
the O2 comparison only. The checker assumes the CASM lift is faithful. Complete
Sierra-to-CASM certificates have a separate [coverage report](../../docs/milestones/BREADTH-status.md).

Step ratios below 1 indicate fewer VM steps. The comparison fork at `953a81e`
did not compile `bounded_guarantees` or `int_consts`, so its aggregate covers
106 programs. Cairo 0 comparisons cover 18 programs. The metered run uses a
budget of 2⁴⁰. Rows without a reported gas counter are marked `unmeasured`.
The gas relation describes the selected path on the tested inputs.

## Reproduce

From the repository root, run `make setup` once and then run

```sh
make hs lean runners
python3 -I bench/board/run.py
```

The optional fork comparison uses `O1_RUN_FORK` and `FORK_CORELIB`. Set
`C0_PYTHON` to the interpreter in a Cairo 0 environment for the Cairo 0 rows.
See the [O1 runner instructions](../o1/README.md) for the external toolchains.
Use `--only o1/fib` for a quick check that writes `partial.json` under
`BOARD_WORK` (default `build/board`) and leaves the published results alone.
