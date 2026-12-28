# Release gate status on Cairo 2.22.0

**This is a measurement of 23 December 2026. It is not repeated for each commit, so later proofs are not in it.**

Measured on 2026-12-23 at commit `cf3f6b4b` of the integration branch, with the
checker below. The gate counts the direct calls that are proved to return. **The
complete `make check` passed on that commit** (exit code 0), and so did
`make contract-qualification`. Later commits that change the checker, the compiler
or the corpus make this page stale.

An earlier version of this page, from commit `34ba5681`, said that `make check`
had also passed at `876cd738`. No log or exit code of that run was kept, so it
does not count as a pass. The first recorded pass is at `1512d034`, with the
same counts as below.

`make check` does not include the release gate. The gate itself, run by
`make production-preflight`, still fails in every view below. The release
criterion is the default view, which assumes nothing.

- Coverage: `build/conform/metered-coverage.json`, sha256
  `94120d4898ccc392778709fd2ced43de9e3524bc76f7dc12d90231c9f3f9141c`
- Checker: `checker/.lake/build/bin/hc-check`, sha256
  `8b16a2a5de4d2f3e2cd513da113169660278355881d76e52eaf7e7bfff910cfa`
- Contract report: `build/conform/contract-qualification.json`, no failed run
- Corpus: 100 programs on two routes (reference, native), 200 routes

A route is clean when no open line names it. A line without a route counts
against both, except a typing line that names one. A line covers one category
of one program or route and can list many statements.

## Open lines by view

| Category | Default | `air.range_check` | `alloc.segments` | `alloc.segments` and `alloc.provenance` | Qualified only | All production contracts, same as `--assume-all` | `--assume-all` with typed-family |
|---|---:|---:|---:|---:|---:|---:|---:|
| allocation | 161 | 161 | 0 | 0 | 161 | 0 | 0 |
| array ownership | 159 | 159 | 159 | 66 | 159 | 66 | 66 |
| deferred | 2 | 2 | 2 | 2 | 2 | 2 | 2 |
| external_air | 44 | 44 | 44 | 44 | 0 | 0 | 0 |
| external_arena | 14 | 14 | 14 | 14 | 14 | 0 | 0 |
| external_boxed_guarantee | 2 | 2 | 2 | 2 | 2 | 2 | 2 |
| external_cheatcode | 2 | 2 | 2 | 2 | 2 | 2 | 2 |
| external_circuit | 8 | 8 | 8 | 8 | 8 | 0 | 0 |
| external_dictionary | 14 | 14 | 14 | 14 | 14 | 14 | 14 |
| external_random | 4 | 4 | 4 | 4 | 4 | 0 | 0 |
| external_rc96 | 8 | 8 | 8 | 8 | 0 | 0 | 0 |
| external_squash | 14 | 14 | 14 | 14 | 14 | 14 | 14 |
| external_system | 20 | 20 | 20 | 20 | 20 | 0 | 0 |
| gas_metadata | 32 | 32 | 32 | 32 | 32 | 0 | 0 |
| incomplete typing | 88 | 88 | 88 | 88 | 88 | 88 | 61 |
| missing bridge | 4 | 4 | 4 | 4 | 4 | 4 | 4 |
| missing paired source proof | 88 | 88 | 88 | 88 | 88 | 88 | 88 |
| range_check | 144 | 30 | 144 | 144 | 144 | 2 | 2 |
| runtime_return | 34 | 34 | 34 | 34 | 34 | 0 | 0 |
| runtime_table | 8 | 8 | 8 | 8 | 8 | 0 | 0 |
| uncovered invocations | 122 | 122 | 122 | 122 | 122 | 122 | 122 |
| whole-program semantic typing | 122 | 122 | 122 | 122 | 122 | 122 | 122 |
| word settlement | 8 | 8 | 8 | 8 | 8 | 8 | 8 |
| **Open lines** | **1102** | **988** | **941** | **848** | **1050** | **534** | **507** |
| Closed for honest runs only | 0 | 0 | 161 | 254 | 0 | 254 | 254 |
| **Clean routes of 200** | 24 | 24 | 24 | 24 | 24 | 24 | 24 |

The row *Closed for honest runs only* counts lines that are not in the total above
it. The gate prints each of them. No proof makes a prover follow the contracts that
close them.

What each view means:

- **Default.** No contract and no weaker typing policy.
- **`alloc.segments`, `alloc.provenance`.** These are trusted premises. Lines
  closed under them are closed for honest VM runs only. No proof makes the
  prover follow them. The contract report skips `alloc.provenance` on all 157
  applicable routes, so it has no runtime evidence.
- **Qualified only.** `air.bitwise`, `air.ec_op`, `air.mul_mod`,
  `air.pedersen`, `air.poseidon` and `air.range_check96`. They were checked on
  the tested runs and are not proved for all runs. `air.add_mod` does not
  qualify: 4 of its 8 runs never reach the builtin. This keeps the
  `external_circuit` lines open.
- **All production contracts.** `--assume-all` selects the same 18 ids and
  gives the same lines. It never enables typed-family, `host.cheatcode` (test
  only) or a requirement on the caller: `host.returned_block`, `alloc.entry`
  and `arena.validated`. Naming all three as well leaves 494 lines.
- **Test host.** Every production contract plus the test-only and caller ids
  leaves 492 lines and the same 24 clean routes. This view is informational and
  never qualifies a release.
- **typed-family.** A separate opt-in to a weaker typing contract. It closes
  27 typing lines.

No contract makes another route clean, because the affected programs also lack
typing or a paired source proof, which no contract supplies.

`air.range_check` alone leaves 30 `range_check` lines. 28 of them are on
routes that call the runner's return word, so they also need
`starknet_os.program_tail`. The other two are `boxed_enum_gas`, which the
range segment check does not accept on either route.

With every production contract, 66 `array ownership` lines stay open: 22 in
the 11 programs that fail the append check and 44 in other programs. The 14
`external_dictionary` lines have no contract.

## Direct calls

| Direct calls, both routes | Calls | Program routes |
|---|---:|---:|
| Covered by a paired source proof | 82 | 20 |
| Counted, because the callee is proved to return | 504 | 54 |
| Open | 1,394 | 122 |

The counted calls close 54 lines in every view, by default and without a contract.
A counted call has a proved Sierra execution. No machine run is constructed, and
the program's missing paired source proof stays open, so no route became clean.
See [What a direct call means](call-sites.md#calls-that-count).

## Baseline a7f40aea

The same corpus and definitions, using that commit's own coverage report and
gate. It had no qualified view and no `alloc.provenance`. Its `--assume-all`
included `host.cheatcode` and `host.returned_block`.

| Category | Default | `air.range_check` | `alloc.segments` | `--assume-all` | `--assume-all` with typed-family |
|---|---:|---:|---:|---:|---:|
| allocation | 161 | 161 | 68 | 68 | 68 |
| array ownership | 157 | 157 | 157 | 157 | 157 |
| deferred | 2 | 2 | 2 | 0 | 0 |
| external_air | 44 | 44 | 44 | 0 | 0 |
| external_arena | 14 | 14 | 14 | 0 | 0 |
| external_boxed_guarantee | 2 | 2 | 2 | 0 | 0 |
| external_cheatcode | 2 | 2 | 2 | 0 | 0 |
| external_circuit | 8 | 8 | 8 | 0 | 0 |
| external_dictionary | 14 | 14 | 14 | 14 | 14 |
| external_random | 4 | 4 | 4 | 0 | 0 |
| external_rc96 | 8 | 8 | 8 | 0 | 0 |
| external_squash | 14 | 14 | 14 | 0 | 0 |
| external_system | 20 | 20 | 20 | 0 | 0 |
| gas_metadata | 32 | 32 | 32 | 14 | 14 |
| incomplete typing | 87 | 87 | 87 | 87 | 71 |
| missing bridge | 109 | 109 | 109 | 109 | 109 |
| missing paired source proof | 89 | 89 | 89 | 89 | 89 |
| range_check | 146 | 70 | 146 | 70 | 70 |
| runtime_return | 34 | 34 | 34 | 0 | 0 |
| runtime_table | 8 | 8 | 8 | 0 | 0 |
| uncovered invocations | 178 | 178 | 178 | 178 | 178 |
| whole-program semantic typing | 142 | 142 | 142 | 142 | 142 |
| word settlement | 8 | 8 | 8 | 0 | 0 |
| **Open lines** | **1283** | **1207** | **1190** | **928** | **912** |
| **Clean routes of 200** | 22 | 22 | 22 | 22 | 22 |

## What rose and why

Every category that is higher than at a7f40aea in the same view is listed
here. None rose because a proof was lost.

| Category | View | Change | Reason |
|---|---|---|---|
| `array ownership` | default, `air.range_check`, `alloc.segments` | 157 to 159 | The gate now also lists array reads and span conversions. This adds `dict_entries` on both routes. The statements behind these lines rose from 1,070 to 1,340 |
| `incomplete typing` | all but typed-family | 87 to 88 | The gate now reads typing exactness from the checker's receipt. The native route of `u512_divmod` is only exact up to allocation, which the older gate did not report |
| `external_squash` | `--assume-all` | 0 to 14 | `runtime.dict_squash` closes nothing until its premise is composed with the range proof |
| `word settlement`, `deferred`, `external_boxed_guarantee` | `--assume-all` | 0 to 8, 0 to 2, 0 to 2 | These `blake_guarantees` lines rest on `host.returned_block`, now a caller requirement and not a production contract |
| `external_cheatcode` | `--assume-all` | 0 to 2 | `host.cheatcode` is test only and no longer counts |

## What fell

- **`missing bridge`, 109 to 4.** Only `function_call`, `coupon_call`,
  `dummy_function_call` and `unsafe_panic` have no standalone rule. The
  invocations without a standalone rule on the reference route fell from 2,155
  before this merge to 1,046, of which 993 are `function_call`. They include the
  calls that are now counted or belong to a paired source proof, so this is not
  the number of open calls above.
- **`whole-program semantic typing`, 142 to 122.** Loops, recursion and wider
  result types.
- **`uncovered invocations`, 178 to 122.** 54 of these lines closed because their
  only uncovered operations were direct calls that are now counted.
- **Default, 1,283 to 1,102.** Besides those three, `sint_ops` lost all five of its lines, on both
  routes, to a source proof for every input. The three rises above offset part
  of that. It accounts for the two new clean routes.
- **`range_check` with every contract, 70 to 2 lines, 590 to 2 statements.**
  The range pointer is now followed through helper calls.
- **`allocation` under `alloc.segments`, 68 to 0.** For honest VM runs only.
- **`array ownership` with every contract, 157 to 66.** For honest VM runs only.
  Before this merge it was 64: `sn_cheatcode` now lists its `span_from_tuple`
  statements on both routes.
- **`gas_metadata` with every contract, 14 to 0.** Through
  `runtime.segment_arena_gas`, a trusted layout premise that the pinned runner
  does not meet when a run has adjacent dictionaries. The contract report
  skips it on all 14 routes, so it has no runtime evidence.

## Reproduce

```sh
make check
export HC_CAIRO_VM_LEAN="$HOME/code/starknet/cairo-vm-lean"
make contract-qualification
python3 -I tools/check_release_coverage.py build/conform/metered-coverage.json \
  checker/.lake/build/bin/hc-check --o2-run build/runners/release/o2-run \
  --view qualified --summary build/conform/qualified.json
```

Replace `--view qualified` with `--assume ID,ID`, `--view production`,
`--assume-all` or `--assume-all --policy typed-family`. The gate checks the
model's evidence pins itself, so it needs `HC_CAIRO_VM_LEAN` too. Without it
the qualified view silently equals the default view.
