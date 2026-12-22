# Release gate status on Cairo 2.22.0

Measured on 2026-12-22 at commit 876cd738 of the integration branch, after
`make check` passed. Later commits that change the checker, the compiler or
the corpus make this page stale. The gate fails in every view below. The
release criterion is the default view, which assumes nothing.

- Coverage: `build/conform/metered-coverage.json`, sha256
  `a7ffdb84152c16f211b9e0893d894291c511d78a254d5d556f1ae49ebdbfaedc`
- Checker: `checker/.lake/build/bin/hc-check`, sha256
  `e0eb62bcdfddb9f5bff3a74fecb7835a1a23c05ba55d3004c6106c942e584796`
- Contract report: `build/conform/contract-qualification.json`, no failed run
- Corpus: 100 programs on two routes (reference, native), 200 routes

A route is clean when no open line names it. A line without a route counts
against both, except a typing line that names one. A line covers one category
of one program or route and can list many statements.

## Open lines by view

| Category | Default | `air.range_check` | `alloc.segments` | `alloc.segments` and `alloc.provenance` | Qualified only | All production contracts, same as `--assume-all` | `--assume-all` with typed-family |
|---|---:|---:|---:|---:|---:|---:|---:|
| allocation | 161 | 161 | 0 | 0 | 161 | 0 | 0 |
| array ownership | 159 | 159 | 159 | 64 | 159 | 64 | 64 |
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
| incomplete typing | 88 | 88 | 88 | 88 | 88 | 88 | 71 |
| missing bridge | 109 | 109 | 109 | 109 | 109 | 109 | 109 |
| missing paired source proof | 88 | 88 | 88 | 88 | 88 | 88 | 88 |
| range_check | 144 | 30 | 144 | 144 | 144 | 2 | 2 |
| runtime_return | 34 | 34 | 34 | 34 | 34 | 0 | 0 |
| runtime_table | 8 | 8 | 8 | 8 | 8 | 0 | 0 |
| uncovered invocations | 176 | 176 | 176 | 176 | 176 | 176 | 176 |
| whole-program semantic typing | 142 | 142 | 142 | 142 | 142 | 142 | 142 |
| word settlement | 8 | 8 | 8 | 8 | 8 | 8 | 8 |
| **Open lines** | **1281** | **1167** | **1120** | **1025** | **1229** | **711** | **694** |
| **Clean routes of 200** | 24 | 24 | 24 | 24 | 24 | 24 | 24 |

What each view means:

- **Default.** No contract and no weaker typing policy.
- **`alloc.segments`, `alloc.provenance`.** These are trusted premises. Lines
  closed under them are closed for honest VM runs only. No proof makes the
  prover follow them.
- **Qualified only.** `air.bitwise`, `air.ec_op`, `air.mul_mod`,
  `air.pedersen`, `air.poseidon` and `air.range_check96`. They were checked on
  the tested runs and are not proved for all runs. `air.add_mod` does not
  qualify: 4 of its 8 runs never reach the builtin. This keeps the
  `external_circuit` lines open.
- **All production contracts.** `--assume-all` selects the same 18 ids and
  gives the same lines. It never enables typed-family, `host.cheatcode` (test
  only) or `host.returned_block` (a requirement on the caller).
- **typed-family.** A separate opt-in to a weaker typing contract. It closes
  17 typing lines.

No contract makes another route clean, because the affected programs also lack
typing or a paired source proof, which no contract supplies.

`air.range_check` alone leaves 30 `range_check` lines. 28 of them are on
routes that call the runner's return word, so they also need
`starknet_os.program_tail`. The other two are `boxed_enum_gas`, which the
range segment check does not accept on either route.

With every production contract, 64 `array ownership` lines stay open: 22 in
the 11 programs that fail the append check and 42 in other programs. The 14
`external_dictionary` lines have no contract.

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
| `array ownership` | default, `air.range_check`, `alloc.segments` | 157 to 159 | The checker now also lists array reads. This adds `dict_entries` on both routes. The statements behind these lines rose from 1,070 to 1,310 |
| `incomplete typing` | all but typed-family | 87 to 88 | The gate now reads typing exactness from the checker's receipt. The native route of `u512_divmod` is only exact up to allocation, which the older gate did not report |
| `external_squash` | `--assume-all` | 0 to 14 | `runtime.dict_squash` closes nothing until its premise is composed with the range proof |
| `word settlement`, `deferred`, `external_boxed_guarantee` | `--assume-all` | 0 to 8, 0 to 2, 0 to 2 | These `blake_guarantees` lines rest on `host.returned_block`, now a caller requirement and not a production contract |
| `external_cheatcode` | `--assume-all` | 0 to 2 | `host.cheatcode` is test only and no longer counts |

## What fell

- **Default, 1,283 to 1,281.** `sint_ops` lost all five of its lines, on both
  routes, to a source proof for every input. The three rises above offset part
  of that. It accounts for the two new clean routes.
- **`range_check` with every contract, 70 to 2 lines, 590 to 2 statements.**
  The range pointer is now followed through helper calls.
- **`allocation` under `alloc.segments`, 68 to 0.** For honest VM runs only.
- **`array ownership` with every contract, 157 to 64.** For honest VM runs only.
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

Cairo 2.19.6 is not in the release gate and was not measured.
