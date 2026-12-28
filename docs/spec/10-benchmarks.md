# 10 Benchmarks

## 10.1 Programs (`bench/programs/`)

Each program is a directory `<name>/program.cairo` (snake_case, 11 §11.4) whose `main()`
takes no arguments. Every corpus program ([09 §9.1](09-conformance-and-forgeries.md)) is
benchmarked too, so small programs are not duplicated here.

Present at M0 (`bench/programs/`):

| Name | Stresses |
|------|----------|
| `bubble_sort` | arrays, loops, comparisons |
| `fib_iterative` | felt252 arithmetic, loops, gas withdrawal |
| `poseidon_chain` | poseidon builtin |
| `pedersen_chain` | pedersen builtin |
| `u256_mulmod` | u256 limbs, wide multiplication, range checks |

Target set (to be added; sources TODO, names to become snake_case directories, and
inputs per program with D-EXEC at M1):

| Name | Stresses |
|------|----------|
| `fib-felt` | felt252 arithmetic, loops, gas withdrawal |
| `fib-u128` | u128 overflow checks, range checks |
| `u256-mul` | u256 limbs, `u128_guarantee_mul`, wide multiplication |
| `u512-divmod` | `u512_safe_divmod_by_u256` and its hints |
| `sha256-block` | u32 bitwise, `bounded_int` candidates |
| `poseidon-merkle` | poseidon builtin, arrays |
| `pedersen-chain` | pedersen builtin |
| `dict-heavy` | `Felt252Dict`, squash, segment arena |
| `ec-ops` | ec_op builtin, `ec_point` libfuncs |
| `circuit-modmul` | circuit libfuncs, add_mod and mul_mod builtins |
| `blake2s` | blake opcode extension |
| `erc20-transfer` | Starknet contract shape: storage syscalls (run with the oracle's Starknet context) |

The set is fixed per scoreboard version; adding programs creates a new version so
historic numbers stay comparable.

## 10.2 Scoreboard (`bench/results/`)

**As built (M1).** `make bench` runs `rs/hc-bench --programs bench/programs --programs
conformance/corpus --cost-table bench/cost-tables/stwo-cairo-v0.json --out
bench/results/baseline-upstream-2.22.0.json --repeat 5`. One file per compiler (today only
the oracle); history lives in git. Each row has the run
status, bytecode length, steps, memory holes, builtin instance counts, compile wall time
and `estimated_cells` with a `calibrated` flag (false for every row, because every
weight in `stwo-cairo-v0` is UNCALIBRATED). The file records the command that produced
it.

**Target (`hc-scoreboard/v1`, by M3).** One JSON file per run, never edited by hand:
`bench/results/<date>-<git-sha>-<compiler>.json`.

```json
{
  "format": "hc-scoreboard/v1",
  "git_sha": "<repo commit>",
  "dirty": false,
  "compiler": "upstream-2.22.0 | hc-hs | hc-rs",
  "flags": "…",
  "cost_table": "bench/cost-tables/<file>",
  "machine": { "os": "…", "cpu": "…" },
  "command": "<exact command line>",
  "programs": [
    {
      "name": "fib-u128",
      "sierra_sha256": "…",
      "casm_sha256": "…",
      "certified": true,
      "metrics": {
        "steps": 0, "memory_cells": 0, "memory_holes": 0,
        "builtins": { "range_check": 0 },
        "bytecode_len": 0,
        "est_stwo_cells": { "value": 0, "uncalibrated_entries": 0 },
        "lower_bound_gap": { "steps": 0 }
      },
      "compile_ms": { "median": 0, "n": 0 }
    }
  ]
}
```

## 10.3 Honesty rules

1. A number is published only from a scoreboard file produced by `rs/hc-bench` (`make
   bench`) from a clean tree (`dirty: false` from M3; at M0 the commit that adds the file
   is the provenance).
2. Comparisons are always against `upstream-2.22.0` on the same machine in the same run.
3. `est_stwo_cells` that depends on any uncalibrated entry is shown as `(uncalibrated)`
   and excluded from headline ratios.
4. Ratios are reported per program and as a geometric mean; no cherry-picked subsets.
5. Uncertified outputs (`certified: false`) are reported separately and never in
   headline numbers.
6. Compile time is the median of n ≥ 5 runs, with n recorded.
7. A regression of any metric on any program by more than 0 is flagged in CI;
   intentional regressions require a note in the commit message.

## 10.4 Current numbers

For our own results, see [the results of the optimizer](28-results.md) for contracts and the
[benchmark board](../../bench/board/BOARD.md) for off-chain programs. The scoreboard of this chapter
(`bench/results/baseline-upstream-2.22.0.json`) measures **upstream only**:
deterministic counts (steps, holes, builtins, bytecode length) from the oracle runner
on the benchmark programs and the corpus, and machine-dependent compile wall times (see
[docs/milestones/M1-status.md](../milestones/M1-status.md) for the current totals). It has no
numbers of ours, and `estimated_cells` must not be
quoted as a cell count.
