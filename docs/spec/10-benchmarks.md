# 10 Benchmarks

## 10.1 Programs (`bench/programs/`)

Each program is a directory with a Cairo source, its inputs, and a one-line statement
of what it stresses. Initial set (sources TODO at M0):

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

One JSON file per run, never edited by hand: `bench/results/<date>-<git-sha>-<compiler>.json`.

```json
{
  "format": "hc-scoreboard/v1",
  "git_sha": "<repo commit>",
  "dirty": false,
  "compiler": "upstream-2.19.6 | hc-hs | hc-rs",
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

1. A number is published only from a scoreboard file produced by `rs/hc-bench run` from a
   clean tree (`dirty: false`).
2. Comparisons are always against `upstream-2.19.6` on the same machine in the same run.
3. `est_stwo_cells` that depends on any uncalibrated entry is shown as `(uncalibrated)`
   and excluded from headline ratios.
4. Ratios are reported per program and as a geometric mean; no cherry-picked subsets.
5. Uncertified outputs (`certified: false`) are reported separately and never in
   headline numbers.
6. Compile time is the median of n ≥ 5 runs, with n recorded.
7. A regression of any metric on any program by more than 0 is flagged in CI;
   intentional regressions require a note in the commit message.

## 10.4 Current numbers

None. All metrics are UNMEASURED at M0.
