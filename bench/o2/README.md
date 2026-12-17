# bench/o2: the O2 pilot (path C, a CASM back end for hot loops)

O2 rewrites the CASM upstream emits for O1's Sierra. It removes per-iteration frames and copies,
lays the loop-carried state out periodically, keeps invariants and constants in fp homes, turns
the exit test into a count-down, shifts felt252 affine accumulators, and rotates the loop.
Design: [07-optimiser.o2-addendum](../../docs/spec/07-optimiser.o2-addendum.md). Certificates:
[04-certificates.o2-addendum](../../docs/spec/04-certificates.o2-addendum.md).

**Off-chain only (ADR 0010 path C). Nothing here is certified.** The `casm-o2` certificates are
UNCHECKED. The O1 step before them is UNCHECKED too. A checked `sierra-casm/v1` certificate covers
only the code O2 did not touch, and only on three workloads. Unmetered programs only: there is no
gas batching.

## Pipeline

```
bench/o1/workloads/W.cairo
  -> o1-run sierra                    (upstream 2.19.6)            W.sierra.json
  -> hc-opt --range on --loop stores  (O1, UNCHECKED)              W.o1.sierra.json
  -> o2-run casm                      (upstream Sierra->CASM)      W.o1.casm.json   (o2-casm/v0)
  -> hc-o2 [--no-…] --cert C [--v1 IN OUT]  (O2)                   W.o2.casm.json + C (casm-o2/v0)
  -> o2-run run W.o1.sierra.json --casm W.o2.casm.json --arg n
```

`o2-run run --casm` assembles upstream's entry wrapper (`create_entry_code_from_params`) around
the given instructions. It runs them with upstream's hint processor and VM, so builtins,
segments and the result parsing are upstream's. Without `--casm`, the scoreboard requires the
same steps, values and holes as `o1-run`.

`o2-casm/v0` (`o2-run casm`) is JSON:

- `functions`: `name`, `entry` pc, `entry_statement`, and `params`/`returns` cell counts;
- `statements`: Sierra statement -> pc;
- `instructions`: `pc`, `body` (upstream's serde shape of `AssertEq`/`Jump`/`Jnz`/`Call`/`Ret`/`AddAp`), `inc_ap`, `hints` (serde), `text`.

`o2-run artifact` writes it as the bytecode artifact `hc-check sierra-casm` reads.

## Commands

```
cd bench/o1/runner && CARGO_TARGET_DIR=<t> cargo build --release --offline      # o1-run
cd bench/o2/runner && CARGO_TARGET_DIR=<t> cargo build --release --offline      # o2-run
cd hs && cabal build --offline hc-opt:exe:hc-opt hc-opt:exe:hc-o2 hc-cli:exe:hc-hs
make lean                                                                       # hc-check (optional)
python3 -I bench/o2/run.py        # writes bench/o2/results.json and prints the tables
```

Environment: `O1_RUN`, `O1_RUN_FORK`, `O2_RUN`, `HC_OPT`, `HC_O2`, `HC_HS`, `HC_CHECK`,
`C0_PYTHON` (cairo-lang 0.14.0.1 venv), `UPSTREAM_CORELIB`, `FORK_CORELIB`, `O2_WORK`. The fork
and Cairo 0 baselines are set up as in [bench/o1](../o1/README.md).

`run.py` fails if any arm differs from upstream's status and values at the scoreboard input or at
any differential input. It also fails if the Cairo 0 reference disagrees, or if `hc-check`
rejects a carried v1 certificate.

## Results (2026-12-18, `python3 -I bench/o2/run.py`, exit 0)

Each cell is steps / range checks / holes / bytecode words. Runtime input `n`, no gas.

| workload (n) | Cairo 0 best | upstream | fork | o1 | o2 | o2 / Cairo 0 | o2 / upstream | o2 / o1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| felt_loop (1000) | 4016 / 0 / 0 / 33 | 8011 / 0 / 1 / 24 | 8011 / 0 / 1 / 24 | 6013 / 0 / 1 / 24 | 4014 / 0 / 1 / 27 | 1.0 | 0.501 | 0.668 |
| fib (1000) | 3017 / 0 / 0 / 33 | 8023 / 1 / 1 / 49 | 8023 / 1 / 1 / 49 | 7027 / 1 / 1 / 52 | 3026 / 1 / 1 / 50 | **1.003** | 0.377 | 0.431 |
| recurrence (256) | 3858 / 768 / 2 / 45 | 6406 / 1276 / 1 / 152 | 5896 / 1276 / 1 / 150 | 4625 / 766 / 1 / 112 | 3095 / 766 / 1 / 109 | 0.802 | 0.483 | 0.669 |
| u128_checked (300) | 11419 / 1800 / 0 / 79 | 20124 / 4201 / 2701 / 272 | 12624 / 1501 / 2701 / 222 | 12628 / 1501 / 2701 / 231 | 10830 / 1501 / 2701 / 233 | 0.948 | 0.538 | 0.858 |
| div12289 (256) | 9499 / 1792 / 2 / 83 | 10768 / 1791 / 1 / 261 | 10256 / 1791 / 1 / 259 | 10518 / 1791 / 1 / 265 | 8990 / 1791 / 1 / 267 | 0.946 | 0.835 | 0.855 |
| pedersen_chain (64) | 468 / 0 / 0 / 43 | 654 / 0 / 1 / 29 | 654 / 0 / 1 / 29 | 529 / 0 / 1 / 30 | 466 / 0 / 1 / 33 | 0.996 | 0.713 | 0.881 |
| poseidon_chain (64) | 534 / 0 / 0 / 48 | 782 / 0 / 1 / 32 | 782 / 0 / 1 / 32 | 657 / 0 / 1 / 33 | 531 / 0 / 1 / 36 | 0.994 | 0.679 | 0.808 |

Geomean of steps against the best Cairo 0, with the ablations (`o2_rotate`: rotation only;
`o2_frame`: plus copy removal; `o2_noiv`: plus constants; `o2`: plus induction and affine
rewrites):

| | upstream | fork | o1 | o2_rotate | o2_frame | o2_noiv | o2 |
|---|---:|---:|---:|---:|---:|---:|---:|
| geomean | 1.6686 | 1.532 | 1.3237 | 1.2033 | 1.0918 | 1.0367 | **0.9532** |
| at parity | 0 | 0 | 0 | 1 | 2 | 5 | 6 / 7 |

The differential inputs pass on every arm: n in {0, 1, 2, 7, 64}, and for div12289
{0, 1, 2, 7, 257}, where 257 is the panic path. Per-n steps are in `results.json`
(`differential_steps`).

### Regressions (measured, same run)

- **Small n is slower than upstream.** The new prologue and the rotated loop's extra exit cost a
  few steps when the loop runs zero or one times:

  | workload | n | o2 | upstream |
  |---|---:|---:|---:|
  | felt_loop | 0 | 13 | 11 |
  | fib | 0 | 25 | 23 |
  | u128_checked | 0 | 29 | 24 |
  | div12289 | 1 | 64 | 58 |
  | pedersen_chain | 0 | 17 | 14 |
  | poseidon_chain | 0 | 18 | 14 |

- **Some small n are slower than O1:**

  | workload | n | o2 | o1 |
  |---|---:|---:|---:|
  | u128_checked | 0 | 29 | 28 |
  | div12289 | 1 | 64 | 63 |
  | poseidon_chain | 0 | 18 | 17 |

- **Bytecode grows by 2 to 3 words over O1's** on felt_loop, u128_checked, div12289,
  pedersen_chain and poseidon_chain, from the rotated test and the prologue. It shrinks on fib
  (-2) and recurrence (-3). Against the Cairo 0 references it is smaller on felt_loop, pedersen_chain and
  poseidon_chain. It is larger on fib (50 vs 33), recurrence (109 vs 45), u128_checked
  (233 vs 79) and div12289 (267 vs 83): upstream's per-libfunc code, panic paths and
  `#[inline(never)]` wrappers stay.
- **fib misses parity** (3026 vs 3017). The loop itself is 3 steps per iteration, like Cairo 0's
  `fib_ap3`. The 9 extra steps are overhead around the loop: main's `int_range_try_new`, the
  call/return copies of the range, and the prologue.
- **Holes:** u128_checked keeps 2701 holes, where Cairo 0 has 0. They come from `ap += 9`
  padding in kernel's success branch, which O2 does not touch.

### Certificates

- Each `hc-o2` run writes `hc-cert/casm-o2/v0` with every obligation UNCHECKED.
- On felt_loop, pedersen_chain and poseidon_chain, `hc-check sierra-casm` accepts the
  `sierra-casm/v1` certificate carried to the O2 CASM. It is `partial`: it covers 8, 10 and
  10 statements (`results.json`, `sierra_casm_v1`). Every statement of the rewritten loop
  function is unclaimed.
- The other four workloads have no v1 certificate, because `hc-hs` does not support
  `int_range_try_new`.
- Negative check, run by hand: changing one word of a certified statement in felt_loop's
  artifact makes hc-check reject it with `OBL-GLUE-INSTANCE: statement 5 at pc 0`.

### Tests

- `hc-opt-test` (part of `make check`) runs upstream's CASM and O2's in an independent CASM
  interpreter (`hs/hc-opt/test/CasmVm.hs`).
- It covers 100 random trip counts for each of felt_loop, fib, recurrence, u128_checked and
  div12289.
- It requires equal return cells and fewer steps at n = 40.

## Open

- **A checker entry for `casm-o2`.** SIM, DELETE, FLOAT and RELOC are executable checks given
  the witness. FRAME, IV and AFFINE need an inductive proof.
- **`int_range_try_new` in `hc-hs`**, so that v1 covers fib, recurrence, u128_checked and
  div12289.
- **Gas.** Only unmetered programs are handled, so gas batching (07 addendum A.7) is not done.
- **Holes** from callee branch padding (u128_checked).
- **Overhead around the loop**: call/return copies and the small-n regressions above.
- **Protocol (NEEDS-VERIFICATION).** Do stwo-cairo and the bootloader accept this CASM shape
  (backward `jnz`, fp homes)? O2 output is not a Starknet contract class and must never be
  declared as one.

Review reminder: a human reviews these figures and claims before they are relied on.
