# bench/o2: the O2 pilot (path C, a CASM back end for hot loops)

O2 rewrites the CASM upstream emits for O1's Sierra. It removes per-iteration frames and copies,
lays the loop-carried state out periodically, keeps invariants and constants in fp homes, turns
the exit test into a count-down, shifts felt252 affine accumulators, and rotates the loop. Since
r4 it also inlines loop-free callees inside loops, deletes copies anywhere in the body, folds
pointer increments into dereference offsets, fuses the `r < c` bound of a division by a
constant, copies the exit block after the rotated back edge, drops an entry's
`int_range_try_new(0, end)` test when `end` is unsigned by its Sierra type (an assumption about
the caller, stated in the certificate), and stops returning cells the only caller never reads.
Design: [07-optimiser.o2-addendum](../../docs/spec/07-optimiser.o2-addendum.md). Certificates:
[04-certificates.o2-addendum](../../docs/spec/04-certificates.o2-addendum.md).

**Off-chain only (ADR 0010 path C).** The Round 5 driver requires `--checker <hc-check>`
or `HC_CHECK` and retries weaker rewrites after rejection. Pass `--unchecked` explicitly for
raw experimental output. Acceptance of an O2 rewrite assumes a faithful CASM lift and covers
only that step. The seven-workload results below predate the gate. See the
[benchmark board](../board/README.md) for the current metered and unmetered comparison.

## Pipeline

```
bench/o1/workloads/W.cairo
  -> o1-run sierra                    (upstream 2.22.0)            W.sierra.json
  -> hc-opt --no-gas --range on --loop stores  (O1, UNCHECKED)              W.o1.sierra.json
  -> o2-run casm                      (upstream Sierra->CASM)      W.o1.casm.json   (o2-casm/v0)
  -> hc-o2 --checker hc-check --sierra W.o1.sierra.json [--no-…] --cert C  (O2)   W.o2.casm.json + C (casm-o2/v0)
  -> o2-run run W.o1.sierra.json --casm W.o2.casm.json --arg n
```

`o2-run run --casm` assembles upstream's entry wrapper (`create_entry_code_from_params`) around
the given instructions. It runs them with upstream's hint processor and VM, so builtins,
segments and the result parsing are upstream's. Without `--casm`, the scoreboard requires the
same steps, values and holes as `o1-run`.

Both independent backends can write this IR without linking the reference
compiler. Use `hc compile-sierra program.sierra.json -o base.casm.json --o2-ir base.ir.json`
or the same flags with `hc-hs`. Include `--no-gas` for an unmetered build.
`compile-cairo` accepts `--o2-ir` alongside `--casm`. If a program needs a
constant segment or an opcode extension outside this format, omit `--o2-ir`
to get the ordinary CASM artifact. Both exporters refuse a lossy conversion
with exit code 3. The conformance gate compares their instructions, hints,
signature sizes, statement maps and reassembled words against the pinned
lowering in `o2-run`.

The current runner checks two separate proof obligations for each headline O2 result.
`hc-hs` lowers the O1 Sierra with registry claims. Its complete artifact must match the
reassembled O1 IR, including all instructions, hints and words, except the producer
label. `hc-check sierra-casm-complete` must issue a receipt for those exact bytes. The
runner also requires `hc-check casm-o2` to accept the final rewrite of that IR. Rotating
a loop changes AP and branch boundaries, so remapping PCs in the original certificate
is insufficient. These checks begin at O1 Sierra. The initial `hc-opt` transformation
remains a separate, unverified step in this historical benchmark.

The `o2-casm/v0` JSON document contains these fields.

- `functions`: `name`, `entry` pc, `entry_statement`, and `params`/`returns` cell counts;
- `statements`: Sierra statement -> pc;
- `instructions`: `pc`, `body` (upstream's serde shape of `AssertEq`/`Jump`/`Jnz`/`Call`/`Ret`/`AddAp`), `inc_ap`, `hints` (serde), `text`.

`o2-run artifact` writes it as the bytecode artifact `hc-check sierra-casm` reads.

## Commands

```
cd bench/o1/runner && CARGO_TARGET_DIR=<t> cargo build --release --offline      # o1-run
cd bench/o2/runner && CARGO_TARGET_DIR=<t> cargo build --release --offline      # o2-run
cd hs && cabal build --offline hc-opt:exe:hc-opt hc-opt:exe:hc-o2 hc-cli:exe:hc-hs
make lean                                                                       # hc-check
python3 -I bench/o2/run.py        # writes bench/o2/results.json and prints the tables
```

See the command header of [run.py](run.py) for tool, corelib and scratch path settings.

## Historical results under Cairo 2.19.6 (2026-12-18, r4, `python3 -I bench/o2/run.py`, exit 0)

Each cell is steps / range checks / holes / bytecode words. Runtime input `n`, no gas. "o2 r3" is
the `o2_r3` ablation (every r4 rewrite off), which reproduces review 3's O2.

| workload (n) | Cairo 0 best | upstream | fork | o1 | o2 r3 | o2 | o2 / Cairo 0 | o2 / upstream | o2 / o1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| felt_loop (1000) | 4016 / 0 / 0 / 33 | 8011 / 0 / 1 / 24 | 8011 / 0 / 1 / 24 | 6013 / 0 / 1 / 24 | 4014 / 0 / 1 / 27 | 4013 / 0 / 1 / 28 | 0.999 | 0.501 | 0.667 |
| fib (1000) | 3017 / 0 / 0 / 33 | 8023 / 1 / 1 / 49 | 8023 / 1 / 1 / 49 | 7027 / 1 / 1 / 52 | 3026 / 1 / 1 / 50 | 3017 / 0 / 1 / 30 | 1.0 | 0.376 | 0.429 |
| recurrence (256) | 2836 / 768 / 0 / 47 | 6406 / 1276 / 1 / 152 | 5896 / 1276 / 1 / 150 | 4625 / 766 / 1 / 112 | 3095 / 766 / 1 / 109 | 2835 / 765 / 1 / 97 | 1.0 | 0.443 | 0.613 |
| u128_checked (300) | 10520 / 1800 / 0 / 83 | 20124 / 4201 / 2701 / 272 | 12624 / 1501 / 2701 / 222 | 12628 / 1501 / 2701 / 231 | 10830 / 1501 / 2701 / 233 | 9623 / 1500 / 2701 / 287 | 0.915 | 0.478 | 0.762 |
| div12289 (256) | 4635 / 1792 / 0 / 67 | 10768 / 1791 / 1 / 261 | 10256 / 1791 / 1 / 259 | 10518 / 1791 / 1 / 265 | 8990 / 1791 / 1 / 267 | 6691 / 1790 / 1 / 272 | **1.444** | 0.621 | 0.636 |
| pedersen_chain (64) | 468 / 0 / 0 / 43 | 654 / 0 / 1 / 29 | 654 / 0 / 1 / 29 | 529 / 0 / 1 / 30 | 466 / 0 / 1 / 33 | 465 / 0 / 1 / 35 | 0.994 | 0.711 | 0.879 |
| poseidon_chain (64) | 534 / 0 / 0 / 48 | 782 / 0 / 1 / 32 | 782 / 0 / 1 / 32 | 657 / 0 / 1 / 33 | 531 / 0 / 1 / 36 | 530 / 0 / 1 / 38 | 0.993 | 0.678 | 0.807 |

Geomean of steps against the best Cairo 0 (`o2_local`: r3 plus EXITDUP, BOUND, RANGE; `o2`: plus
INLINE, COPY, PTR, DEADRET):

| | upstream | fork | o1 | o2_rotate | o2_frame | o2_noiv | o2_r3 | o2_local | o2 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| geomean | 1.9545 | 1.7945 | 1.5505 | 1.4095 | 1.2789 | 1.2143 | 1.1165 | 1.1014 | **1.0383** |
| at parity | 0 | 0 | 0 | 1 | 1 | 2 | 3 | 4 | 6 / 7 |

fib's parity is equality (3017 = 3017). div12289's remaining 8 steps per iteration are its four
overflow `jnz` (the provable panic path; Cairo 0's loop fails instead) and four values formed
before their shifted range-checked copies ([O2-status §1](../../docs/milestones/O2-status.md)).

The differential inputs pass on every arm: n in {0, 1, 2, 7, 64}, and for div12289
{0, 1, 2, 7, 257}, where 257 is the panic path. Per-n steps are in `results.json`
(`differential_steps`).

### Regressions (measured, same run)

- **Small n slower than upstream:** felt_loop n=0 13 vs 11, div12289 n=1 61 vs 58,
  pedersen_chain n=0 17 vs 14, poseidon_chain n=0 18 vs 14. Slower than O1: poseidon_chain n=0
  18 vs 17.
- **Bytecode** grows over O1 on u128_checked (287 vs 231: the inlined kernel with its panic
  paths), div12289 (272 vs 265), felt_loop, pedersen_chain and poseidon_chain (+4 to +5); it
  shrinks on fib (30 vs 52) and recurrence (97 vs 112).
- **Holes:** one per O2 row; u128_checked keeps kernel's 2701 padding holes.

### Historical certificates

- The historical raw runs used `hc-cert/casm-o2/v0` with every obligation UNCHECKED, including
  OBL-O2-EXITDUP, -BOUND, -COPY, -PTR (per loop, when used) and OBL-O2-INLINE, -RANGE, -DEADRET
  (per site, listed under `inlined`). O2-RANGE's type assumption is in `assumptions`.
- On felt_loop, pedersen_chain and poseidon_chain, `hc-check sierra-casm` accepts the
  `sierra-casm/v1` certificate carried to the O2 CASM: 8, 10 and 10 certified statements, as in
  review 3 (`results.json`, `sierra_casm_v1`).
- The four workloads using `int_range_try_new` lacked full compiler support at the
  time. The current runner requires complete receipts for all seven O1 lowerings.
- Negative check (review 3, run by hand): changing one word of a certified statement in
  felt_loop's artifact makes hc-check reject it with `OBL-GLUE-INSTANCE: statement 5 at pc 0`.

### Tests

- `hc-opt-test` (part of `make check`) runs upstream's CASM and O2's (default options) in an
  independent CASM interpreter (`hs/hc-opt/test/CasmVm.hs`): 100 random trip counts for each of
  felt_loop, fib, recurrence, u128_checked and div12289, and the review 3 affine fixtures.
- O2-RANGE and O2-DEADRET need `--sierra`, so only `run.py` exercises them.

## Open

- **O1-RANGE.** The `o1-loop` proof covers loop transformations. Eliminating range
  checks requires separate type and range proofs.
- **Gas.** Only unmetered programs are handled, so gas batching (07 addendum A.7) is not done.
- **Holes** from callee branch padding (u128_checked), now inside the loop after inlining.
- **div12289's checked arithmetic** (shifted-domain carries) and **variant threading** after
  inlining; the small-n regressions above.
- **Protocol (NEEDS-VERIFICATION).** Do stwo-cairo and the bootloader accept this CASM shape
  (backward `jnz`, fp homes, inlined bodies)? O2 output is not a Starknet contract class and must never be
  declared as one.

Review reminder: a human reviews these figures and claims before they are relied on.

### Unmetered memory measurements

Use `--memory-profile` with `o2-run run` for paired measurements on the
same pinned Rust VM. The stock runner adds a pointer to a table of builtin
prices immediately after the last bytecode word. The extra run observes
the VM access bit of that particular cell. If the cell is unused, another
run omits both the table and the pointer at initialization. The instruction
stream, wrapper, arguments, hints and VM layout remain the same. A different
return value, panic, step count, gas counter or builtin count fails the
comparison. The top-level hole count always comes from the original run.
Neither execution adjusts holes after measurement.

Use `--standalone` to select the latter runtime directly. Both options
require unmetered Sierra with no gas withdrawals or explicit builtin
price lookup. Dictionary and syscall programs may still have a gas token.
The runner reports `gas_counter` as a decimal string when the function
returns a token, even if `gas_consumed` is null. This makes the numerical
effect of a dictionary refund observable in an unmetered differential run.
The paired measurement compares that token too. This is a comparison of
VM layouts and resource counts, with no change to the verified artifact.
