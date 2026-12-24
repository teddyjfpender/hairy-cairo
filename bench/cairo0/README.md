# Cairo 0 baselines

> **History.** The two modern arms were measured on 17 December 2026 with Cairo 2.19.6 and a
> fork. Support for 2.19.6 has been removed, and with it the runner and driver of this page
> (last present in commit c04fae98). `results.json` stays as recorded, because the Cairo 0
> figures are still the reference that `make bench` and the [board](../board/README.md) score
> against. For Cairo 2.22.0 results see the board.

The north star for hairy-cairo's optimiser: idiomatic **modern Cairo** (latest syntax) should reach
**hand-written Cairo 0** efficiency or better (VM steps, memory holes, range checks, builtin
instances, bytecode length) while keeping Sierra's safety guarantees and full certification.
This directory measures how far today's compilers are from that line.

Every workload exists twice with identical inputs and outputs:

* `modern/<w>.cairo` — idiomatic modern Cairo. Accepted by cairo-lang 2.19.6, the
  starknet-innovation fork (2.22.0) and scarb 2.18.0 (`scarb build` on all eleven files, run
  2026-12-17).
* `cairo0/<w>.cairo` — idiomatic Cairo 0 (standard library), and for some workloads
  `cairo0/<w>_expert.cairo`, an expert version (ap-based loops, hint-guided division, direct
  builtin cell writes). The table uses the variant with the fewest steps.

The driver aborted unless every runner returned the same outputs for a workload.

## Results

Cells are `steps / range-check instances / memory holes / bytecode length (felts)`. Modern Cairo is
compiled **without gas** (the closest analogue of Cairo 0, which has no metering); the gas-metered
figures are in the second table. Lower is better; a ratio below 1 means modern Cairo beats Cairo 0.

| workload | Cairo 0 best (variant) | upstream 2.19.6 | fork | upstream / Cairo 0 | fork / Cairo 0 |
|---|---:|---:|---:|---:|---:|
| felt_loop | 5014 / 0 / 0 / 30 (felt_loop_expert) | 7003 / 0 / 1 / 38 | 7003 / 0 / 1 / 38 | 1.397 | 1.397 |
| fib | 4013 / 0 / 0 / 25 (fib_expert) | 8024 / 1 / 1 / 51 | 8024 / 1 / 1 / 51 | 2.0 | 2.0 |
| fib_rec | 177718 / 0 / 10946 / 38 (fib_rec) | 177708 / 0 / 10947 / 41 | 177708 / 0 / 10947 / 40 | 1.0 | 1.0 |
| u128_checked | 9617 / 1200 / 0 / 68 (u128_checked) | 20125 / 4201 / 2701 / 274 | 12625 / 1501 / 2701 / 224 | 2.093 | 1.313 |
| u256_arith | 8280 / 1120 / 0 / 203 (u256_arith) | 5334 / 1089 / 394 / 443 | 5038 / 1089 / 362 / 426 | 0.644 | 0.608 |
| div12289 | 7961 / 1280 / 2 / 72 (div12289_expert) | 10769 / 1791 / 1 / 263 | 10257 / 1791 / 1 / 261 | 1.353 | 1.288 |
| recurrence | 3857 / 768 / 2 / 44 (recurrence_expert) | 6407 / 1276 / 1 / 154 | 5897 / 1276 / 1 / 152 | 1.661 | 1.529 |
| array_sort | 100923 / 3907 / 62 / 200 (array_sort) | 94894 / 4161 / 2947 / 526 | 69040 / 4099 / 2 / 485 | 0.94 | 0.684 |
| dict_transfers | 8075 / 416 / 0 / 438 (dict_transfers) | 8136 / 1204 / 761 / 911 | 6664 / 628 / 937 / 879 | 1.008 | 0.825 |
| pedersen_chain | 465 / 0 / 0 / 34 (pedersen_chain_expert) | 587 / 0 / 1 / 38 | 586 / 0 / 1 / 36 | 1.262 | 1.26 |
| poseidon_chain | 531 / 0 / 0 / 39 (poseidon_chain_expert) | 717 / 0 / 1 / 31 | 714 / 0 / 1 / 42 | 1.35 | 1.345 |
| **total steps** | 326454 | 339704 | 303556 | 1.041 | 0.93 |
| **geomean of ratios** | | | | 1.268 | 1.139 |

Builtin instances other than range check are equal across all arms where used (pedersen 64,
poseidon 64). Cairo 0 output-builtin cells (used only to emit results) are excluded.

With gas metering (`--available-gas 2**40`, automatic `withdraw_gas`), `steps / range checks`:

| workload | Cairo 0 best | upstream+gas | fork+gas | upstream+gas / Cairo 0 | fork+gas / Cairo 0 |
|---|---:|---:|---:|---:|---:|
| felt_loop | 5014 | 12016 / 1001 | 12016 / 1001 | 2.396 | 2.396 |
| fib | 4013 | 13033 / 1002 | 13033 / 1002 | 3.248 | 3.248 |
| fib_rec | 177718 | 396617 / 21891 | 396617 / 21891 | 2.232 | 2.232 |
| u128_checked | 9617 | 21331 / 4502 | 13831 / 1802 | 2.218 | 1.438 |
| u256_arith | 8280 | 5468 / 1122 | 5172 / 1122 | 0.66 | 0.625 |
| div12289 | 7961 | 11799 / 2048 | 11287 / 2048 | 1.482 | 1.418 |
| recurrence | 3857 | 7437 / 1533 | 6927 / 1533 | 1.928 | 1.796 |
| array_sort | 100923 | 115958 / 8386 | 86198 / 8324 | 1.149 | 0.854 |
| dict_transfers | 8075 | 8540 / 1303 | 7068 / 727 | 1.058 | 0.875 |
| pedersen_chain | 465 | 1318 / 65 | 1315 / 65 | 2.834 | 2.828 |
| poseidon_chain | 531 | 1446 / 65 | 1443 / 65 | 2.723 | 2.718 |

Raw per-runner records (outputs, every Cairo 0 variant, builtins, the exact command) are in
`results.json`. Steps and builtin counts are deterministic; no timing is reported.

## What the gap is made of (targets for hairy-cairo)

Read from the numbers above; each is a hypothesis for the optimiser to confirm on CASM.

1. **Loop shape.** felt_loop and fib: Cairo 0 expert loops cost 5 and 4 steps per iteration;
   modern Cairo costs 7 and 8 (tail-recursive function call per iteration, plus a u32 counter
   range check in `for` over `0..n`). Lowering loops to ap-based `jmp ... if != 0` bodies with the
   frame in place is worth 1.4-2.0x on these.
2. **Redundant range checks on provably bounded values.** u128_checked: 4201 range checks
   upstream, 1501 on the fork, 1200 in Cairo 0 (exactly one per checked operation). recurrence:
   1276 vs 768, i.e. about 5.0 vs 3 cells per step — `x * 65537 + 23` cannot overflow u32 when
   `x < 12289`, which is known from the previous `% 12289`, and the division itself needs 3 cells
   (the shape of the challenge's reviewed `assurance/shifted.casm`). div12289: 1791 vs 1280 cells
   (about 7.0 vs 5 per iteration, of which 2 are the checked sums). Range analysis that a Lean
   certificate can check is the main lever.
3. **Memory holes.** u128_checked has 2701 holes in both modern arms, 0 in Cairo 0; array_sort 2947
   upstream vs 2 on the fork (the fork already fixes this case). Holes cost trace cells.
4. **Gas.** With metering on, every loop iteration and call pays a `withdraw_gas` (a range check
   and several steps): 2.2-3.2x on tight loops. Batching gas withdrawals per loop or per straight-line
   region (checkable in a certificate) is the gas-mode lever. Measured: felt_loop goes from 7003 to
   12016 steps and 0 to 1001 range checks, i.e. 5 steps and 1 range check per iteration. Whether Starknet charges a given
   program in gas or in VM resources is protocol behaviour and **needs verification** per
   execution context.
5. **Where modern Cairo already wins.** u256_arith (0.61-0.64x): the corelib u256 multiply beats
   Cairo 0's `uint256_mul`. array_sort and dict_transfers on the fork (0.68x, 0.83x) beat the Cairo 0
   versions written here; those Cairo 0 versions are not the theoretical optimum (function call per
   comparison), so treat them as upper bounds on Cairo 0.

## Rules for the Cairo 0 side

* Same algorithm and the same success/failure behaviour as the modern source on valid inputs;
  Cairo 0 has no panic messages, so only "fails" vs "succeeds" is matched.
* Kernels marked `#[inline(never)]` in the modern source take opaque typed inputs, so the Cairo 0
  kernel performs every check its types require (one range-check cell per checked operation).
  Checks may be elided only when provable from the program text (loop counters with literal
  bounds, `x < 12289` after `% 12289`, a sum of 64 non-negative u32 values checked once at the end).
  Each such elision is stated in the file header.
* No precomputation of results: the work runs at run time.
* Hints are allowed (as in all Cairo 0) only where the result is fully constrained by assertions.

## Measurement

* **Cairo 0**: cairo-lang 0.14.0.1 from PyPI in an isolated venv (`uv venv --python 3.10`),
  `c0_run.py` mirrors `starkware/cairo/lang/vm/cairo_run.py` in non-proof mode, layout
  `starknet_with_keccak`: steps are every instruction of `main` including its `ret`; memory holes and
  builtin instances from `CairoRunner.get_execution_resources()`; bytecode = `len(program.data)`.
* **Modern**: `c1-run` mirrored upstream `crates/bin/cairo-run` and ran
  `::main` through `SierraCasmRunner::run_function_with_starknet_context`; steps exclude the
  runner's entry header (both upstream and the fork subtract it in `SierraCasmRunner::execute`);
  bytecode is the assembled CASM of the whole program. Built twice from the same source:
  against crates.io `cairo-lang-* =2.19.6`, and by path against starknet-innovation/cairo at `953a81ec181d48684dd4ba1b85e6357a47274213` (Cargo version
  2.22.0) using the fork's own corelib.
* Entry/exit accounting differs slightly between the two runners (Cairo 0 counts `main`'s
  `ret`, the modern runner counts from the call into `::main`); the difference is a few steps,
  not checked further, and only visible on the smallest workloads.

In `results.json`, `$WORK` stands for the scratch directory of the recorded run, and `~` for the home
directory.

## Reproduce

```
V=/path/to/scratch   # any new directory
uv venv --python 3.10 $V/venv-cairo0/env
uv pip install --python $V/venv-cairo0/env/bin/python cairo-lang   # resolved 0.14.0.1
$V/venv-cairo0/env/bin/python -I c0_run.py cairo0/fib.cairo
```

This reruns the Cairo 0 arm. The modern arms need the runner from commit c04fae98.

## Not covered yet

BLAKE2s (modern Cairo uses the `blake2s_compress` opcode path; the Python Cairo 0 VM has no blake
opcode, so the comparison is library-vs-opcode and needs cairo-vm on the Cairo 0 side), the
challenge's Serde-based `transfer_batch` (consumer workload), and proof-mode / trace-cell costs.
All three are UNMEASURED.

## Prior art

* starknet-innovation/cairo (`953a81ec1`, Apache-2.0): the fork measured above. No code copied.
* starknet-innovation/cairo-compiler-challenge (`000f2eb17`): workload shapes taken from
  `workloads/division.cairo` (u32 / 12289, the 256-step recurrence from 17 expecting 3017) and
  `workloads/consumer` (64 transfers). Its `rounds/stock/README.md` reports, for its own corpus,
  59 examples 83104 -> 59116 steps and SHA-256 validation 3125359 -> 1484055 against an older
  upstream; those figures are theirs and were not reproduced here.
