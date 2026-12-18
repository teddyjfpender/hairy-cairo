# Review 3 counterexamples (adversarial review of `main` 66dd4c1)

Branch `review/m1c`. Each section of `run.py` reproduces one finding and counts it as standing.
The runner exits 1 while any stands. It is **not** wired into `make check`, because the findings
are open. Run it after `make rs hs lean`:

```
python3 -I conformance/forgeries/review3/run.py --only A
O2_RUN=<o2-run> C0_PYTHON=<cairo-lang 0.14.0.1 venv python> python3 -I conformance/forgeries/review3/run.py
```

Measured at 66dd4c1 (macOS aarch64, 2026-12-18): exit 1, real 2.68 s, "review3: 5
counterexample(s) standing" (A 1, B 2, C 2).

## A. The certificate chooses its own gas metadata

In certificate mode (`hc-check <cert.json>`), `checker/Main.lean:62` reads the metadata path
from the certificate's own `inputs.meta`. The metadata is `md`, which fixes what `withdraw_gas`
and `redeposit_gas` mean (`Kernel.lean` `meaning p md`).

The recipe is review 2's `loop_sum.withdraw-gas-undercharge`: registry-claimed, statement 40
charges 1 instead of upstream's 1840. Its certificate names a metadata file that says 1.

| inputs.meta | hc-check |
|---|---|
| forged (statement 40: 1) | **accepted**, partial, 146 certified |
| upstream (`hc-oracle gas-meta`) | rejected, OBL-GLUE-INSTANCE at statement 40 |

## B. hc-o2's affine rewrite miscompiles

The rewrite is OBL-O2-AFFINE. When the loop body reads the *updated* accumulator (`y = y + x` or
`y = y * x` after `x = x * 3 + i`), the loop carries `w = x + c`, so that reader sees `x + c`.

`affineAt` (`hs/hc-opt/src/HairyCairo/Opt/O2/Loop.hs:587-626`) checks the readers of the header
`acc` and of `t = a * acc`. It does not check the readers of the add's result.

| program | n | upstream | O2 |
|---|---|---|---|
| `o2/two_acc.cairo` | 2 | (10, 13) | (10, 15) |
| `o2/acc_mul2.cairo` | 2 | 30 | 44 |

For both programs, 5 of the 6 inputs (n = 0 to 5) differ; only n = 0 agrees. `bench/o2`'s
correctness gate and `hc-opt-test` exercise only the 7 scoreboard workloads, and none of them
has this shape.

## C. The Cairo 0 baselines for recurrence and u128_checked are not the strongest

`bench/o2` compares against `recurrence_expert` and `u128_checked`. Both are call-per-iteration
recursions, whereas fib and felt_loop use `jmp` loops. `cairo0/*_loop.cairo` is the same
computation as a `jmp` loop: the same range checks, and for u128_checked the same `kernel` call.

| workload (n) | committed best | jmp loop | O2 | O2 / Cairo 0 |
|---|---|---|---|---|
| recurrence (256) | 3858 | **2836** | 3095 | 0.802 → **1.091** |
| u128_checked (300) | 11419 | **10520** | 10830 | 0.948 → **1.029** |

With only these two baselines replaced, the O2 steps geomean is **1.0077** (committed 0.9532),
and 4 of 7 workloads are at parity (committed 6). div12289 has the same recursive shape and was
not rewritten: UNMEASURED.
