# Review 2 counterexamples (adversarial review of `main` 8e1dd38)

> **Release profile.** The regression now runs on the Cairo 2.22.0 release corpus
> (`build/targets/2.22.0/corpus`, from `make corpus`) with the 2.22.0 oracle and `hc-conform`.
> Genuine certificates are registry-claimed, so `recipes/` hold only the forging edits, and
> section B replays every unclaimed `sierra-casm/` recipe or, when the registry claims leave none,
> every F-GAS recipe. The findings below are history: they were measured on the corpus of
> Cairo 2.19.6, which is no longer supported.

Branch `review/m1x` (merged into `main`). Each item below stood at 8e1dd38. **They are now
fixed or documented, and `run.py` is a regression gate.** Each section checks the fixed
behaviour and exits 1 if a counterexample stands again. `make conform`, and therefore
`make check`, runs sections A to E. Section F needs `O1_RUN`. The status of each finding is in
`docs/milestones/M1-status.md` §9. Run it by hand after `make rs hs lean`:

```
python3 -I conformance/forgeries/review2/run.py            # sections A-E
O1_RUN=<o1-run from bench/o1/runner> python3 -I conformance/forgeries/review2/run.py   # adds F
python3 -I conformance/forgeries/review2/run.py --write    # regenerate recipes/ and their D-EXEC verdicts
```

Measured at 8e1dd38 (macOS aarch64, 2026-12-18): `run.py` with `O1_RUN` set, exit 1, real
14.82 s, "34 counterexample(s) standing" (A 4, B 16, C 1, D 1, E 5, F 7). After the fixes it
reports 0. The sections below describe the original findings; the fixes are:
- A: gas amounts come from `hc-check --meta`, upstream's metadata; OBL-GLUE-FRAME.
- B: the M1-status text is corrected, and the 16 are pinned.
- C: `entry_pc` is required for every complete certificate.
- D: `--expect conformance/expected-support.json`.
- E: `hc-opt --lower-with`.
- F: the `gas-excess` relation, and a small-n budget sweep.

## A. Claimed forgeries the checker accepts (`recipes/`, replayed by `hc-conform forgeries`)

Each recipe starts from the oracle certificate, makes it claim every statement the merged
registry certifies (the edits of `checker/test/claim_registry.py`), then forges one parameter
that `Sierra.implFor` takes from the artifact under check (`ImplCtx`,
`checker/HairyCairoChecker/SierraCasm/Sierra.lean:216-276`). The registry's builder, run with
the forged parameter, reproduces the forged bytes, so every glue and instance check passes.

| Recipe | Forged | hc-check | D-EXEC |
|---|---|---|---|
| `f-gas/loop_sum.withdraw-gas-undercharge` | `withdraw_gas` charges 1, not 1840 (hint and both immediates) | **accepted** | same (D-EXEC ignores gas) |
| `f-gas/loop_sum.withdraw-gas-overcharge` | `withdraw_gas` charges 2^100 | **accepted** | **changed** (status: out-of-gas panic) |
| `f-gas/loop_sum.redeposit-gas-mint` | `redeposit_gas` refunds 2540 + 10^9 (certificate reference and the store_temp immediate) | **accepted** | same (D-EXEC ignores gas) |
| `f-frame/generics_traits.local-slot-1` | the local moves from `[fp + 0]` to `[fp + 1]`, outside the one cell `finalize_locals` reserves | **accepted** | **changed** (vm-error) |

## B. The 18 execution-confirmed accepted forgeries do not become rejected by claiming

M1-status §5 says each of the 18 "becomes claimed, and must then be rejected, once the producers
claim the newly certified libfuncs". Replaying the 17 replayable ones (all but
`bitwise_ops.truncate-body`, a `remove-instruction` edit) against registry-claimed
certificates: **16 are still accepted**, because their statements (`withdraw_gas` cost-table
forms, `withdraw_gas_all`, `downcast`, `bounded_int_constrain`, `u*_safe_divmod`, `array_new`,
`ec_state_init`, `u128_mul_guarantee_verify`, `i64_overflowing_sub_impl`, ...) are not in the
registry. Only `recursion_fib.swap-hint-kind` becomes claimed and rejected.

Update (`m1c/lean`): `array_new` is certified and claimed by `checker/test/claim_registry.py`, so
`panic_path.swap-hint-kind` is rejected too. `u8/u16/u32/u64_safe_divmod` are certified and
claimed as well, so `u16_math.drop-hint-assert` and `u16_math.swap-hint-kind` are rejected; 13 stay
accepted, and `run.py` pins those 13.

The [Round 5 checkpoint](../../../docs/milestones/BREADTH-status.md) adds a second
replay with `hc-oracle cert --claims registry`. Across 76 programs the VM-error
subset contains 43 recipes. This Python replay supports 41 of them. The two
`truncate-body` cases run in the full Rust replay. The older Python table accepts
36 cases, including 15 from the new programs. The current registry rejects the
two downcast cases in `conversions` and `sha256_words`, leaving 34 accepted.
The 100-program suite adds structural checks for unproved statements and
checks the constant part of builtin-priced withdrawals against the verifier's
metadata. Section B now requires all 149 unclaimed mutations to fail on both
claim tables with `--meta`. It requires the 75 corresponding genuine programs
to pass. The replay includes instruction removals and checks the rebased
CASM digest against the Rust mutation. This covers these operators on these
programs. Unproved statements remain outside the refinement theorem.

## C. `CheckSound` is vacuous for complete certificates without `entry_pc`

`check` requires the entry table only for complete *call-free* certificates
(`Kernel.lean:181-184`). `review/call-ap-change-complete` is complete, has calls, gives no
`entry_pc`, and is accepted. `CheckSound` (`Kernel.lean:369`) quantifies over
`(f, some e) ∈ p.funcs.zip cert.entries`, which is empty for it: once proved, the theorem would
say nothing about such a certificate.

## D. The differential gate has no coverage floor

With `--rust` a stub that exits 3 on every program, `hc-conform differential` exits 0
(rust = oracle 0 pass / 49 unsupported; rust = haskell 42 pending). Since `b0a4f0d`, nothing
fails if the Rust port regresses from 8 programs to 0.

## E. hc-opt emits Sierra that upstream's Sierra->CASM rejects

`hc-opt --loop stores --range on --allow-metered` over the 49 corpus programs rewrites 22; on
5 of them (`byte_array`, `loop_break`, `mutual_recursion`, `nested_arrays`, `u16_math`)
`hc-oracle casm` rejects the output ("Inconsistent references annotations" or "Unknown ap
change"). hc-opt reports success and writes a certificate for each.

## F. Gas behaviour of the o1 arm (needs `O1_RUN`)

- With a small gas budget, the o1 arm panics out of gas where upstream's build of the same
  program succeeds: fib n=3 with 9600 gas, div12289 n=2 with 18500, felt_loop n=0 with 4600.
- The `gas-bounded-excess` relation each o1 certificate claims (at most `k` extra `store_temp`s,
  100 gas each, per loop entry) is false on 4 of 7 workloads: fib (claimed k=5, measured excess
  600 at n=0), recurrence (k=4, 500 at n=1), u128_checked (k=4, 500 at n=0), div12289 (k=5,
  600 at n=1). The 100-gas price of a `store_temp` is inferred from felt_loop, pedersen_chain
  and poseidon_chain, where the measured excess is exactly 100k.

These results need human review before anyone relies on them. Starknet readings (whether an
under-charging or minting `withdraw_gas`/`redeposit_gas` matters on-chain, and how the sequencer
treats out-of-gas behaviour) are NEEDS-VERIFICATION.
