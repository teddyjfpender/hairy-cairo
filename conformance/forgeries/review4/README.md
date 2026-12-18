# Review 4 counterexamples (adversarial review of the r4 integration, `main` 1a3aeb2)

Branch `review/r4`, merged into `main`. `run.py` reproduces every finding below and counts what
still stands; it exits 1 while anything does (about 20 minutes, not in the gate).

**Status after the fixes** (`docs/milestones/O2-status.md`, "Review 4 findings"): 1 to 6 fixed
(4 by making O2-RANGE opt-in, `hc-o2 --range`), 7 documented, 8 to 10 open. `regress.py` replays
the fixed counterexamples in their fast form and is part of `make conform` (findings 1, 4, 5, 6 and
the static half of D always; D's re-measurement when `C0_PYTHON` is set). Since the fixes, `run.py`'s
B and C configurations run hc-o2 without O2-RANGE unless a configuration passes `--range`.

Run it after `make rs hs lean runners`:

```
python3 -I conformance/forgeries/review4/run.py --only ABC
C0_PYTHON=<cairo-lang 0.14.0.1 venv python> python3 -I conformance/forgeries/review4/run.py
```

| file | what it does |
|---|---|
| `complete_mutants.py` | (A) single-word CASM mutants (+-1 and flipped bits 0, 16, 32, 48, 55, 60) and hint mutants of the 13 `complete` corpus programs. Each mutant is checked with the oracle registry certificate and upstream gas metadata. |
| `o2shapes.py`, `o2shapes/*.cairo` | (B) hand-written loop shapes through O1 and then hc-o2 in four configurations (`o2`, `o2_checked`, `--no-inline`, `--no-mid-copies`). Each output is compared with upstream and checked with `hc-check casm-o2`. |
| `o2mutate.py` | (C) single-field mutants of every instruction of the `o2_checked` output on the 7 bench/o2 workloads. Every mutant goes to casm-o2; an accepted mutant is then run on upstream's VM (D-EXEC). |
| `cairo0/` | (D) stronger Cairo 0 baselines: `u128_checked` with the kernel inlined by hand, and `*_noser` variants with no `serialize_word`. |

Measured on macOS aarch64, 2026-12-18, review worktree at 1a3aeb2 plus this directory. The numbers
below come from the runs listed with each finding.

## Findings

1. **HIGH: the full O2 miscompiles the simplest "counter into a callee" loop.**
   `o2shapes/b12_u128_kernel_one.cairo` is `for i in 0..n { a = kernel(a, i) }`, where `kernel` is
   an `#[inline(never)]` u128 function. hc-o2 gives the wrong value for every n >= 1. For example,
   at n=1 upstream returns 3 and O2 returns 4; at n=40 upstream returns 441588962 and O2 returns
   530377058. The inlined callee reads the counter after it has been incremented.
   `a22_u128_mixed.cairo`, which has the shape of the u128_checked bench workload with a tuple
   return, also miscompiles at every n >= 1. Both need O2-INLINE and O2-COPY together; each of
   `--no-inline` and `--no-mid-copies` alone fixes them. casm-o2 rejects both.
   - Neither case can be pinned in `hc-opt-test`: its interpreter completes 0 of 41 and 1 of 41 runs.
   - In the integration fuzz run, 4 of 800 programs miscompiled. Here, 2 of the 35 hand-written
     shapes did, and both are bench-like.

2. **HIGH (honesty of the parity table): the u128_checked baseline is not the strongest.**
   O2 inlines the kernel, but the Cairo 0 reference keeps a call on every iteration.
   `cairo0/u128_checked_inline.cairo` gives the same output (8955525376095528800) with the same
   1800 range checks in **6619 steps**, against 10520 for the committed baseline. The O2 ratio
   becomes 9623 / 6619 = **1.454**, not 0.915. Correcting this baseline alone moves the geomean
   from 1.0383 to **1.1093** and parity from 6/7 to 5/7.

3. **MEDIUM (honesty of the parity table): the Cairo 0 step counts include output I/O.**
   - Every Cairo 0 `main` calls `serialize_word`. That costs 5 steps (measured) which the modern
     arm does not pay, because `o2-run` excludes the runner's header and footer.
   - Without it: fib 3012 against O2's 3017, recurrence 2831 against 2835, felt_loop 4011 against
     4013, pedersen 463 against 465, poseidon 529 against 530.
   - With findings 2 and 3 together, the geomean is **1.1136**. That is 1/7 at parity under
     run.py's rounding (felt_loop at 1.0005), and 0/7 strictly.
   - Gas mode is not a problem: both arms run unmetered. Runtime inputs are not a problem either:
     `n` is opaque to both.

4. **MEDIUM: O2-RANGE changes behaviour on inputs outside the declared type.**
   `a02_range_u32_badarg.cairo` declares `main(n: u32)`.
   - With the raw input n = P - 1, upstream returns `success [0]` in 24 steps.
   - Every configuration with RANGE on (`o2`, `--no-inline`, `--no-mid-copies`) runs past the
     20 s and 60 s timeouts. One `o2-run` reached 21 GB RSS.
   - `o2_checked` agrees with upstream.
   - The bench harness passes raw felts (`--arg`), so the assumption is not enforced where the
     numbers are taken. Whether Starknet entry-point Serde guarantees it is NEEDS-VERIFICATION.

5. **MEDIUM: casm-o2 accepts CASM that cannot be assembled, and its lift ignores `ap++` there.**
   - casm-o2 checks the `o2-casm/v0` JSON IR, never bytecode words. `explore`
     (`checker/HairyCairoChecker/Opt/Exec.lean:349` `.call`, `:374` `.addAp`) drops `inc_ap`.
     `apChange` (`:275`) counts it for `addAp`, so the two disagree.
   - 25 of the 3945 C mutants have `inc_ap: true` on a `call` or an `ap +=`. casm-o2 accepted all
     25, and the runner's assembler panics on every one: "A call instruction cannot have an
     ap++", "assertion failed: !self.inc_ap".
   - No accepted mutant that can be encoded changed a result. Totals: 1109 accepted, 25 changed.
   - The link from IR to executed words (upstream's assembler) is trusted, but LIFT-1..6 does not
     list it.

6. **MEDIUM: casm-o2 exhausts memory on a small u64 loop.** For `b09_u64_counter_cmp` (a
   66-instruction loop function), `hc-check casm-o2 o1.casm.json o2_checked.casm.json
   o2_checked.cert.json` ran alone and was killed with no verdict after 118.87 s, at a maximum
   RSS of 49015111680 bytes (`/usr/bin/time -l`). This is a verifier denial of service and an
   incompleteness. It is not unsound. The likely cause is path explosion in `explore`: every
   symbolic `jnz` doubles the paths, and there is no memo or path bound short of fuel 100000.

7. **LOW (the statement is weaker than the status docs say): `check_sound` on the 13 complete
   programs says nothing about array contents.**
   - 11 of the 13 contain `array_append` (panic data). `Sierra.arrayAppend` relates only the
     pointers, so for `panic_path` the theorem does not cover the panic message.
   - The CASM is still pinned byte for byte: 17393 word and hint mutants were all rejected (A).
     Inserting a code prefix and reordering function blocks are rejected with
     OBL-GLUE-INSTANCE. So no accepted miscompile was found.
   - M1-status lists "complete ... check_sound applies" without this caveat.

8. **LOW: casm-o2 cannot accept any function that has a jump table, even an unchanged one.**
   Functions with an `enum_match` over 3 or more variants (`b04_enum_state`) are rejected with
   "absolute or indirect control flow" from `normFn`, in every configuration.

9. **LOW: O1 emits Sierra that upstream rejects.** `b02_cond_update` fails with "#116:
   Inconsistent references annotations: Variable [2] expression mismatch". It is loud, the same
   class as the fuzzer's `O1-BUG-unlowerable`.

Not found: no complete certificate accepted a miscompile (A). Layout forgeries were rejected. No
CHECKER-UNSOUND row appeared in B: 0 `o2_checked` miscompiles in 35 shapes. Gas metadata is
SHA-256-bound in both CLI modes, and certificates that name their own metadata are rejected. The
amounts are still upstream's and no validator recomputes them.

Full run (`C0_PYTHON=... python3 -I conformance/forgeries/review4/run.py`): exit 1, real 20:31.63,
"review4: 34 counterexample(s) standing". A: 0 of 17393 accepted. B: 3 standing (a02, a22, b12).
C: 25 standing, all of them `inc_ap`. D: 6 standing.
