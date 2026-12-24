# 00 Overview

## The shape of the system

```
                    ┌────────────── produce (untrusted) ──────────────┐
 Cairo ─front─▶ Core ─lower─▶ LIR ─gen─▶ Sierra ─compile─▶ CASM-IR ─encode─▶ CASM bytes
                                 │            │                 │
                                 ▼            ▼                 ▼
                             cert(LIR→S)  (Sierra is      cert(S→CASM)
                                           upstream fmt)
                                 └──────────── check (trusted) ──┘
                                       hc-check  (Lean, checker/)
                                            │ uses
                                            ▼
                                   HairyCairoSpec (Lean, spec/)
```

- **Producers** (`hs/`, `rs/`) are large, fast-moving and untrusted. They emit the
  program and a certificate.
- **The checker** (`checker/`, executable `hc-check`) is small, slow-moving and
  trusted. It reads the source program, the target program and the certificate, and
  answers accept or reject with a reason.
- **The spec** (`spec/`) defines what the programs mean. The checker's soundness theorem
  is stated in terms of it.
- **The oracle** (`rs/hc-oracle`, wrapping cairo-lang 2.22.0) is the reference for
  fidelity: "do we produce what upstream produces?". It is not part of the trusted base
  for soundness; it is the yardstick for compatibility.

## Who checks what

| Property | Checked by | Strength |
|----------|------------|----------|
| CASM refines Sierra (results, panics, gas bound, builtin pointers) | `hc-check` + Lean proof of checker soundness | Proof |
| Every hint output constrained | `hc-check` (per-libfunc lemma + glue rule) | Proof |
| CASM bytes decode to the CASM-IR in the certificate | `hc-check` | Proof (decoder is in spec) |
| LIR refines to Sierra (from M4) | `hc-check` | Proof |
| Our output equals upstream output | `rs/hc-conform` against the oracle | Test (corpus) |
| Haskell output equals Rust output | `rs/hc-conform` | Test (corpus + generated programs) |
| Front end agrees with upstream front end | `rs/hc-conform` on Sierra semantics (execution) | Test |
| Cost metrics are honest | `rs/hc-bench` with provenance; reruns in CI | Reproduction |

## Milestone view

M0 scaffold → M1 certified Sierra→CASM for a libfunc subset, byte-identical to upstream
→ M2 all libfuncs + forgeries in CI → M3 cost-driven optimiser with lower bounds → M4
certified LIR→Sierra → M5 own front end with Core lint → M6 Rust production parity.
Details and exit criteria in [13-roadmap](13-roadmap.md).

## Why Sierra→CASM first

1. It is where proving cost is decided: every CASM step and builtin use becomes trace
   cells in the prover.
2. Its source language (Sierra) already has a precise, typed, upstream-defined format
   (`cairo-lang-sierra/src/program.rs`) and a finite library of 287 generic libfuncs (see
   [01-compat](01-compat.md)). That makes a Lean semantics tractable.
3. It is the stage where a soundness bug lets a prover lie: an unconstrained hint here is
   directly exploitable in any proof of the program.
4. Upstream implements it in one crate with one module per libfunc family (41 non-test
   `.rs` files under `invocations/`, counting the three `mod.rs` files), which maps cleanly onto our per-libfunc directories.
