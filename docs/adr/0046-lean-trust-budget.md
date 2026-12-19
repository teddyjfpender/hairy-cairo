# 0046. Review the Lean source budget and measure checker scaling

- Status: Proposed
- Date: 2026-12-18

## Context

[REQ-SND-6](../../REQUIREMENTS.md) asks for a reproducible count of the
trusted Lean packages. The source count includes definitions, proofs and
test interpreters in those packages. It measures the size of the review
surface. It cannot establish soundness, the absence of bugs or the amount
of code executed by a particular verifier command.

The integration tree measured on 18 December 2026 contained **41,862
physical lines in 226 included files**. Its 60 per-libfunc implementation
proof modules added 11,325 lines, for 53,187 lines across 286 files in
total. This is the initial reading used to set the threshold. A release
snapshot records the source tree after any subsequent edits.

## Decision

Set the REQ-SND-6 target at **50,000 physical lines**. This allows 8,138
additional lines over the first measurement, about 19%. Require review
when the inventory changes. If the total crosses the limit, first look
for ways to share definitions or move genuinely independent tools outside
the checker packages. Raising the target or widening the exclusion needs
a new decision. The size test and the axiom audit have separate purposes.

The [inventory](../../tools/trusted-sources.txt) lists every module by
directory and file stem. [The tool](../../tools/check_trusted_base.py)
checks it against all Lean sources under `spec/` and `checker/`, including
the roots and `checker/Main.lean`. It skips generated Lake build directories.
Count a physical line for each LF and one for a final unterminated line.
Include comments, documentation, whitespace and imports. Report source
bytes as well. Include the Sierra libfunc relations, shared refinement
machinery, registry, optimizers, CLI, gas solver and verification examples.

Exclude only the explicitly listed modules directly under
`spec/HairyCairoSpec/Refine/Libfuncs/` from the threshold comparison.
These files prove individual implementation families. They also contain
executable lowering definitions, so publish their size and the inclusive
total beside the narrower count. The exclusion never exempts a module
from the axiom audit. Lean, Std, the runtime, Lake, the C toolchain, the
platform and verifier-supplied tables enter the trust analysis separately.

Use the first command in normal checks. Keep the snapshot made with
`--record` for release review and reproduce it with `--compare`.

```sh
python3 -I tools/check_trusted_base.py
python3 -I tools/check_trusted_base.py --record build/trusted-base.json
python3 -I tools/check_trusted_base.py --compare build/trusted-base.json
make audit-axioms
make test-lean
make check
```

## Verification boundary

A partial certificate assumes the unchecked sites and gets no whole-program
receipt. A complete `hc-check/sierra-casm/v1` receipt means kernel acceptance
for the selected lowering relation. It leaves the execution premises and
the possibility of `IllTyped` in
[check_sound](../../checker/HairyCairoChecker/SierraCasm/Kernel.lean).
The stronger [check_sound_typed](../../checker/HairyCairoChecker/SierraCasm/Closed.lean)
also requires a preservation invariant and a proof that the actual entry
values satisfy it. [ADR 0050](0050-independent-assurance.md) adds a
separate typed command for the fragment with automatic evidence.
The ordinary complete command retains the original conclusion.

Review the [parser, runtime and pricing authorities](../spec/02-trust-base.md)
separately. A receipt lists counted proof scopes derived from the checked
implementations. [Policy probes](../../tools/check_lean_policy.py) replay a
complete metered example for each named external scope, then require
`hc --require-complete --reject-external` to refuse the same input before
publication. This filter still leaves the shared assumptions in place.

## Scaling experiment

For each pinned profile use its own oracle, with the matching corpus
already materialized. The checker executable and Lean libraries must come
from the same clean build.

```sh
python3 -I tools/check_lean_policy.py "$ORACLE" "$HC" "$HC_HS" "$CHECKER" --report build/policy.json
python3 -I tools/check_checker_scale.py "$ORACLE" "$CHECKER" --report build/checker-scale.json
```

The [benchmark](../../tools/check_checker_scale.py) generates complete
registry certificates for the full pinned inventory before selecting
maxima. It times all ties by statement count, Sierra bytes, combined
Sierra and CASM bytes, certificate bytes and combined program plus
certificate bytes. The denominator for REQ-PERF-5 is the sum of the
Sierra, CASM and certificate file sizes. Metadata and verifier cost bytes
are recorded separately.

Four deterministic families double the input parameter four times.
Repeated arithmetic reuses two declarations and one live value.
Distinct arithmetic grows the declaration table at the same statement
rate. A chain places callers before callees to stress AP resolution.
Independent functions with two local slots each exercise frame checks
under increasing function counts. Neither program names nor expected
timings select a faster checker path.

The glue checker indexes declarations with the same first-match lookup
as the program lists. It defers reading code windows to implementations
that need them. A function blocked on a callee's AP change waits for
that callee to resolve. Cycles establish no new AP facts. Frame checks
index local allocations by statement and restore their original ordering
within each body before reporting errors. The
[disjointness theorem](../../checker/HairyCairoChecker/SierraCasm/Glue.lean)
`slotsDescending_disjoint` justifies skipping pairwise overlap tests
when every local ends below the previous slot's start. Other orders keep
the full pairwise test. Untimed controls in the phase probe exercise
both orders, interval overlap including a zero-width slot, missing
allocation evidence, diagnostic order, call chains and recursion.

Run one warmup and three measured passes in alternating size order.
Each fresh native process must issue the same complete, priced receipt.
Record wall time, child CPU and peak resident bytes from that child via
`wait4`. Linux reports KiB, macOS reports bytes. The separate
[Lean phase probe](../../tools/checker_phases.lean) runs under
`lake env lean --run`. It times the actual library operations for
read/decode, Sierra hashing, wallet solving, `checkGlue`, entry and
call-free checks, and `kernelC`. It derives the wallet from supplied
prices, checks the statement total, and compares scopes against the
CLI evidence. The native CLI
also compares metadata and produces byte hashes. Consequently the
phase timings describe the interpreter and cannot be added up to
predict a native wall time.

Flag a phase for investigation when its log-log slope over the five
medians exceeds 1.20 or its final median cost per input byte exceeds
1.5 times the first. These are empirical review thresholds, sensitive to
machine load and sample range. The optional `--require-linear` gate
returns failure after saving the measurements if any glue family
crosses a threshold. Keep the raw timings, peaks and all flagged phases.
Quick runs are diagnostic. Passing these checks gives evidence about
the measured families only. A general asymptotic bound would also need
to account for live environment width, declaration lookup, AP propagation,
graph shape and input integer sizes.
