# 0007 Certify Sierra→CASM first, front end last

- Status: Accepted
- Date: 2026-12-17

## Context

Sierra has a precise upstream format and a finite libfunc library (287 generic ids in
2.19.6). Sierra→CASM is where proving cost and hint soundness are decided. Cairo's
surface language has no formal semantics.

## Decision

Milestone order M1 Sierra→CASM (subset) → M2 (all libfuncs) → M3 optimiser → M4
LIR→Sierra → M5 front end → M6 Rust production parity. The front end is
differential-tested, not certified, until a Cairo semantics exists.

## Consequences

- Early value lands off-chain (stwo-cairo, bootloader programs), since on-chain CASM
  comes from the sequencer's compiler (NEEDS-VERIFICATION, 01-compat §1.2).
- On-chain cost improvements wait for M4.
