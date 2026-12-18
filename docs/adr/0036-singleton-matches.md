# 0036 Check singleton matches, positive casts and discarded product limbs

- Status: Accepted
- Date: 2026-12-18

## Context

A generic libfunc can have several code shapes. A proof for a two-way
match cannot justify a singleton match. A proof for a cast from zero
does not preserve a positive lower bound. The product verifier may
follow a drop of one ordinary result. These shapes occur in independently
compiled contract Sierra.

## Decision

Use the same registry rules in the three producers. The checker derives
the rules independently from the Sierra declarations and source order.
The historical baseline and the certificate format remain unchanged.

* For an enum or snapshot with one variant, the typed input has a zero
  selector followed by the declared payload. The proof checks the exact
  width, removes the first cell and forwards the remaining references
  unchanged. There is one fallthrough and no instruction. A separate
  theorem proves that matching after initialization recovers the payload.
* For a cast from [L,F) to [L,T), require 0 < L < T < F ≤ 2^128.
  The input precondition gives the common lower bound. The existing
  checked upper comparison supplies both exits, including the rejection
  at T, with one range-check cell. The new determinism proof establishes
  that successful execution forces the same result for every hint.
* For a two-limb multiplication, allow one immediate drop of either
  ordinary result. Require both the drop and verification of the exact
  outstanding token to be claimed. The existing continuation proof
  establishes that the drop preserves the token and the verifier
  enforces the original product equation. Neither use of the result
  before verification nor a later unrelated verifier meets this rule.

## Evidence

The proof scope gate assembles direct examples for both match variants,
the positive cast and each dropped limb. It compares the three producers,
requires complete metered kernel acceptance and mutates the returned
references, comparison, hint, verification sequence and product token.
The delayed-consumer test continues to reject intervening uses.
