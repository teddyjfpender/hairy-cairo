# 0034 Check word guarantees returned to BLAKE callers

- Status: Accepted
- Date: 2026-12-18

## Context

A split into four guarantee words checks three field equations. They
do not identify four natural numbers on their own. For example, zero
has a representation with low coefficient 2^32 and next coefficient
−1 in the field. The Lean theorem standalone_counterexample constructs
this witness and proves that it violates the canonical relation.

The usual four adjacent verifiers close the gap immediately. The
blake_guarantees example instead exports four groups in a single box.
Its caller supplies that box to a BLAKE instruction, which reads exactly
sixteen 32-bit cells. A call to the packing helper as a standalone
entry can have no such consumer within that execution.

## Decision

Keep the original in-frame theorem. Add an interprocedural check in the
complete kernel only. All three producers withhold the exported claims
if any statement is unclaimed or any of the following checks fail.

1. Each group of four distinct token variables survives until a
   sixteen-element constructor and occupies a contiguous group in
   little-endian order. Only unrelated duplications and splits may
   intervene. The four aligned positions are checked separately.
2. The aggregate is stored locally, boxed at width sixteen, put on
   the stack and returned as the sole value. The proof follows the
   actual values and pointer through every binding.
3. Mark functions containing exports. An edge into a marked region
   must already be marked or be an actual call. Check this property
   for every branch and every caller's resumption, including unreachable
   edges. No assertion of control-flow structure comes from a certificate.
4. At least one call to each exporting function must exist. At every
   call into a marked frame the single result is consumed as the
   message operand of a guarantee compression or finalization. Preparing
   the state and counter is allowed while the pointer stays live. This
   first version examines at most eight statements at the receiver
   and six intervening statements at the sender.

## Theorems

The ordinary check_sound theorem uses strictMeaning. It continues to
discharge all in-frame checks, including checks before an ill-typed
operation, and preserves the field equations on exported tokens.
Boxed.Transfer.output derives the exact content of each exported group
from a successful return. Boxed.Consumer.checked gets the bounds from the
actual BLAKE relation over the same heap. Boxed.Links.settle combines these
facts by induction over the call tree.

After a successful return, check_caller establishes arithmeticMeaning at
ordinary entries. This includes the unique decomposition at each split
inside every successfully returning helper. Invoking a marked helper
directly requires a check of its returned block to obtain that stronger
relation. The theorem check_settles makes that premise explicit. The
additional receipt scope external_boxed_guarantee counts all groups to
which it could apply. It is included even if the intended entry is an
ordinary caller. No canonical arithmetic claim is made for exported
cells on an ill-typed path that never reaches its consumer.

## Tests

Alongside the original program, the gate accepts an additional store
of the byte counter. It checks agreement of the three producers and
kernel refusal of forced complete certificates when a word pair is
swapped in any group, the helper is the only entry, a third caller
returns the box unused, or the two messages are live across each
other's calls. The gate also changes all sixteen local stores, every
split radix, hint and returned word, and removes each required part of
the packing and consuming sequence from partial claims.
