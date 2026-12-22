# 0032 Check the dictionary squash subroutine

- Status: Accepted
- Date: 2026-12-18

## Context

The dictionary finalizer contains internal calls, an access loop and
recursion over keys. The upstream signature gives it an unknown AP
change. A fixed number of steps or fixed AP delta would be incorrect.
The input types carry no proof that every previous value was read from
a consistent dictionary. The hints propose the order, gaps and loop
termination, so their assertions cannot supply that proof.

## Decision

Keep the fixed-branch theorem intact. Add a dynamic theorem whose
accounting relation must hold of the actual step count and AP growth
and whose successor can keep only references independent of AP. This
theorem uses the existing bound on the AP of every reachable state.
Internal CALL instructions constrain the two saved frame cells. RET
uses those cells to return to the caller. The local induction measure
is the number of remaining VM steps, including recursive calls.

Specialize the four input pushes to the actual arguments. The remaining
180 words are assembled from assertions, jumps, calls and returns. The
proof checks the word offset and legality of each piece. An input with
a nonzero buffer offset consumes an extra immediate word. Relative
control transfers inside the subroutine continue to target the same
blocks.

## Evidence

The local result in Refine.Libfuncs.Squash supplies the arena records,
the sequence of groups, the register effects and the refund equation.
Each group starts with zero, carries the latest value through all
repeated accesses and puts that value in the third output cell. The
comparison proof derives the exact arc equations, including the two
possible costs for the large-key path. The number of input records is
the sum of the number of output records and the number of repetitions.
Cancellation in the Cairo field fixes the refund at 4,050 per repetition.

The empty invocation uses 43 steps and 37 AP cells. A final group with
r repetitions adds 20 + 9r steps and 13 + 7r AP cells. A preceding
group adds 31, 44 or 46 steps plus 9r, and 22 or 35 AP cells plus
7r, depending on the comparison. All these counts follow from the
taken instruction paths.

The map theorem `dict_squash_correct` takes the actual Sierra result
and a `Conditions` record. Range checks bound the two short arcs
between adjacent keys. Their sum and product determine them up to
permutation, which gives strict order even when keys exceed 128 bits.
Within each group the checked gaps yield strictly increasing input
indices. Distinct keys cannot refer to the same heap position. The
indices form a permutation of the complete input interval by their
bounds, distinctness and count. Swapping adjacent updates to different
keys preserves all previous values. This recovers chronological replay
and the final map, including keys whose last update wrote zero.
The theorem `contract_at` supplies the history prefixes for any entry
position in the checked interval.

The registry gate covers both corpus clients and a direct Sierra
program that keeps nonzero arena and input offsets. It compares the
three certificates, the CASM words and instructions and the proof
scopes. Rejection tests alter the pushed pointers, arena indexing,
counter arithmetic, recursive calls, access order, comparison arcs,
refund, hints, output references and AP claim.

## Limits

The field equations alone leave pointer relocation, range checks and
the correspondence of the arena to the registered dictionary segment
as separate obligations. The map theorem assumes 64-bit starting
addresses and arena metadata, a 128-bit input wallet, the info slot whose
index the squash stored, and range checks over the returned interval. A
slot is not identified by its end alone: empty segments right after a
dictionary also end there (`Squash.Registered`, `Squash.Alone`). The checker reports `external_squash`. The local protocol proof accounts for the
actual path. It supplies no assumption of correct hint execution,
allocation freshness or a successful run.
