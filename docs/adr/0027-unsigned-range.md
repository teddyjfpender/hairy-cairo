# 0027 Specialize a zero-based unsigned range at a pure loop entry

Accepted on 18 December 2026.

## Context

An unmetered `for` loop over `0..n` can retain a comparison hint and a
range-check write even after its body is converted to binary powering.
For a typed unsigned endpoint of at most 128 bits, the interval already
satisfies the success condition. Removing this comparison is valid only
when the changed cursor is invisible to the rest of the computation.

## Decision

The optional `zero_range` record in `hc-cert/casm-power/v1` must be paired
with a verified power rewrite of the only other function. The
[checker](../../checker/HairyCairoChecker/Opt/ZeroRange.lean) validates the
Sierra entry and return layouts. The entry takes a RangeCheck pointer,
zero or more field arguments and a final u8, u16, u32, u64 or u128.
The pure callee takes an IntRange of the same unsigned type and field
values, returning the same layout. Its prologue, loop, branches, local
frame and returns are covered by the ordinary power check.

The checker matches both comparison arms, hint operands, the two cursor
advances, the saved cursor and the caller's field projection. It accepts
initial values only from field parameters or literals. The only call lands
at the next function in both layouts. The replacement pushes the two
endpoints directly, forwards the same arguments and returns the original
cursor and the same field projection. There is no internal user of the
final cursor. The VM reports the changed builtin count separately.

## Evidence and limits

[ZeroRange.lean](../../spec/HairyCairoSpec/Opt/ZeroRange.lean) proves the
Sierra interval constructor selects the success branch and shows that
every witness satisfying the original range checks yields the same
arguments to a pure callee. The negative case would require a range-check
cell for the endpoint plus 2¹²⁸. That sum is at least 2¹²⁸ and is below
the field prime. The proof covers zero as well as the upper endpoint.

The entry arguments must satisfy the declared unsigned type. The rewrite
cannot be used to validate arbitrary field encodings of unsigned integers.
It assumes an unmetered public result that excludes the final builtin
cursor and retains the executable lift and return ABI assumptions of
[ADR 0014](0014-affine-power.md). It makes no claim about Cairo source
typing or an on-chain fee schedule. The original power certificate without
the new record continues to replay.

`tools/check_power.py` compares execution with upstream and independent
recurrences, including unsigned maxima and caller-provided seeds. Mutations
cover the comparison, call, cursor, return, type declarations and paired
witnesses.
