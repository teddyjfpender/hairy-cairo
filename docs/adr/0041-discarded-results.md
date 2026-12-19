# 0041 Preserve deferred arithmetic proofs across both result drops

Accepted on 18 December 2026.

## Context

A division may be present solely for a check that can panic. In the
pinned Provable Games Beast Mode class starting with digest `bbae1f832a29`,
statement 21661 divides two 256-bit integers. The next two statements
discard the quotient and the remainder. A subsequent verifier consumes
the original range-check pointer and multiplication guarantee.

## Decision

Extend [0036](0036-singleton-matches.md) and
[0040](0040-product-verifier-calls.md). A producer can now certify
two adjacent drops of distinct ordinary results. Remove each dropped
name from the eligible set. Exclude the range-check pointer and all
outstanding guarantee tokens. Require a certified implementation for
every drop, even under a partial claim. The verifier must still
consume the required guarantee tokens in the accepted order.

The [continuation proof](../../spec/HairyCairoSpec/Refine/Chain.lean)
shows that an eligible drop preserves the pending values. The
[checker](../../checker/HairyCairoChecker/SierraCasm/Guarantees.lean)
applies that lemma once per verified drop.

## Evidence

The regression suite exercises multiplication, 256-bit division and
512-by-256-bit division in both implementations. It rejects missing
drop claims, duplicate consumption, discarded tokens and range-check
pointers. The Beast Mode class has a [complete receipt](../../bench/ecosystem/receipts.jsonl).
