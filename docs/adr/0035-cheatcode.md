# 0035. Bind a Starknet test host request and response pointers

**Accepted**

## Context

The host executes a test-only cheatcode, such as setting the caller address.
The Cairo instruction reserves two response cells. Verifying that allocation
alone would accept a different selector or a different input buffer.

## Decision

Require one immediate selector and a pair of dereferenced input pointers.
Reconstruct the single Starknet hint at the invocation PC, including the
selector, both inputs and both AP-relative destinations. Check that the
instruction advances AP by two and returns precisely those cells as a span.
The [refinement](../../spec/HairyCairoSpec/Refine/Libfuncs/Cheatcode.lean)
relates the request and reply at the actual entry AP. The handler theorem
requires a transcript supplied by the test host.

The receipt exposes this dependency as `external_cheatcode`. A complete
lowering with this dependency fails `--reject-external`. No VM instruction
proves the host's side effects, reply contents, freshness or span validity.
The rule provides no authority to run a cheatcode on chain.

## Checks

All three producers must name the same implementation and theorem.
The scope tests change selectors, the four endpoints, the response
references and the AP increment. The checker must refuse each change.
