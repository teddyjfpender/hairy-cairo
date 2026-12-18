# 0031. Replace repeated adjacent sweeps with merge sort

**Proposed**

## Context

A common sort on immutable Cairo arrays carries the largest value seen so
far. Each comparison appends the smaller value to a fresh output array.
The final carry goes at the end. Each pass that saw a strict inversion
repeats the whole traversal. On some inputs this constructs a quadratic
number of cells and uses as many range checks. Saving one instruction per
comparison leaves that cost in place.

## Decision

Recognize the sorting function independently of its callers. Check the
empty, less-than and greater-or-equal cases of the inner traversal.
Check how the outer loop seeds it, consumes the carry and uses the swap
flag. Require a nonempty unsigned input on the fast path. Transfer an
empty input to the original function so its panic data is preserved.
Never infer a distribution from the values in a benchmark. In particular,
the candidate must preserve the entire array, with all duplicates.

The [list specification](../../spec/HairyCairoSpec/Opt/Sort.lean) models a
returning sequence of passes. A flagged pass decreases the inversion count.
This gives termination for every finite nonempty list. Each pass preserves
the input multiset. A pass with a clear flag is sorted. Uniqueness of a
sorted permutation establishes equality with merge sort.

## Consequences

The algorithm changes allocation order, range check usage and stack depth.
Restrict it to unmetered, typed inputs and callers of a recursive function
with unknown allocation pointer change. Each successful return must carry
a fresh output segment. Preserve the entry, exit and panic conventions.
Already sorted data can benefit from the early exit in the source algorithm.
Measure it separately alongside reverse order and duplicate-heavy inputs.

The list proof does not cover Sierra recognition, CASM emission, the VM
calling convention or external contracts. These need independent validation
and must remain visible as trust assumptions.
