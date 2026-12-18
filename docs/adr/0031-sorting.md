# 0031. Replace repeated adjacent sweeps with merge sort

**Accepted**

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

## Executable check

The [recognizer](../../checker/HairyCairoChecker/Opt/Fold/Sort.lean)
follows live variables through both branches of the unsigned subtraction.
It checks the empty traversal, allocation, bounds of the slice, final
append and recursive continuation. It identifies the element type from
Sierra. Both front ends are covered. No code outside the routine needs
to generate a particular kind of input.

The [template](../../checker/HairyCairoChecker/Opt/Fold/Merge.lean)
first copies an ordered prefix. An inversion enters merge sort on the
original input. Singleton slices inside recursion stay private to the
parent merge. The split requires a range-checked quotient, a bit and
reconstruction of the length. Comparison branches constrain the unsigned
difference or its complement by a range check. The checker compares all
instructions, hints, function entries and redirected calls. Old code is
retained for the empty input, including its panic path.

[Tests](../../tools/check_sort.py) replace the generator and the observer
with runtime arguments and an entire array returned as a tuple. The pinned
VM and Python sorting must agree on all values for each of the five widths.
Separate bundle tests check both compiler paths including the panic on
empty input. Altered branches, hints and near-miss source programs must
be rejected.

## Consequences

The algorithm changes allocation order, range check usage and stack depth.
Restrict it to unmetered, typed inputs and callers of a recursive function
with unknown allocation pointer change. Each successful return must carry
a fresh output segment. Preserve the entry, exit and panic conventions.
Already sorted inputs take the linear path. Reverse order and duplicate-heavy
inputs are checked separately. A partially written prefix may be discarded,
and the replacement increases bytecode size.

The list proof does not cover Sierra recognition, CASM emission, the VM
calling convention or external contracts. These need independent validation
and must remain visible as trust assumptions.
