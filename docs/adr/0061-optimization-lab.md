# 0061. Rewrite rules as text

- Status: Accepted for experimental use
- Date: 2026-12-24

## Context

A new rule for contracts meant a new Rust module, a build and a run over all classes before anybody
knew whether it saves anything. Ideas for rules came from reading traces by hand.

## Decision

- A rule can be a text with a pattern, conditions and a replacement
  ([guide](../optimization-lab.md)). One matcher and one rewriter serve all of them. They share the
  editing of function bodies with `reuse`.
- `hc rule` reports where a rule applies, its effect, a verdict and a counterexample. Every line is
  marked proved, compared or measured. `hc rule --mine` proposes candidates.
- `hc optimize --contract --pattern FILE` uses such rules. Only the comparison with the original
  covers them, so `--allow-dearer` refuses them.
- Two rules ship this way: `known` for operations on constants and `again` for repeated operations.
- For these two the improvement checker learns more. An operation of one program alone may now have
  several branches if its operands fix the branch: either because they are constants, or because the
  same operation has run before. Sums and differences of `u8` to `u64` get a meaning, and more
  operations count as functions of their operands. The proofs are in
  [`Names.lean`](../../spec/HairyCairoSpec/Improve/Names.lean).
- `make check-rules` judges a good, a wrong, a dearer and two unproved rules, and is part of
  `make check`.

## Consequences

- The list of functions in `Improve/Read.lean` is part of what a reader trusts. `check_improvement.py`
  compares its builtins with the signatures of the pinned compiler, and the new sums and differences
  with its VM. That the results of a listed operation depend on its operands alone is an assumption
  about the operation.
- A rule that is right can still be refused. The report then says what a proof needs. A match on a
  negated `bool` needs a move that splits cases, and a repeated storage read needs a weaker claim
  about requests.
- A rule text is untrusted input. A wrong one costs time and changes no verdict.
