# 0030 Check loop proposals and stack compaction before publication

Accepted on 18 December 2026.

The driver, bundle format and command names are now those of [ADR 0056](0056-one-optimizer.md).

## Context

The earlier loop superoptimizer checkpoint contained a relocator, flow
analysis, candidate rules and a Lean simulation checker. The Haskell
sources were outside the build. A missing reporting module prevented
compilation, and the old driver could write unchecked output. Local stack
reservations also occur outside of loops, including in straight-line code.

## Decision

Build the rules `superopt` and `compact` in the existing `hc-opt` package. Require the original
unmetered Sierra, the incoming CASM document and an independent checker.
At most 24 candidates can succeed and at most 24 can be refused in the
loop search. Compare each cumulative candidate against the input. No
intermediate program counts as a trusted baseline. The standalone tool
accepts `--allow-growth` for experiments. Bundled builds reject growth
in the final stage, including when replaying a supplied bundle.

The `hc-cert/casm-superopt/v1` witness lists two disjoint sets.

* `functions` names the loop functions and their old and new back-edge
  destinations. The checker reconstructs the symbolic loops with the
  identity map on header cells and applies the existing simulation test.
  Proposals include jump threading, branch folding, tail duplication,
  rematerialization and deletion of dead pushes.
* `compact` names functions with adjacent stack reservations. The checker
  independently reconstructs every fused pair. Positive immediate advances
  may be combined up to 32,767 cells. A one-cell advance may carry an
  `AllocSegment` hint targeting the initial AP. Its destination is shifted
  by the preceding reservation, and allocation order is preserved. An
  ordinary hint-free assertion can instead absorb a following hint-free
  single-cell reservation with its increment bit. No instruction entering
  a pair at the second word sequence can bypass the first instruction.

The replay checks every direct call and relative jump after relocation.
Untouched functions must match exactly after direct-call relocation.
Unknown targets, ambiguous function lists, metered programs, extra
evidence and empty claims are refused. The final output and witness are
staged privately, checked together, then installed. The original v0
`casm-so` command remains available to read old experiments.

## Consequences

[Compact.lean](../../spec/HairyCairoSpec/Opt/Compact.lean) proves the
assembly-level reservation and increment laws and equality of allocation
addresses when AP stays in its segment. [The checker](../../checker/HairyCairoChecker/Opt/Superopt.lean)
reconstructs the concrete transformation. The execution lift, relocation
code and runtime allocation contract remain trusted. The symbolic loop
checker requires callers to tolerate the variable allocation pointer
change of a loop. Neither the search nor its bounds prove optimality.

The default unmetered pipeline tries this step after ordinary loop
optimization. Specialized entry folds and product substitutions retain
their separate replay paths. `--rules` can leave the step out. The board records the costs before and after each accepted
pass. The v1 certificate contains neither filesystem paths nor performance
claims.
