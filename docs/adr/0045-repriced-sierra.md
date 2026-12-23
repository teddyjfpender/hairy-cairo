# 0045. Review changed Sierra programs and rederive entry costs

Accepted for experimental use.

The driver, bundle format and command names are now those of [ADR 0056](0056-one-optimizer.md).

## Decision

`hc optimize INPUT --contract --entry-costs PRICES -o DIR` accepts a
change in Sierra and its withdrawal thresholds. `hc verify DIR --against
INPUT --contract --entry-costs PRICES` checks the bundle and the file
inventory. `--require-rewrite` refuses unchanged programs. This mode is
separate from `--preserve-gas`. `--rules` selects the transformations below
by name. [ADR 0056](0056-one-optimizer.md) has the later design.

The input is typed Sierra with ordered function entries and no statement
debug metadata. Refuse gas balance observations, unsupported gas
operations, cross-function edges and indirect function references.
Require the original and final programs to lower with the fixed entry
prices moved by function identity. No rule selects a contract name, key,
address, function debug name, test input or output.

| Optional transformation | Evidence used by the independent checker |
| --- | --- |
| `narrow` | Match every operation and edge of the 111-row two-limb product, recompute limb and alias facts at calls, generate the exact selected helper, check fresh IDs and all uses. |
| `hash` | Check an identical pair of inputs to a Pedersen hash and storage base conversion, the intervening flow of the saved address, passthrough cursors and every earlier exit. |
| `share` | Check all copies from a typed duplication, the exact identity stores, the division operand and every surviving label before reusing a stored divisor. |
| `tail` | Check an unmodified invariant tuple, each argument store, the self call and direct return. Rebuild the prologue and the edge to the original withdrawal. |
| `inline` | Reconstruct a single-use straight-line callee, its fresh variables and permitted argument stores. |
| `branches` | Reconstruct a single-use callee with branches, its relocated control flow, return bindings and AP tracking. |

Finally, trace ordering can move blocks to turn a jump into fallthrough.
The checker accounts for all original statements and branch targets.
An identity witness is allowed. Functions remain independently callable.
The [two-limb equations](../../spec/HairyCairoSpec/Opt/Limbs.lean)
prove the arithmetic used by the product variants. Matching a template in
Lean is a structural check. It does not prove a general semantic refinement
theorem for Sierra, its control flow or a Starknet host.

[The divisor materialization proof](../../spec/HairyCairoSpec/Opt/DivisorSharing.lean)
uses the library's value semantics for `dup` and `store_temp`. A single
shared materialization is the minimum within one uninterrupted region
requiring a stored cell and the two supported division implementations.
The AP layout and cost changes outside the region are checked separately.
The result does not optimize arbitrary ways of implementing division.

For a tail call the invariant cells keep their original FP locations.
All changing arguments are stored once on entry and on each backedge.
Every iteration still visits `withdraw_gas`. Moving a parameter to AP can
invalidate its later use after a call with unknown AP change. The producer
tries at most eight groupings in source order and lowers the entire
candidate on each attempt. The independent checker validates the selected
sites and all relocated edges. Both compilers still have to accept the
new Sierra before the benchmark records a result.

[The tail-call rule](../../spec/HairyCairoSpec/Opt/PaidTail.lean) proves
equivalence of finite traces in a local model parameterized by the body
and its host effects. The invariant must survive each iteration and the
wallet decisions must agree along the trace. The proof counts local
stores and control transfers. A path with at least one recursive call
saves steps when the invariant occupies at least as many cells as the
changing arguments. A path with no recursive call pays the prologue with
no corresponding saving. The structural replay has no general proof
connecting a Sierra body and its CASM frames to this local model.

## How to evaluate a candidate

Use [the contract harness](../../bench/contracts/REPRICE.md) to repackage
both class representations, preserve the public ABI, rederive gas with
stock Cairo, check a complete lowering and compare effects in a local VM.
The repacker drops stale program debug information. A class with changed
Sierra has a different identity. Its callers can observe a different
available gas balance, out-of-gas point or class hash. Procedures that
branch on these, and contracts that call them, need additional review.
No declaration, deployment, fee or protocol compatibility is implied.
A candidate can increase code size or consume more gas on a path.
The caller must choose whether those tradeoffs are acceptable.
