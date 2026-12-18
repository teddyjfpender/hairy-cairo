# 0045. Review changed Sierra programs and rederive entry costs

Accepted for experimental use.

## Decision

`hc optimize-sierra INPUT --reprice-gas --entry-costs PRICES -o DIR`
accepts a change in Sierra and its withdrawal thresholds. Repeating the
same command with `--verify` reconstructs the bundle and checks the file
inventory. `--require-rewrite` refuses unchanged programs. These options
are separate from `hc optimize --preserve-gas`.

The input is typed Sierra with ordered function entries and no statement
debug metadata. Refuse gas balance observations, unsupported gas
operations, cross-function edges and indirect function references.
Require the original and final programs to lower with the fixed entry
prices moved by function identity. No rule selects a contract name, key,
address, function debug name, test input or output.

| Optional transformation | Evidence used by the independent checker |
| --- | --- |
| `--specialize-products` | Match every operation and edge of the 111-row two-limb product, recompute limb and alias facts at calls, generate the exact selected helper, check fresh IDs and all uses. |
| `--reuse-addresses` | Check an identical pair of inputs to a Pedersen hash and storage base conversion, the intervening flow of the saved address, passthrough cursors and every earlier exit. |
| `--share-stores` | Check all copies from a typed duplication, the exact identity stores, the division operand and every surviving label before reusing a stored divisor. |
| `--inline` | Reconstruct a single-use straight-line callee, its fresh variables and permitted argument stores. |
| `--inline-branches` | Reconstruct a single-use callee with branches, its relocated control flow, return bindings and AP tracking. |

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
