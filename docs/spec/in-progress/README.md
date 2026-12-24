# Integration checkpoint at 2061690b

History: the patches are kept as they were saved. They name Cairo 2.19.6, which is no longer
supported, and do not apply to the current tree.

The Lean progress, symbolic execution, signed operations, range and enum proofs are in the source tree. The combined build and coverage replay were interrupted. These pending changes are saved separately so they cannot expand the gate before review.

* `range-activation.patch` connects the range rules and replay drivers. The funded wallet table, receipt pins and tests still need updating for both ranges.
* `enum-coverage.patch` connects enum proofs to coverage. Review both release inventories and replay the pinned sites before counting them.
* `auxiliary.patch` contains unfinished work on helpers without a gas parameter. Align the funded progress theorem and mutation checks with the explicit counter before enabling it.

The [automatic proof workflow](../automatic-proofs.md) rebuilds the in-tree
progress and symbolic execution results. It uses the registry for domain
and continuation checking, `Accepted.progress` for semantic termination
and `SymbolicTrace.verify` for each generated image. The cover proof
discharges the image's branch assumptions for every argument valuation.
The three patches above remain separate. No new production or coverage
claim accompanies this checkpoint.
