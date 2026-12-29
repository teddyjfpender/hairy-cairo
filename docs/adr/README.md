# Architecture decision records

One file per decision: `NNNN-kebab-title.md`, using [0000-template.md](0000-template.md).
Status is one of Proposed, Accepted, Superseded by NNNN. Accepted ADRs are not edited
except to mark them superseded. What older ADRs say about Cairo 2.19.6 is history, see
[0057](0057-one-cairo-release.md).

| ADR | Title | Status |
|-----|-------|--------|
| [0001](0001-certifying-not-verified.md) | Certifying compiler, not a verified compiler | Accepted |
| [0002](0002-upstream-2-19-6-as-oracle.md) | cairo-lang 2.19.6 as a pinned dependency oracle, never vendored | Accepted, release superseded by 0057 |
| [0003](0003-two-implementations-cross-checked.md) | Haskell reference and Rust production, cross-checked not hand-synced | Accepted |
| [0004](0004-measured-cost-not-weights.md) | Optimise measured cost from versioned tables, never hand weights | Accepted |
| [0005](0005-lean-core-only-trusted-base.md) | Trusted Lean packages use core Lean and Std only | Accepted |
| [0006](0006-every-hint-output-constrained.md) | Every hint output must be constrained, by proof | Accepted |
| [0007](0007-sierra-to-casm-first.md) | Certify Sierra→CASM first, front end last | Accepted |
| [0008](0008-per-libfunc-data-directories.md) | One data directory per libfunc | Accepted |
| [0009](0009-cairo0-parity-north-star.md) | North star: modern Cairo at or below Cairo 0 cost | Proposed |
| [0010](0010-proof-carrying-casm-off-chain.md) | Proof-carrying CASM for off-chain targets, Sierra path kept for contracts | Proposed |
| [0011](0011-checked-quotients.md) | Checked quotients for deferred references | Proposed |
| [0012](0012-partial-checks-and-gas.md) | Check partial bodies and solve the gas wallet from local costs | Proposed |
| [0013](0013-libfunc-refinements.md) | Specialized libfunc refinements | Proposed |
| [0014](0014-affine-power.md) | Checked binary powering for field loops | Accepted |
| [0016](0016-unmetered-gas-actions.md) | Gas observers under explicit unmetered verification | Accepted |
| [0017](0017-unroll.md) | Unrolling unmetered loops that use builtins | Accepted |
| [0018](0018-system-records.md) | Certify the caller side of Starknet System records | Proposed |
| [0019](0019-optimizer-layout.md) | Validate the executable layout before lifting CASM | Accepted |
| [0020](0020-checked-builds.md) | Replayable off-chain compiler output | Accepted |
| [0021](0021-priced-gas.md) | Bind builtin counts to verifier-supplied gas prices | Proposed |
| [0022](0022-typed-refinement.md) | Typed refinement and complete-only verification | Proposed |
| [0023](0023-guarded-integer-folds.md) | Guarded integer folds for unmetered programs | Accepted |
| [0024](0024-narrow-product.md) | Wide multiplication with a narrow factor | Accepted |
| [0025](0025-receipts.md) | Bind complete verification to the bytes being published | Accepted |
| [0026](0026-circuit-and-vm.md) | Prove circuit constraints and isolate VM extensions | Proposed |
| [0027](0027-unsigned-range.md) | Specialize a zero-based unsigned range at a pure loop entry | Accepted |
| [0028](0028-wide-fold.md) | Guard a checked two-limb product sum | Accepted |
| [0029](0029-vm-extensions.md) | Decode packed arithmetic and BLAKE2s operations | Proposed |
| [0030](0030-checked-superopt.md) | Check loop proposals and stack compaction before publication | Accepted |
| [0031](0031-sorting.md) | Replace repeated adjacent sweeps with merge sort | Accepted |
| [0032](0032-dictionary-squash.md) | Check the dictionary squash subroutine | Accepted |
| [0033](0033-private-transfers.md) | Reduce funded transfers in a private dictionary | Accepted |
| [0034](0034-returned-word-guarantees.md) | Check word guarantees returned to BLAKE callers | Accepted |
| [0035](0035-cheatcode.md) | Bind a Starknet test host request and response pointers | Accepted |
| [0036](0036-singleton-matches.md) | Check singleton matches, positive casts and discarded product limbs | Accepted |
| [0038](0038-enum-match-v2.md) | Check binary enum dispatch in Cairo 2.22.0 | Accepted |
| [0039](0039-bounded-integers.md) | Check bounded arithmetic, delayed products and uninhabited legacy arms | Accepted |
| [0040](0040-product-verifier-calls.md) | Follow product guarantees across verifier calls | Accepted |
| [0041](0041-discarded-results.md) | Preserve deferred arithmetic proofs across both result drops | Accepted |
| [0042](0042-metered-compaction.md) | Check stack compaction against the original metered program | Accepted |
| [0043](0043-metered-products.md) | Check a smaller unsigned product under the original gas schedule | Accepted |
| [0044](0044-metered-division.md) | Check biased singleton division under the original gas schedule | Accepted |
| [0045](0045-repriced-sierra.md) | Review changed Sierra programs and rederive entry costs | Accepted |
| [0046](0046-lean-trust-budget.md) | Inventory the Lean sources and measure checker scaling | Proposed |
| [0047](0047-placed-lir.md) | Check the lowered blocks used for native Sierra emission | Proposed |
| [0048](0048-offline-project-builds.md) | Resolve and replay offline Scarb library builds | Proposed |
| [0049](0049-source-assurance.md) | Require semantic preservation for a source-level claim | Proposed |
| [0050](0050-independent-assurance.md) | Judge both compilers against an independent executable specification | Proposed |
| [0051](0051-never-dearer.md) | Refuse each Sierra rewrite that can cost more gas on some path | Accepted for experimental use |
| [0052](0052-refund-branches.md) | Give back the gas that a branch did not use | Accepted for experimental use |
| [0053](0053-constant-divisions.md) | Divide by constants limb by limb | Accepted for experimental use |
| [0054](0054-reuse-hashes.md) | Compute equal hashes and storage addresses once | Accepted for experimental use |
| [0055](0055-one-description-per-operation.md) | One description per Sierra operation | Accepted |
| [0056](0056-one-optimizer.md) | One optimizer with one rule library, search, certificate and command | Accepted for experimental use |
| [0057](0057-one-cairo-release.md) | One Cairo release | Accepted |
| [0058](0058-joins.md) | Give each way into a join its own copy of the code after it | Accepted for experimental use |
| [0059](0059-front-versions.md) | Search over versions of the front end | Accepted for experimental use |
| [0060](0060-operation-workbench.md) | An operation workbench | Accepted for experimental use |
| [0061](0061-optimization-lab.md) | Rewrite rules as text | Accepted for experimental use |
| [0062](0062-proved-equations.md) | Equations that a user can prove | Accepted for experimental use |
| [0063](0063-open-cpu-traces.md) | Compare the CPU observations of an open execution | Proposed |
| [0064](0064-storage-gas.md) | Conditional safety for metered storage calls | Proposed |
| [0065](0065-storage-layout.md) | Check named storage against one class and observed cells | Proposed |
| [0066](0066-bound-contract-calls.md) | Bind each local contract call to its own class | Proposed |
| [0067](0067-signer-registry.md) | Check a fixed signer registry against a release and stock calls | Proposed |
| [0068](0068-nested-resources.md) | Measure each contract frame without changing its effects | Proposed |
| [0069](0069-transfer-words.md) | Check exact panic words before choosing CASM | Proposed |
| [0070](0070-stock-transfer.md) | Check the original Scarb transfer program | Proposed |
| [0071](0071-public-transfer.md) | Share the public transfer statement across Lean versions | Proposed |
| [0072](0072-payment-fees.md) | Check the first failed operation of a fee payment | Proposed |
| [0073](0073-metered-call-evidence.md) | Separate a metered call observation from a whole-class proof | Proposed |
| [0074](0074-checked-class-claims.md) | Require a proof of the selected metered call | Proposed |
| [0075](0075-empty-deployments.md) | Exercise undeployed contracts with the pinned testing host | Proposed |
| [0076](0076-metered-results.md) | Check exact Sierra outcomes of the metered empty-return wrapper | Proposed |
| [0077](0077-known-calls.md) | Compute calls on constants, and check them by running the call | Accepted for experimental use |
| [0078](0078-properties-of-calls.md) | State properties of a contract about its calls, and carry them to the CASM | Proposed |
| [0079](0079-components-from-source.md) | Read contracts with components from several source files | Accepted for experimental use |
| [0080](0080-source-to-optimized-casm.md) | Carry a property from the Cairo source to optimized CASM | Proposed |
| [0081](0081-unfold-entry-points.md) | Write entry points as one tree | Accepted for experimental use |
