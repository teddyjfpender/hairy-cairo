# 0042 Check stack compaction against the original metered program

Accepted on 18 December 2026.

## Context

Programs can inspect the gas counter, withdraw gas in a loop and panic
when a withdrawal fails. Using fewer VM steps does not by itself justify
moving the withdrawal or changing the initial charge. A successful run
at a high budget also gives little information about an underfunded run.

## Decision

`hc optimize` and `hc verify` accept `--preserve-gas --costs TABLE`.
Their `hc-offchain/metered/v1` bundle retains the original Sierra bytes.
The caller supplies a trusted cost table for those exact bytes on each
invocation. The driver recreates the gas metadata and requires a complete
Sierra-to-CASM receipt. It checks the hashes of the input, original CASM,
certificate, local amounts and external costs. The receipt is part of
the bundle. With `--sierra --entry-costs ENTRIES`, require a canonical
v2 cost table with the same entry budgets. A table bound to an ordinary
program cannot authorize a constrained lowering.

The original structured CASM must reassemble to the checked bytecode and
hints. Only the local compaction rules from [0030](0030-checked-superopt.md)
are eligible. Neither changes the values read or written by the ordinary
instructions, including those that implement gas accounting. The combined
AP advance has the same total displacement. A segment allocation, if
present, still writes to the same absolute cell. Jump targets must survive.
The driver skips all Sierra rewrites and symbolic loop search.

`hc-superopt --preserve-gas` proposes changes. The separate checker
`hc-check casm-superopt` accepts a `hc-cert/casm-metered-pack/v1`
witness only when its loop list is empty. Both input and output must
declare metering. Check the original function entry offsets against
the original Sierra statement map, and omit the invalidated map after
relocation. Replay reconstructs each packed function, verifies every
preserved function and checks code shrinkage. The default fallback is
the original executable. `--require-rewrite` rejects that fallback.

## Scope

These are off-chain bundles. The original lowering receipt applies to
the base code. The [local laws](../../spec/HairyCairoSpec/Opt/Compact.lean)
and structural replay are separate checks on the transformation.
The link from structured instructions to execution, relocation, the
absence of code inspection, the allocator contract and the typing and
memory assumptions of the base proof remain trusted. A caller who
invokes the structural checker alone must supply a valid original
lowering. Neither class packaging nor acceptance by Starknet is covered.

## Evidence

[The metered regression test](../../tools/check_metered.py) compares
the optimized bundle with a fresh upstream VM execution above, at and
below an observed gas transition. It compares returns or panic data,
observable gas and builtin use, checks the VM resource bounds, and
rejects modified certificates, gas tables, entry budgets and programs.
The original unmetered format remains independently replayable.
