# 0038 Check binary enum dispatch in Cairo 2.22.0

- Status: Accepted. Support for 2.19.6 is superseded by [0057](0057-one-cairo-release.md)
- Date: 2026-12-18

## Context

Sierra 1.10 adds `enum_match_v2`. An unversioned Sierra body may also
use only declarations available in 2.19.6. The version in the certificate
must agree with the verifier's cost model, even for shared declarations.

## Decision

Keep the `hc-cert/sierra-casm/v1` format. Accept only `cairo-lang-2.19.6`
and `cairo-lang-2.22.0`, requiring the same marker in verifier-supplied
metadata and costs. When a CASM producer identifies itself as upstream,
check that version too. Independent local producers retain their own
labels. The fixed-input hashes in a receipt cover these markers.
Any `enum_match_v2` declaration requires 2.22.0. Producers issue registry
certificates for that extension and refuse baseline or M0 requests.

The checker independently reads the enum, optionally wrapped in Snapshot
and then Box. Sizes, selectors and payloads depend only on Sierra types.
A match on an empty enum must execute an impossible assertion. The proof
allows arbitrary input values and derives the contradiction from the code.
When that match is the entire body of a helper, its inferred AP change
is zero. A call to it accounts for the two frame cells. Both accounting
passes recognize this case directly from the typed implementation.
Neither the control-flow graph nor the theorem gains a return edge.
A singleton forwards the whole payload. Two variants use a conditional
jump. Larger matches use a selector tree.

For each fork, the checker reconstructs the exact comparison hint and
both subtrees, including the AP displacement of the original selector.
The control-flow proof applies to any finite tree. It permits either
outcome of each hinted test. The leaf must assert equality to the
selector of that leaf's variant. The checker validates the index,
fallthrough, outgoing relocation, AP change, execution length and
right-aligned payload of each leaf. `enumV2Impl_hints` proves that two
successful runs have equal branches and results for equal inputs. For a
box they must agree on the selector stored at the given pointer. No
agreement on hint cells or additional oracle assumption is required.

The number of variants must be below 2^30 and the reconstructed tree
below 2^32 words. Selector-bearing trees currently require a direct cell
for the selector or a direct dereference for the box pointer. Unsupported
references fail the layout check. No executable hints are trusted.
The theorem covers returning executions under the usual Sierra input
and VM hypotheses. It does not prove termination or correct execution
of an arbitrary hint runtime.

## Evidence

`tools/check_enum_v2.py --checker ...` compares compiler certificates,
checks 38 cases against the pinned reference digests and rejects
independent mutations of selectors, jumps, hints, payloads, AP changes,
lemmas, gas versions and compiler markers. A 2.22.0 oracle, supplied
as `--oracle` or `--oracle222`, checks upstream certificate bytes and
metered receipts, including an additional 128-way boxed snapshot. With
only the legacy assembler the synthetic proof checks use the unmetered
mode. These programs have no gas actions.
