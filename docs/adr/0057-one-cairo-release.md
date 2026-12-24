# 0057. One Cairo release

- Status: Accepted
- Date: 2026-12-23

## Context

The compilers, the checker and the tests supported two releases, Cairo 2.19.6 and 2.22.0. The
release gate had already dropped 2.19.6. It still cost a second oracle workspace, a second set of
pins and a version argument in many proofs.

## Decision

Cairo 2.22.0 is the only release. `--target-cairo` and the checker's version argument stay, and
they refuse every other value. A certificate, a gas file or CASM that names another release is
refused too. `conformance/corpus` holds the 2.22.0 artifacts, pinned by `conformance/profiles/2.22.0`.

2.19.6 still emitted some operations that 2.22.0 accepts but no longer writes, such as `enum_match`.
Their checks stay. `conformance/sierra/retained` keeps Sierra programs that use them.

This replaces the release number in [0002](0002-upstream-2-19-6-as-oracle.md), and the two-release
rules in [0038](0038-enum-match-v2.md), [0047](0047-placed-lir.md) and
[0048](0048-offline-project-builds.md). The rest of those decisions stands.

## Consequences

Old certificates for 2.19.6 are no longer accepted. The upstream defect in constant equality
([cairo#10394](https://github.com/starkware-libs/cairo/issues/10394)) existed only in 2.19.6, so
the `corrected` comparison policy for it is gone. The tests now require 2.22.0 to refuse that source.
Reports about 2.19.6 are kept only where they are marked as history. Commit c04fae98 is the last
one that supports it.
