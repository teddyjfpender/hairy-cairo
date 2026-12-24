# 0002 cairo-lang 2.19.6 as a pinned dependency oracle, never vendored

- Status: Accepted. The release number is superseded by [0057](0057-one-cairo-release.md)
- Date: 2026-12-17

## Context

Fidelity ("do we produce what upstream produces?") needs a reference. The cairo-lang
2.19.6 crates are cached locally and build offline once two missing crates are fetched
and `serde_json` is constrained (see 01-compat §1.1, build notes). They are Apache-2.0. The installed Scarb is 2.18.0 (cairo
2.18.0, Sierra 1.8.0), which does not match.

## Decision

- `rs/hc-oracle` is the only crate that depends on `cairo-lang-*`, pinned with `=2.19.6`.
- No upstream source is copied into the repository. Docs and code cite upstream file
  paths instead.
- Corpus artefacts are produced by `hc-oracle` only, never by `scarb build`.
- Upgrading the pin is a deliberate change with its own ADR and a full corpus regen.

## Consequences

- License compliance is simple (dependency, not redistribution of modified source).
- The oracle is untrusted for soundness, trusted only as the compatibility yardstick.
- The Scarb skew must be resolved before M6 (risk R-07).
