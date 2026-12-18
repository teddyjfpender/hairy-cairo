# 0025 Bind complete verification to the bytes being published

Accepted on 18 December 2026.

## Context

A compiler can produce a well-formed certificate with unproved statements.
A successful invocation of a general checker may also describe a partial
proof, an unrelated artifact, or a different choice of gas semantics.
A build that requires whole-program verification needs explicit evidence of
what passed.

## Decision

The final flag `--json` on `hc-check sierra-casm-complete` selects one
machine-readable line. It requires either `--no-gas` or both `--meta` and
`--costs`. The latter path verifies both input bindings and recomputes the
gas wallet using the verifier's local cost table. An accepted result requires
a complete certificate, no uncertified statements and a successful kernel check.

The `hc-check/sierra-casm/v1` object carries `scope` equal to `complete`,
`kernel` equal to true, and `mode` equal to `metered` or `unmetered`.
`proof_scopes` counts the conditional claims by name. Every result has
`sierra_sha256`, `casm_sha256` and `certificate_sha256`. Only metered results
have `meta_sha256` and `costs_sha256`. All digests are lowercase hex hashes of
the exact byte arrays parsed for this invocation, including whitespace.
No paths, timestamps or producer-chosen input references enter this record.

## Consequences

The checker, its executable environment and the source of the local gas
table must be trusted. Anyone can write a JSON object. Re-run the checker
on the actual inputs to verify a published receipt. This protocol changes
no certificate semantics. The theorem starts with Sierra and retains
[the existing assumptions](../../checker/README.md#soundness), including
typing obligations, memory and range checks. External effects require their
own contracts. Completion says nothing about a Cairo front end, optimality
or on-chain admission.
