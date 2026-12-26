# 0070. Check the original Scarb transfer program

- Status: Proposed
- Date: 2026-12-26

## Context

A consumer of [the exact transfer proof](0069-transfer-words.md) also
has a Sierra file from Scarb. The program uses sparse IDs and includes
empty debug tables. Checking only the compiler's other file leaves the
consumer to justify a translation.

## Decision

Run the same proof directly on the program parsed from the original
bytes. Use declaration positions to describe the expected roles of this
one lowering. Resolve each reference using its ID in its own namespace.
Reject ambiguous IDs, inconsistent labels and changes to the type or
operation at a use site. Permit Scarb's three empty debug lists.

## Consequences

The proof, input digest and observation now refer to one file. The two
files can each earn the same outcome theorem independently. A compiler
that changes the declaration order may need a new check. The result
still covers recorded array appends in Sierra. This adds no CASM claim.
