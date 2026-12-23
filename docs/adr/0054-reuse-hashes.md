# 0054. Compute equal hashes and storage addresses once

Accepted for experimental use.

## Context

A contract that reads a map entry, checks it and writes it back hashes the key each time. The
compiler does not see that the addresses are equal, because the hashes often sit in inlined code
with other operations between them. `--reuse-addresses` finds only repeats of a fixed form and
replaces them with a structural certificate.

## Decision

`hc optimize-sierra --reuse-hashes` numbers the values in each function without a loop. Where every
path has already computed a Pedersen hash, a Hades permutation or a storage base address, it keeps
the first result, in a local cell if the stack may move by an unknown amount. It then removes what
only the second computation needed.

The pass has no structural certificate and requires `--never-dearer`. The improvement checker gives
each result a name made of the operation and its operands (`Improve/Names.lean`), so a kept value
stands for a second computation only if both names are the same. System calls keep their number,
order and operands, and a value that was read from storage is never reused.

## Alternatives

- Extend the certificate of `--reuse-addresses` to branches, calls and locals. It would repeat what
  the improvement checker already proves.
- Reuse loaded values. Another contract may change the slot between two reads.
- Follow equal values through calls. The callee would need a new parameter.

## Consequences

A path that leaves before the second computation pays for keeping the first one. The checker refuses
such a site unless that path became cheaper elsewhere. Two operations count as equal only if they
have equal operands and the same declaration, for the functions listed in
[the trust base](../spec/02-trust-base.md).
