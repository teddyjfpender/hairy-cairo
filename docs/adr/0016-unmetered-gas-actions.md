# 0016 Gas observers under explicit unmetered verification

- Date: 2026-12-18
- Status: Accepted

## Context

The pinned Cairo compiler's AP-only path allows explicit gas observers,
redeposits and withdrawals. The token usages for these actions are zero.
Both independent backends used to refuse this combination.

## Decision

Use the AP-only solver in both backends when the caller selects
`--no-gas`. For a registry certificate the verifier can explicitly select
the same semantics with `hc-check sierra-casm s c t --no-gas`. The checker
enumerates the relevant Sierra instructions itself, sets all their token
amounts to zero and labels the verdict **UNMETERED**. The certificate has
no control over this selection. Combining the switch with `--meta` or
`--costs` fails. Verification with no selection still rejects claimed
gas actions that require a verifier-supplied amount.

## Consequences

This is an off-chain mode. A successful verification here says nothing
about the cost of executing the corresponding metered program. Callers
checking metered programs must keep using the external gas amounts or
local costs and the checked wallet solver. The CLI tests exercise zero
charges, incompatible metered amounts and missing or ambiguous options
on a balance query, a query with builtins and a loop with withdrawals.
