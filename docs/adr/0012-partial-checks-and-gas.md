# 0012 Check partial bodies and solve the gas wallet from local costs

- Status: Proposed
- Date: 2026-12-18

## Context

The 100-program corpus contains partial certificates that leave some statements
unproved. Mutating a hint, dropping an assertion or redirecting a branch there
could pass the previous structural checks and change an execution. Gas review
also showed that internally consistent charges can be wrong. In particular,
the metadata missed the constant part of `withdraw_gas_all`.

## Decision

Decode every uncertified statement's instructions from the actual words.
Check instruction boundaries, opcode families and the external hint boundary.
For syscalls, check the hint's exact address and shifted system reference.
Check the frame of direct branches, known stack changes and the builtin cost
pointer relocation. Compare selected instruction patterns where a template is
available. Keep every such statement in the unproved count. These checks are
necessary conditions and carry no semantic proof of the missing libfuncs.

Extend the statement list of `hc-meta/gas/v1` to cover `withdraw_gas_all` and
`get_unspent_gas`. Retain the existing encoding of each row. In the verifier,
accept an optional local cost table via `--costs` and solve the constant wallet
using `HairyCairoChecker.Gas.solveMeta`. Bind both files to the Sierra bytes
and require exact equality when both amounts and costs are supplied. Refuse
metadata and cost paths selected by a certificate. Both native producers write
their own gas amounts for independent comparison.

## Consequences

The verifier can derive charges from per-branch costs, alignments and builtin
usage counts. It checks `WalletCovers`. Those local inputs still need to be
trusted. A digest binds an input to a program and does not establish the
input's correctness. Without either verifier input, a partial certificate can
establish consistency of some constants but cannot establish the charged gas.

The whole-program theorem continues to apply only to complete certificates
and retains its hypotheses. `make conform` checks the three producers, the
Lean solver, verifier-input substitutions, and mutations of genuine partial
programs with both historical and current claim tables.
