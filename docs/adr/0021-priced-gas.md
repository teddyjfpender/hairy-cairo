# 0021 Bind builtin counts to verifier-supplied gas prices

- Status: Proposed
- Date: 2026-12-18

## Context

The constant spent by a gas action is only one part of its price. Upstream
can additionally charge a fixed count of one or more builtins, each priced
at runtime from a memory table. Equal-cost instructions can read different
slots of this table. Checking the constant and the number of instructions
alone cannot detect a substituted slot.

Two earlier F-GAS examples change a single immediate in withdraw_gas_all.
The legacy partial certificates leave this statement unclaimed. In the
absence of verifier amounts, no second copy of the constant is available
to establish what should be charged.

## Decision

Keep the baseline certificate wire and the historical recipes. Report
each unproved gas action explicitly as unchecked, together with its
statement number. Both metadata and local cost input independently reject
the altered constants. An accepted legacy partial certificate still depends
on the unchecked statements.

Extend hc-meta/gas/v1 with an optional token_usages array. Include a row
for each gas action with a nonzero charge and omit the array when empty.
Each row contains a statement index and seven natural counts in upstream
precost order. A missing row means zero counts. The checker rejects
duplicate indices, vectors of the wrong length, all-zero rows and rows for
other statements. The local cost table retains its dense representation.
When the verifier supplies both inputs, the amounts and the nonzero
counts must agree.

| Precost position | Token | Runtime slot |
|---:|---|---:|
| 0 | Pedersen | 0 |
| 1 | Poseidon | 3 |
| 2 | Bitwise | 1 |
| 3 | EcOp | 2 |
| 4 | AddMod | 4 |
| 5 | MulMod | 5 |
| 6 | Blake | 6 |

Only verifier inputs select the counts. The checker derives the operation
from the declaration, amount and counts. The CASM code fixes layout only.
A constant-price implementation cannot be selected for a nonzero count.
The Lean theorem Sierra.implFor_sem records this distinction.

## Verification

The three producers emit identical canonical metadata on the conformance
corpus. The tests in tools/check_proof_scopes.py change the two constants
and exercise absent, duplicate, malformed and substituted token vectors.
One mutation exchanges Poseidon for Pedersen without changing the number
of charged steps. The tests exercise the verifier's amount and local cost
interfaces separately and together.

## Withdrawal with an explicit table

The withdraw_gas_all proof iterates over the whole usage vector. For each
nonzero count it identifies the memory slot, proves the product with the
count and adds it to the accumulator. A count of one needs no multiply.
The accumulator agrees with the integer sum modulo the field prime at
every step. Under the input condition that the counter and total price are
below 2^128, the final range check selects success exactly when the counter
covers the charge. Failure returns the original counter. Both branches
advance the range-check pointer by one cell.

The table's contents are read at runtime. The refinement does not assign
market prices or assert that an external operator supplied a fair table.
