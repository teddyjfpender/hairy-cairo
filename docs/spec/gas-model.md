# Gas path replay v1

The [Quint model](../../conformance/gas-model/gas.qnt) tracks a caller's
available counter separately from the function's prepaid Const wallet.
It proposes complete statement sequences through two real Sierra functions.
The [Lean adapter](../../tools/check_gas_model.lean) reconstructs the graph
from the pinned Sierra, recomputes the wallet and checks every transition.
The model cannot supply its own price schedule to the solver.

## Replay

After building the checker library, run the following from the repository
root. The recorded run needs only Python, Lean and the local fixtures.

```sh
python3 -I tools/check_gas_model.py
```

To typecheck the Quint specification, regenerate and compare the ITF
projections, and independently reproduce both cost and metadata tables,
use the [pinned Quint installation](host-assurance.md#reproduce) and the
Cairo 2.19.6 oracle.

```sh
python3 -I tools/check_gas_model.py \
  --quint build/host-assurance/node_modules/.bin/quint \
  --oracle rs/oracle-219/target/release/hc-oracle-219
```

The two optional flags work independently. The [driver](../../tools/check_gas_model.py)
checks the hashes of the original Sierra, local costs, comparison metadata,
recorded VM output, model and traces. Quint 0.35.0 runs with the TypeScript
backend, seed 17, invariant `safe`, 48 samples and 29 transitions per trace.
The adapter strips repeated terminal states and collapses identical paths.
The [recording](../../conformance/gas-model/traces.json) covers 13 distinct
paths and 239 edges. Both replay commands also check 73 negative controls.

## Path coverage

| Pinned function | Return statement | Observations |
| --- | --- | --- |
| [gas_balance](../../conformance/corpus/gas_balance/program.sierra), entry 0 | 5 | Available and unspent counter at zero free funds and at the recorded VM budget |
| [felt_div loop body](../../conformance/corpus/felt_div/program.sierra), entry 36 | 54 | Successful withdrawal, then a positive redeposit on the short path |
| Same loop body | 68 | Alternate branch, callee charge and unused prepaid funds |
| Same loop body | 85 | Zero redeposit followed by the recursive call charge |
| Same loop body | 95 | Withdrawal failure at zero and one unit below the threshold |

The successful loop paths each exercise caller balances of 1,970, 1,971
and 3,940. The exact withdrawal is 1,970. Failure leaves the caller's
balance unchanged and charges the failure branch to the prepaid wallet.
After a successful withdrawal the short path returns 2,770. This can
exceed the withdrawal because the original entry reservation also funds
the wallet. The path ending at statement 68 has 1,770 units of slack.
A surplus alone does not issue a caller refund.

For each edge, positive transfer denotes a successful withdrawal. A
redeposit is negative. The model checks the following equations, including
unchanged counters and zero transfers.

```text
caller' = caller − transfer
wallet' = wallet + transfer − branch fee
spent'  = spent + branch fee
caller' + wallet' + spent' = initial caller + entry reservation
```

The small balance program reports available gas first, then the available
counter plus the solved unspent reserve. At the original budget of
`2^40`, the driver compares both values to the
[recorded VM result](../../conformance/corpus/gas_balance/run.json).

## Proof and test boundaries

The adapter invokes [Gas.Solve](../../checker/HairyCairoChecker/Gas/Solve.lean)
to rebuild and solve each full graph. It separately checks the amounts
against the pinned metadata. Every reconstructed list of branches carries
a [Gas.Path](../../spec/HairyCairoSpec/Gas/Path.lean) witness, the
`solve_path` bound and the `funded.balance` theorem at the solved entry
reservation. These theorems constrain the prepaid wallet on graph paths.
The executable replay additionally requires every selected withdrawal
branch to agree with the caller's actual funds and checks the charge,
transfer, observation, exhaustion flag, reserve and total at each step.

The negative controls include forged solver amounts, jumps outside the
graph, success with insufficient funds, failure with sufficient funds,
changed caller and prepaid balances, a spurious credit, missing unspent
reserve, incorrect exhaustion and undercharged calls. A transition control
must fail its designated check.

Only Const is modeled. Calls reserve the callee entry cost as a single
edge. Non-gas data branches are choices in the graph. This test makes
no claim that a particular Cairo input can reach every selected branch.
The pinned local cost table remains a verifier input. The experiment
does not establish real execution costs, builtin token prices, fee
settlement or agreement for arbitrary Sierra programs.

## Observed compatibility

After `make check`, use the following commands to inspect one program
and to require agreement across all measured corpus inputs.

```sh
python3 -I tools/check_readiness.py --program serde_roundtrip
python3 -I tools/check_readiness.py --require gas
```

The second command currently returns a failure. With the pinned Cairo
2.22.0 corpus, 54 of 55 programs with counters agree on the measured
budgets. For [`serde_roundtrip`](../../conformance/corpus/serde_roundtrip/program.cairo),
the ample-budget executions both return `[11, 4841163514757658042476, 1]`.
The reference spends 57,400 and the native translation spends 60,500.
This final spend is different from the budget needed at a withdrawal.

| Available gas | Native | Reference |
| ---: | --- | --- |
| 60,069 | Panic | Panic |
| 60,070 | Panic | Success |
| 60,071 | Panic | Success |
| 63,179 | Panic | Success |
| 63,180 | Success | Success |
| 63,181 | Success | Success |

[The probe driver](../../tools/check_budgets.py) uses the same budgets
for both programs, checks remaining gas against consumption and saves
status, returned or panic cells and spend in `build/conform/transitions.json`.
The [readiness check](../../tools/check_readiness.py) binds the Sierra
digests, requires adjacent witnesses for each reported transition and
recomputes disagreements from those observations. An entry refusal is
distinct from a panic. The regression floor permits known differences.
Strict gas compatibility fails on any measured difference. These are
finite probes. No monotonicity or claim about intermediate budgets is
assumed for programs that can observe their own gas.

## Production preflight

The pinned regression floor still allows the documented discrepancy.
Production preflight now recomputes the current profile's readiness report
from the individual conformance files. It refuses any incomplete lowering
or observed difference in spend, counter, transition position, status or
return cells. The check lists affected programs alongside the missing
formal obligations. A discrepancy requires adjudication against the
specification. Agreement on these measurements cannot discharge a proof.

For every registered source case on the current profile, preflight also
checks that the metered native replay used the source, Sierra and complete
lowering receipt from the paired proof. It compares the LIR and LIR
certificate digests, and the reference Sierra digest. The readiness checks
recompute those bindings from the conformance artifacts. Editing the saved
readiness summary cannot substitute a different run.

Only the current profile has this matched-budget conformance evidence.
Both profiles still require mathematical, typing and paired source proofs.
This check cannot authorize deployment.
