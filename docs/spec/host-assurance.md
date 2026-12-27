# Stateful host and Ekubo assurance v1

The [Lean host](../../spec/HairyCairoSpec/Host/Semantics.lean) executes a finite
call tree against a deployment registry and a world. The [pool model](../../spec/HairyCairoSpec/Host/Pool.lean)
computes token amounts using unbounded integers. Together they let us check
stateful traces even if two compilers make the same arithmetic mistake.

**Evidence level** — universal theorems about these Lean definitions and
bounded conformance tests on local VM executions. Passing this gate issues
no deployment or production correctness certificate.

## Reproduce

From the repository root, run the recorded gate with the pinned Lean toolchain
and Python standard library. This builds the Lean modules. It needs no Node,
Cairo runner or external contract checkout.

```sh
python3 -I tools/check_host.py --mutate-spec
```

Omit `--mutate-spec` for the faster replay. Both forms run the negative
observation tests. To regenerate and compare the Quint traces, install the
pinned [Quint](https://quint-lang.org/docs/getting-started) generator in the
ignored build directory. Only the install needs registry access.

```sh
mkdir -p build/host-assurance
cp conformance/host/package*.json build/host-assurance/
npm --prefix build/host-assurance ci --ignore-scripts --no-audit --no-fund
python3 -I tools/check_host.py --quint build/host-assurance/node_modules/.bin/quint
```

For a fresh paired run, build the contract-enabled runner with `make runners`.
Use the [contract benchmark reproduction steps](../../bench/contracts/README.md#reproduce)
with `--compact-products` and the [pinned Ekubo inputs](../../bench/backend/profiles/2.22.0/ekubo.json).
The following example uses the local Cairo 2.22.0 artifact layout. Adjust
the paths to match the saved benchmark output. The command checks the class,
decoded Sierra, stock words, entry costs, product manifest, output CASM and
executable image against the pinned measurements.

```sh
python3 -I tools/check_host.py --mutate-spec \
  --quint build/host-assurance/node_modules/.bin/quint \
  --runner build/runners/release/o2-run \
  --decoded build/next/cairo222/ekubo-data \
  --class-file build/next/ekubo/target2.22.0/dev/ekubo_Core.contract_class.json \
  --bundle build/next/cairo222/contract/products4/ekubo/bundle \
  --extra-seed 4219
```

The live command first compares the pinned replay, then sends the extra
seed through both compiler outputs and Lean. Omit `--extra-seed` for the pinned
comparison alone. To create a proposed fixture revision, use `--record build/host-review`
with the generator and live VM options. This mode writes the projections
and prints their hashes after all semantic checks pass. It skips comparison
with the old projections. Review the model, trace differences and coverage
before updating the files and their bindings in the driver.

### Check the current product bundle

For just the Core class, start with the Scarb dev files
`ekubo_Core.contract_class.json` and `ekubo_Core.compiled_contract_class.json`
in `$CLASSES`. Use the versions in the pinned Ekubo inputs above. Use a
fresh working directory `$OUT` and the binaries from `make rs hs lean runners`.

```sh
export HC_CHECK="$PWD/checker/.lake/build/bin/hc-check"
export HC_OPT="$(cd hs && cabal list-bin --offline hc-opt:exe:hc-opt)"
C="$CLASSES/ekubo_Core.contract_class.json"
S="$OUT/decoded/ekubo_Core.sierra.json"
E="$OUT/decoded/ekubo_Core.entries.json"
rs/target/release/hc-backend-bench --starknet --parity-only --export "$OUT/decoded" "$C"
rs/target/release/hc-oracle gas-costs "$S" --entry-costs "$E" -o "$OUT/costs.json"
rs/target/release/hc optimize --json "$S" -o "$OUT/bundle" --sierra --preserve-gas \
  --costs "$OUT/costs.json" --entry-costs "$E" --compact-products
rs/target/release/hc verify --json "$OUT/bundle" --against "$S" --sierra --preserve-gas \
  --costs "$OUT/costs.json" --entry-costs "$E" --compact-products
python3 -I tools/check_host.py --runner build/runners/release/o2-run \
  --decoded "$OUT/decoded" --class-file "$C" --bundle "$OUT/bundle"
```

The optimizer now writes a different manifest with the checked steps and
an optimization certificate. The driver keeps the original manifest and
VM recording pinned. For the [current manifest](../../conformance/host/ekubo-live.json)
it checks the exact file set and all member digests. It also binds the
source class and the stock class. The two accepted stock digests are the
benchmark export and the same bytes with the final newline that
`hc-oracle class-casm` writes. The emitted CASM must match the original
benchmark digest in both cases.

Live runs require the current runner. The driver checks complete paired rows
including execution context against the reviewed digests for the owner and
trade scenarios. It separately compares the trade rows without that new field
to the historical digest, and checks every recorded receipt and slot. The
output reports the actual manifest and the new observation digests. The
manifest and class checks, compiler replay and local VM runs provide
separate evidence.

## Recorded checks

The seed 130 gate uses the TypeScript backend of Quint 0.35.0. It runs
`typecheck` and `run --invariant=safe` in regeneration mode. It consumes
ITF traces, preserving exact integers. The default gate binds both model
source hashes to the [recorded traces](../../conformance/host/quint.json).
It checks coverage before evaluating the calls.

| Workload | Checked observations |
| --- | --- |
| [Nested host](../../conformance/host/host.qnt) | 30 transactions across three histories and seven exit policies |
| [Ekubo Core](../../conformance/host/ekubo.qnt) | 180 existing calls and 318 generated calls across 12 additional histories |
| [Paired VM recording](../../conformance/host/vm.json) | 2,184 storage reads, 928 attempted writes, 162 events and 178 execution-context requests |
| Outcomes | 22 successful swaps and 44 expected panics, including 12 low-budget attempts |
| Negative controls | 267 Lean observation mutations, five VM observation mutations and 11 optional Lean source mutations |

The [driver](../../tools/check_host.py) checks the ordinary
[benchmark expectations](../../bench/contracts/ekubo_cases.py) against
a separate [rational reference](../../tools/host_ekubo.py) before checking the
VM measurements. In live mode the [runner](../../bench/o2/runner/src/contract.rs)
executes stock CASM and the pinned optimized CASM in separate states of the
same upstream VM. It compares status, exact values, gas, builtin usage under
the compact-products policy and every syscall in order. The driver also
compares the first 180 measurements to [the earlier benchmark](../../bench/contracts/results.json).

The VM fixture stores one row per call, with the entry name and statement,
status, exact values, remaining gas and ordered operations. Operations encode
a kind, gas before and after, then the arguments and reply. Kinds 0 and 1
are storage reads and writes using a shared slot table. Kind 2 records the
event key count, keys and payload. Kind 3 records the execution-info request.
The projection rejects failed host replies, nonzero storage domains and
unknown operations. A contract panic is an ordinary measured outcome. The
fixture also binds the normalized inputs and full paired output by SHA-256.

## What Lean proves

* `World.service_sound` states the postcondition for each supported request.
  Each write specifies every address and key after the operation. A read comes
  from current storage. Context comes from the frame. Events and L1 messages
  share one publication order.
* `Result.close_rollback` and `rollback` restore the exact prior world on any
  unsuccessful frame or transaction. `run_preserves` proves that previously
  published observations remain a prefix through arbitrary nesting. Attempted
  operations remain in the diagnostic trace.
* `class_binding` requires the root class tag to match its deployment for every
  non-invalid outcome. The interpreter also checks every child before entry.
  It derives the immediate caller from the active contract. Only a guest panic
  can be caught. A bad class, an unbacked refund and an unpaid reservation of
  the script propagate.
* `execute_unpaid` and `execute_unpaid_call` prove that a system call without
  enough gas is an ordinary panic with `Syscall out of gas`, spends nothing and
  can be caught, as in the 2.22.0 runner. Until 2026-12-22 this model treated
  it as uncatchable. Only the nested Quint histories changed with the correction.
* `Meter.adjust_accounted`, `execute_accounted` and `run_budget` conserve
  available, reserved and spent gas and make permanent spend monotone.
* `floor_bounds`, `ceil_bounds`, `fee_le` and `gross_minimal` prove the
  integral rounding bounds and minimal gross payment at admissible rates.
  `Order.fill` proves that successful quotes never overfill the specified
  token and that a partial fill reaches its price limit.
* `Ledger.post_conserves` and `Ledger.pay_conserves` account for arbitrary
  signed deltas, fees and funded payments. `settled_assets` relates both
  holdings to their accounted totals when both liabilities are zero.

These are kernel proofs over arbitrary inputs to the stated models. The
[Lean trace adapter](../../tools/check_host.lean), Python, Quint and VM
executions are outside the trusted packages.

## What the traces exercise

The nested model calls from A into B and back into A. It compares tentative
reads, storage isolation, exact frame arguments, return and panic data,
publication order, caller identities and gas. It exercises a caught panic,
propagation, a later parent panic, an unpaid system call inside the callback, a wrong
class, an excessive redeposit and normal success. Nested calls and L1
messages in this model are synthetic.

Each generated Core history starts a price-one pool with one central
position and optionally adjacent ranges. Both directions and both exact
input and exact output occur with and without multiple tick crossings.
The generated actions include a failed settlement, both payment orders,
fee collection and a partial withdrawal. An attempt to remove the entire
position before collecting fees must panic. A successful settlement requires
zero outstanding deltas.

Before the normal swap, each generated history attempts the same call at
750,000 or 3,550,000 gas. These are fixture expectations at specific budgets.
The six multi-range attempts made 20 tentative writes in total before a
guest out-of-gas panic. Follow-up queries read the tick fees and price before
the retry. Lean independently computes every subsequent read from committed
storage, so leaked writes and stale replies fail the gate.

For the bounded challenge the square root price is scaled by `Q = 2^128`.
The Python reference derives tick factors with integer square roots and
rounds each power-of-two factor to nearest before composing fixed-point
products. It prices positions using the virtual inventories `L·Q/s` and
`L·s/Q`. Deposits and charges round up. Withdrawals, payouts and per-band
fee growth round down. The Lean model solves the reserve equations with
integer products and division. Quint expresses the one-band and two-band
cases separately. The models compare balances after each action using

```text
saved balance + principal + uncollected fees = initial funds + outstanding debt
```

The [source mutation tests](../../tools/host_mutations.py) compile one
alteration at a time in temporary files after a clean baseline. Swapping
caller and callee, permitting excess credit and retaining reverted state
must break the designated theorem. Changing the call charge, catch policy,
deposit rounding, fee growth or price rounding must fail the designated
replay check. A timeout, unrelated compilation failure or different error
does not count.

## Ownership before pool initialization

Run `python3 -I tools/test_ekubo_owner.py` for a separate handover in the
bounded reference. The constructor installs an owner. Only that owner can
transfer ownership. The former owner and another caller both get
`OWNER_ONLY` and emit no event. The new owner can also transfer to zero.
The live paired command above checks each owner read, write, return value
and event against both programs. This extra scenario leaves the recorded
trading workload unchanged. Malformed owner calldata is outside the model.

## Remaining boundary

The runner measures one Core class at Ekubo revision `195e0c0`. It seeds
a lock and saved balances in a local test environment. It does not execute
an external locker, ERC20 transfers, protocol settlement or a deployment.
The model supports one trade per generated pool, known price ranges, a
fixed fee and the tested ABI fragment. This challenge excludes nested
calls, the other classes and arbitrary surrounding contracts. It runs
both programs in the same VM implementation.

The host consumes finite observed scripts. Guest control flow and guest
charges are inputs. The adapter reconstructs gas reservations between
measured counters, checks each supported host cost and settles the remaining
guest charge. This does not establish the cost of every instruction or
the minimal safe budget. The historical execution-info measurements expose
the request and gas. Current live runs also check selected frame fields,
including the dispatched selector. They do not establish caller authenticity.
The class checks concern local artifacts. Linking them to an on-chain
deployment requires separate evidence.
Seeded simulation provides bounded evidence. Exhaustive model checking,
compiler-wide semantic refinement and artifact certification are separate
obligations.
