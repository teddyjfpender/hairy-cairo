# Proving a delegated Payment

[The allowance example](../docs/guide/examples/allowance/src/lib.cairo) lets a designated address spend a grant. The class writes both balances and emits `PaymentSent` before checking the allowance. To check a late denial, a consumer needs to see the attempted credit, the attempted event and the exact state left after rollback.

## Run an offline check

Use this repository's pinned Scarb 2.22.0 and release `hc-oracle`, and the matching [metered VM source](../docs/spec/metered-calls.md). Set `VM_ROOT` to that prepared VM checkout. The compiler reader rebuilds the CASM projection from the supplied Sierra and checks the byte hashes of both files against [the reviewed pair](../conformance/allowance-vm.json). The proof driver uses a fresh private Lean directory. From the Hairy-Cairo root, with the dependencies cached, run the following.

```sh
work=$(mktemp -d)
mkdir "$work/src"
cp docs/guide/examples/allowance/Scarb.toml "$work/"
cp docs/guide/examples/allowance/src/lib.cairo "$work/src/"
(cd "$work" && scarb --offline build)
base="$work/target/dev/allowance_Payment"
cat >"$work/request.json" <<'JSON'
{
  "entry": "transfer_from",
  "caller": "33",
  "address": "77",
  "amount": "5",
  "budget": "145500",
  "step_limit": 176,
  "cells": [
    ["1609748827557858643220556137913467239481017002753450207192192589881013201790", "100"],
    ["1273202716184110461309950588744971371786343523615484140556571829139478425878", "4"],
    ["768139312953206009183092385431564846054673785046734057712532480226259221964", "33"]
  ],
  "events": []
}
JSON
python3 -I -B tools/test_metered_payment.py \
  --class "$base.contract_class.json" --casm "$base.compiled_contract_class.json" \
  --oracle rs/target/release/hc-oracle --vm-root "$VM_ROOT" \
  --payment-case "$work/request.json" --controls --json >"$work/report.json"
```

A successful check returns zero and emits one JSON object. Treat any nonzero exit as an unsupported or failed check. A verified panic is a successful check with `payment_case.outcome == "panic"`. In this example, the address is authorized but the grant is only 4. The eight attempted requests include a payer debit of 5, a recipient credit of 5 and an event. The caller sees the original payer balance of 100, recipient balance of 0, unchanged grant of 4 and the original event log. The returned reason is `allowance`.

```sh
python3 -I - "$work/report.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
assert report["artifact_status"] == "pinned"
assert report["funded_progress"]["status"] == "proved_for_typed_funded_calls"
call = report["payment_case"]
assert call["typed_frame_accepted"] and call["closed_frame_accepted"]
assert call["outcome"] == "panic" and call["reason"] == "allowance"
assert call["tentative"]["payer"] == "95" and call["tentative"]["recipient"] == "5"
assert call["attempted"][-1]["op"] == "EmitEvent"
assert call["after"] == call["before"] and call["rolled_back"]
PY
```

Omit `--payment-case` to request the proof and pinned history alone. Omit `--controls` to skip mutation tests. A consumer already using [the paired runner](check_contract_vm.py) can call `test_metered_payment.prove(args, lean, env, work)` after `prepare` and `build_abi`. Supply `args.source`, `args.casm` and `args.oracle` as paths and optionally `args.payment_case` and `args.controls`. Keep the prepared directory private to one invocation.

## Public data

Use canonical unsigned decimal strings for addresses, amounts, keys, field words and gas. Only `step_limit` is a JSON integer. The four layout key names are available in `bindings.layout` as `spender`, `payer`, `recipient` and `remaining`. In the state view `grant` names the remaining allowance. The top-level `payment_case.remaining` is remaining **gas**.

* The common fields are `entry`, `caller`, `address`, `budget`, `step_limit`, `cells` and `events`. The caller is the immediate caller. All addresses and storage keys are below 2^251. Gas is below 2^64.
* Each cell is a pair of key and value. The first binding for each key is visible, and missing keys read zero. Earlier bindings, unrelated cells and the prior event log are retained. Each event is a pair of arrays of keys and data. Values and event words are canonical felts.
* A `transfer_from` adds `amount`, a u128. The visible spender must be an address, and both balances and the grant must be u128. Require at least 145500 gas and a step limit of 176 for this construction.
* A `constructor` adds `spender`, `payer` and `grant` in place of `amount`. The spender is an address. Payer and grant are u128. Allow at least 52620 gas and 73 steps. Only those three storage keys are written. A nonempty prior recipient balance is preserved.
* A `balances` query uses only the common fields. Supply the same typed storage as for `transfer_from`, at least 53920 gas and a step limit of 70. Its three output words are payer, recipient and grant.
* Each case binds its exact file bytes via `input_sha256`. The case exposes the full ordered `attempted` journal and all three snapshots, `before`, `tentative` and `after`. A parent can still roll back a successful child. The visible result here is at the local call boundary.

## What Lean proves

[The accepted-witness theorem](MeteredPayment.lean) handles every accepted execution of the exact transfer entry with one calldata felt. Even on arbitrary sparse storage and untrusted hints, success forces a typed argument, the immediate caller check, debit of the grant, payment conservation, one payment event, frame preservation and an empty return. The existing `Spending` monitor follows from these equations. Failed calls roll back. `paired` covers enclosing failure under the VM's actual paired-call relation.

The [constructor law](MeteredPaymentConstructor.lean) quantifies over every accepted execution with three input felts. Success entails a valid 251-bit address, two u128 inputs, exactly the three designated writes and an empty payload. The [balances law](MeteredPaymentBalances.lean) proves state preservation even on failure. Every successful read returns the latest payer, recipient and grant in exactly that order. Both laws bind the statements to the same class through [the entry reader](MeteredPaymentEntryFacts.lean), including the immutable multiplier in the address split. Inspect `entry_laws` for the theorem names and selectors.

[Funded progress](MeteredPaymentProgress.lean) constructs an explicit, independently checked witness from the class and public inputs for all three entries within their stated domains. The static reader checks [the program and all seven trajectories](MeteredPaymentFrame.lean). [The CPU proof](MeteredPaymentCPU.lean) instantiates dynamic operands with [field equations](MeteredPaymentCalculation.lean). The same store must pass [public IO](MeteredPaymentIO.lean), [range checks](MeteredPaymentRange.lean), [site alignment](MeteredPaymentVisits.lean) and [host packet checks](MeteredPaymentRecords.lean). No successful trace is a hypothesis of this construction.

| Constructed path | CPU steps | Requests | Net gas spent |
| --- | ---: | ---: | ---: |
| Constructor | 73 | 3 | 52620 |
| Balances | 70 | 3 | 52300 |
| Transfer succeeds | 176 | 9 | 145490 |
| Wrong spender | 70 | 2 | 114500 |
| Payer underflows | 105 | 4 | 67470 |
| Recipient overflows | 128 | 6 | 134500 |
| Allowance too small | 163 | 8 | 140500 |

The transfer profile uses a uniform minimum budget of 145500. A successful call receives 10 back. Costs refer to the testing runner. The proof says an accepted witness **exists** at the stated input bounds. It does not establish uniqueness of all possible executions, behavior below these bounds, source-level compiler correctness, deployment identity or transaction-level fees and nonces. File hashing, projection generation, the pinned oracle, the Lean toolchain and the JSON driver remain part of the consumer's trust boundary. Only the named Lean theorems and their audited assumptions carry proof status.


## Multiple delegated transfers

Use [`MeteredPayment.History.all_histories`](MeteredPaymentLedger.lean) to audit another producer's typed execution. The premises name a recognized class, the transfer entry with one input felt at each row and a successful `MeteredHistory.run` on the rows, all at one owner and dispatch table. A successful **history check** can include reverted **calls**. `credited` reads the caller and requested amount at each non-reverted row, preserving order, duplicates and zero amounts.

For any such finite history, each credited caller equals the **initial** spender. The payer and allowance drop by the sum of those credits. The recipient rises by exactly the same amount. Other storage keys are unchanged, and the event log consists of the original prefix followed by one `PaymentSent` for each credit. `Settled.bounds` gives conservation, both spending caps and the exact event count. No funded-input premise or prior acceptance by the spending monitor is needed for this audit. If the initial world also satisfies `Healthy`, then `healthy_after` preserves that invariant across every accepted transfer history and prefix.

To construct a history from public data, import [`MeteredPaymentHistory`](MeteredPaymentHistory.lean) after preparing the same module set. Provide the `target` and `recognized` checks on the supplied class and table. `Healthy` requires typed visible values and valid sparse key/value pairs. `Bill.valid` requires the funded transfer bounds above on each caller, amount, gas budget and step limit.

```lean
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredHistory
open MeteredPayment MeteredPayment.Progress MeteredPayment.History

example (cls : Class) (table : MeteredHistory.Table) (owner : Nat)
    (s : World) (bills : List Bill)
    (compiled : target table cls) (law : recognized cls)
    (addr : owner < 2^251) (init : Healthy s)
    (ok : ∀ b ∈ bills, b.valid) :
    run cls table owner s (actions cls owner s bills) = some (closing s bills) ∧
    Settled s (closing s bills) (charges s bills) := by
  obtain ⟨accepted,_,_,settled⟩ := funded_history compiled law addr init bills ok
  exact ⟨accepted,settled⟩
```

`actions` builds all witnesses and receipts. The independent host calculation `closing` predicts the final state, and `charges` predicts which calls succeed. `funded_history` proves that the constructed history is accepted, agrees with these predictions and preserves `Healthy`. This is a single-owner transfer history. It excludes interleaved constructors, getters, and parent or nested calls.

The report's `history_laws` lists the audited theorems. With `--controls`, a five-call example starts with grant 10 and an existing payment event. Two equal payments of 5 succeed, separated by a wrong-caller denial and an allowance denial. A final zero transfer succeeds. The control checks the ordered credits and event log, then requires rejection when replaying the suffix against the original state.

## Constructor to final balance

Import [`MeteredPaymentLifecycle`](MeteredPaymentLifecycle.lean) to join all three entries at one contract address. Use `Account.valid` for the public bookend checks and `Bill.valid` for each intervening transfer. The constructor starts with an empty world. It receives a 251-bit spender, a u128 payer balance and a u128 grant. Its caller and the final reader are independent 251-bit addresses, and all calls use the funded gas and step bounds above. The list may be empty.

For the sum `n` of the authorized payments predicted by the host model, `lifecycle` proves a **single** `MeteredHistory.run` succeeds from construction through the final query. Readback is exactly `[payer - n, n, grant - n]`. The event sequence consists only of those payments. The query leaves that world unchanged. No initial receipt, intermediate state, trace or private memory is required. The constructor denotes an invocation on empty storage in the testing host. Address derivation, deployment and transaction execution are outside this result.

The `history_laws.lifecycle` control runs the constructor with maximum u128 payer and grant, pays all but one, denies a different caller, denies an overdraw, pays the final unit, sends zero and reads the balances. A forged readback showing one unit of remaining grant must be rejected.
