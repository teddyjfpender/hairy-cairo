# Prove a treasury's changing allowance

Use this consumer for one OpenZeppelin ERC20Upgradeable 4.0.1 token, a payer,
a recipient and a delegated spender. A sequence may mix any number of
`approve`, `transfer` and `transfer_from` calls. A replacement grant takes
effect only if the approval commits. A failed call preserves the complete
previous world, including earlier events.

## Run the example

Follow the [spending setup](MeteredOZSpend.md) for the exact release files,
Cairo 2.22.0 oracle and VM dependency closure. In a trusted Hairy-Cairo checkout,
run the following command with absolute input paths.

```sh
python3 -I -B tools/test_metered_oz_mixed.py --class "$CLASS" --casm "$CASM" \
  --oracle "$ORACLE" --vm-root "$VM_ROOT" \
  --token 77 --payer 11 --recipient 22 --spender 33 > mixed.json &&
jq '{theorem, progress, certified: .plan.certified,
     rows: [.plan.edges[] | [.method,.amount,.status,.grant_after,.events_after]]}' mixed.json
```

Use the report only after exit code zero. Verify the whole class and CASM digests
(including unused words), typed projection, compiler oracle, VM and driver hashes
and compare the four addresses and `plan.slots` with your intended bindings.
The slots are the low words for the payer balance, recipient balance and
payer-to-spender allowance, in that order. Each high word is at its low key plus
one. The six storage coordinates must be distinct. The addresses are u251
and payer, recipient and spender must be nonzero. The caller is the payer for
approval and direct transfer, the spender for delegated transfer.

The command compiles the Lean proofs, audits the exported declarations and runs
the joint static check on the supplied artifacts. This can take several minutes.
The `hc-metered-oz-mixed/v1` report preserves separate digests for spending,
approval, payment and full-width proofs. `mixed_driver_sha256` covers this
client's Lean sources and Python driver. The script checks the pinned raw files
and typed projection outside Lean. The proof hypotheses concern the supplied
Lean class, ABI table, storage keys, initial world and accepted calls. The JSON
is a record of executable checks. A client that needs kernel evidence for
specific inputs must supply proofs for those inputs.

## What to check in the report

`plan.initial` gives the opening amounts and event count. `plan.edges` follows one
continuous example, comparing each constructed receipt and register trajectory
against ordinary testing-host execution from the preceding state. The ordinary
runner and the proof share VM semantics. The driver separately checks arithmetic,
effect counts, words and panic priority for the example using integer arithmetic.
Large amounts, gas balances and actor fields use decimal strings. The tested
schedule is fixed and does not certify a user's own transactions.

| Calls in order | Grant after each call | What this checks |
| --- | --- | --- |
| Approve 15, spend 10 | 15, 5 | Debit and recipient carry across the low limb |
| Approve 1 with gas 76,439, spend 5 | 5, 0 | Both tentative writes roll back on failed event emission |
| Approve 1 with gas 76,440, spend 2 | 1, 1 | Successful replacement, then an allowance denial |
| Approve the maximum u256, spend 2, send 1 directly | Maximum throughout | Unlimited approval and a direct transfer |
| Approve 2^128 − 1, spend 1 | 2^128 − 1, 2^128 − 2 | A low all-ones word alone is finite |
| Approve 2^128 + 1, spend 2^128 | 2^128 + 1, 1 | A high-limb debit |
| Approve 0 with gas 75,440, spend 1 twice, spend 0 | 1, 0, 0, 0 | Late panic, exhaustion, refusal and a zero debit |

`attempted_events` counts the failed event syscall on a late approval.
`events_after` counts only committed events, including the original event.
`plan.controls` records rejection tests for a changed caller or gas, published
tentative grant, stale debit, false success, reordered transactions, an
impossible or incomplete public status list and two budgets outside the witness
construction domain.

## Apply the proof

[MeteredOZMixed](MeteredOZMixed.lean) defines the independent model `fold`.
Given initial balances and allowance, public calls and the observed success bits,
it computes a final triple or rejects an impossible success or length mismatch.
Its use of observed bits matters. A false bit can skip any step in this model.
Only a checked history can establish that a panic was real.

* `MeteredOZ.Mixed.history` covers arbitrary accepted witnesses. It assumes
  `Spend.target`, actor separation, a `Wide.Live` initial world,
  `List.Forall₂ (Call.matches a)` for the intended public calls and a successful
  `MeteredHistory.run`. It yields per-step rollback and success effects,
  agreement with the fold, joint balance conservation and a final live world.
  It requires no static witness plan or honest hints.
* [MeteredOZMixedPrefix](MeteredOZMixedPrefix.lean) handles a particular
  occurrence, including repeated calls. `covered` bounds every successful
  delegated debit by the grant computed from its prefix. `exhausted` turns a
  strict shortfall into a panic and equality with the complete prefix world.
* [MeteredOZMixedProgress](MeteredOZMixedProgress.lean) provides the separate
  existence theorem `progress`. Supply `Mixed.certified` for the joint approval
  and full-width payment plan, `Wide.Live` and a supported finite schedule.
  It constructs an accepted run, including its witnesses, with exactly the
  success bits predicted from the initial amounts and public calls.
  These forecasts apply to the construction. Other accepted witnesses may
  panic on funded inputs.

The sparse world must have u251 keys and canonical field values. All tracked
limbs must read below 2^128. Absent cells read as zero. The prior event list
is arbitrary. The caller supplies both the initial state and the call contexts.
Each call fixes a step limit of 1,024. Payment gas is exactly 1,000,000.
Approval construction uses budgets from 75,440 through 2^63 inclusive, with
success from 76,440. Outside this interval the constructive theorem does not
apply. A payment needs sufficient payer balance, sufficient active allowance
if delegated, and a recipient sum strictly below 2^256.

For example, the following client proves that a successful grant replacement
blocks a larger delegated debit, even if an earlier grant could have covered it.
The suffix can contain any further calls accepted by the same history checker.

```lean
import MeteredOZMixedPrefix

open CairoVM.Contracts.Metered MeteredOZ.Mixed
open MeteredOZ.Pay (Actors)
open MeteredOZ.Spend (Amount Table target)
open MeteredOZ.Wide (Live Order)
open MeteredHistory (Action run)

theorem cut_blocks_excess {table : Table} {cls : Class} {a : Actors}
    {s t : World} {approve debit : Action} {rest : List Action}
    {n : Amount} {gas : Nat} {o : Order}
    (image : target table cls) (apart : a.separate) (start : Live a s)
    (grant : Call.matches a (.approve n gas) approve)
    (paid : approve.result.outcome.panic = false)
    (spend : Call.matches a (.pay o) debit)
    (delegated : o.delegated) (short : n.value < o.amount.value)
    (checked : run cls table a.token.val s (approve :: debit :: rest) = some t) :
    debit.result.outcome.panic = true ∧ debit.result.after = approve.result.after := by
  have past : List.Forall₂ (Call.matches a) [.approve n gas] [approve] :=
    .cons grant .nil
  have calcGrant : fold (observe a s) [.approve n gas] ([approve].map committed) =
      some (update (observe a s) (.approve n gas)) := by
    simp [committed, paid, fold, allowed]
  obtain ⟨panic, pre⟩ :=
    exhausted (rest := rest) image apart start past spend checked delegated calcGrant short
  rw [run] at pre
  split at pre
  · exact ⟨panic, (Option.some.inj pre).symm⟩
  · contradiction

#print axioms cut_blocks_excess
```

In an existing proof harness, use
`test_metered_oz_mixed.prove_ready(args, lean, env, work)` in the same private
directory and environment as a freshly audited
[`test_metered_oz_wide.prove`](MeteredOZWide.md). For a fresh spending-only
build use `prove` after `build_abi` and
`test_metered_oz_spend.audit(test_metered_oz_spend.build(lean, env, work))`.
Both use the same actor arguments as the full-width client. They trust the
private dependency cache. Keep it available for subsequent Lean imports and
use `lean -j1 -s65536 -DwarningAsError=true -DautoImplicit=false Client.lean`
with that toolchain and `LEAN_PATH`. The audits permit only `propext`,
`Classical.choice` and `Quot.sound`.

The scope is the `cairoTesting222` host. This proof does not authenticate
accounts, establish deployment or on-chain state, cover other methods, prove
total token supply across arbitrary accounts, or establish compiler correctness.
It gives no uniqueness guarantee for traces, gas, statuses or panic words.
