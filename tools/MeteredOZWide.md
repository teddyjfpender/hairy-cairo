# Construct full-width ERC20 payments

Use this client to answer whether a direct or delegated payment **can succeed** on the original metered OpenZeppelin ERC20Upgradeable 4.0.1 class. All u256 amounts, balances and allowances are supported once the static actor and class checks pass. **Recipient overflow is a refusal**, even if both the payer and grant cover the payment.

For the pinned class, CASM, Cairo 2.22.0 oracle and VM checkout, follow [the spending setup](MeteredOZSpend.md). Run in a trusted HC checkout.

```sh
python3 -I -B tools/test_metered_oz_wide.py --class "$CLASS" --casm "$CASM" \
  --oracle "$ORACLE" --vm-root "$VM_ROOT" \
  --token 77 --payer 11 --recipient 22 --spender 33 > wide.json
```

Read the output only after exit code zero. The check compiles and audits the proofs and evaluates all symbolic paths on the selected image. This can take several minutes. Look at `plan.certified`, the four addresses and `plan.slots`, which lists the payer balance, recipient balance and allowance base keys in order. The successive high limbs are at base plus one. Check both raw artifact digests, including unused code, and the projection, oracle, VM source and proof driver digests. The three prior drivers keep their own digests. `wide_driver_sha256` covers the additional Lean files and this driver.

The report describes the checked class and actor tuple. It does not identify a deployed contract, authenticate a caller, establish a blockchain prestate, or attest that a chosen live transaction happened. Two evaluations are distinct.

* `MeteredOZWideCheck.lean` evaluates the full `certified` predicate once. The classification covers 122 paths. The input-independent proof is conditional on this predicate. A JSON result is not a kernel proof of a Boolean equality.
* `MeteredOZWideEdges.lean` exercises fresh, selected calls using different values. `plan.edges` compares the constructed receipts and successor registers with ordinary execution and independently checks the expected denial priority, attempted writes, events and final balances. `plan.history` shows a five-call schedule crossing the limb boundary.

If your consumer already uses a private audited spending build, call `test_metered_oz_wide.prove(args, lean, env, work)` after `build_abi` and `test_metered_oz_spend.audit(test_metered_oz_spend.build(lean, env, work))`. In a freshly checked directory that already ran [the low-limb payment driver](MeteredOZPay.md), call `test_metered_oz_wide.prove_ready(args, lean, env, work)` to reuse its imports. Both accept the same actor arguments as that driver. Use absolute paths, private build outputs and trusted proof sources. Neither interface validates arbitrary cached Lean objects.

## Scope and priority

The single-call theorem uses `cairoTesting222`, a public budget of exactly 1,000,000 and a step limit of at least 1,024. The limit bounds the number of instructions. It is not the expected trace length. The token is a u251 address. Payer, recipient and spender are nonzero u251 addresses. Check that the three pairs of physical keys are mutually disjoint. The proof makes no global assumption about mapping keys. Self-transfers have no certificate under this condition.

The sparse prestate must have u251 keys and canonical field values. Supply readable high and low limbs below 2^128 for both balances and, if delegated, for the allowance. Storage uses the VM's ordinary sparse semantics. An absent key reads as zero. The prior event log is arbitrary. The grant owner is the payer. The transfer caller is the payer, and the transfer_from caller is the spender.

| First applicable condition | Constructed outcome | Attempted effects before rollback |
| --- | --- | --- |
| Delegated allowance below the amount | `ERC20: insufficient allowance` | No writes or events |
| Payer balance below the amount | `ERC20: insufficient balance` | A finite delegated call writes the two grant limbs and emits Approval |
| Recipient plus amount at least 2^256 | `u256_add Overflow` | Both payer limbs plus any finite grant writes and Approval |
| Otherwise | Success with `[1]` | Commit the two balance pairs and Transfer, plus any finite grant writes and Approval |

A full 2^256 − 1 allowance bypasses deduction. A smaller allowance with a low word of 2^128 − 1 is still finite. Zero payments are permitted. Every constructed refusal restores the full world. The exact first reason and attempted writes above describe the constructed path. `refusal` also rules out success and proves rollback on **every** accepted alternative witness. On funded inputs, `success` proves agreement on the complete poststate among successes. It leaves open whether some alternative accepted witness could panic. No uniqueness of private memory, step count, gas or arbitrary panic reasons is claimed.

## Consume the proof

Import [MeteredOZWide](MeteredOZWide.lean) for a single call. The formal criterion `Funded` is a conjunction of ordinary integer inequalities on the complete u256 values. There is no hint input. `payable_iff` characterizes the existence of an admitted nonpanic result. `progress` constructs an actual ABI-accepted, VM-checked frame on **every** valid input. `any_success` gives the natural-number transfer and allowance equations on an arbitrary admitted success.

[MeteredOZWideHistory](MeteredOZWideHistory.lean) adds a stronger reusable initial condition `Live`. Both balance pairs and the grant pair must be readable, so the caller can switch between payment modes. Each public order binds the amount and mode. The class, address, payer, recipient, spender, budget and limit of 1,024 remain fixed. `generate` builds ordinary `MeteredHistory.Action` rows and `history_progress` gives an accepting `MeteredHistory.run` for every finite schedule. `history` accepts different private traces and statuses. It proves that the final state can be used again and accounts for the actual successes. The first argument of `debits` selects all successful amounts or only successful delegated amounts.

```lean
import MeteredOZWideHistory

open CairoVM.Contracts.Metered MeteredOZ.Wide
open MeteredOZ.Pay (Actors)
open MeteredOZ.Spend (amountAt)

example {a : Actors} {s t : World} {cls : Class} {table : MeteredOZ.Spend.Table}
    {xs : MeteredOZ.Wide.Index} {orders : List Order} {rows : List MeteredHistory.Action}
    (cert : certified table cls a xs) (start : Live a s)
    (matched : List.Forall₂ (Order.matches a) orders rows)
    (run : MeteredHistory.run cls table a.token.val s rows = some t)
    (finite : amountAt s a.authority ≠ 2^256-1) :
    Live a t ∧ debits true orders rows ≤ amountAt s a.authority := by
  have checked := history cert start matched run
  have budget := checked.authority
  rw [if_neg finite] at budget
  exact ⟨checked.live, by omega⟩

#print axioms MeteredOZ.Wide.payable_iff
#print axioms MeteredOZ.Wide.refusal
#print axioms MeteredOZ.Wide.history_progress
#print axioms MeteredOZ.Wide.history
```

The history scope excludes reapproval, third-party actors and calls to other contracts. Conservation is for these two balances. The finite allowance bounds the sum of successful delegated payments. It supplies no nonce or duplicate-request protection when funds and allowance permit repeated payments. A zero amount consumes no allowance. For other calls, use the separate [spending laws](MeteredOZSpend.md) with their own hypotheses.

## Why the sample amounts do not limit the proof

The proposer runs each path at chosen limb values and marks candidate varying cells in the segmented memory. These labels are untrusted. [Affine forms](MeteredOZWideAffine.lean) check additions by comparing the constant and every coefficient. [Range facts](MeteredOZWideRanges.lean) use the selected borrow, carry and overflow conditions. This also checks the exact case where a low carry increments an all-ones high sum. The branch and instruction checks then imply VM steps on the original code for all matching inputs. The remaining checks cover the ABI, placed calldata, builtin stops and data, immutable system packets, storage reads, charges, return span and attempted effects. A marker collision can make a different actor tuple unsupported. Failed certification is not an economic refusal.

The controls reject an omitted instruction, malformed range word, wrong carry and missing syscall. The edge run also rejects changed high amount, caller, status, gas, limit, stale grant, invalid high storage limb, a committed failed debit and reversed stale history.
