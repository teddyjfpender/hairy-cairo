# Construct a payment on the original OpenZeppelin ERC20

Given the token, payer, recipient and delegated caller, can a successful payment execute on the metered image? If it cannot, does an actual call panic and restore the ledger? This client constructs a checked execution for either outcome, including a refusal after the two allowance writes and the Approval event. A second theorem rules out any successful witness when the balance or allowance is insufficient.

Use the OpenZeppelin ERC20Upgradeable 4.0.1 Sierra and metered CASM artifacts, Cairo 2.22.0 oracle and pinned VM from [the spending guide](MeteredOZSpend.md). Run in a trusted HC checkout.

```sh
python3 -I -B tools/test_metered_oz_pay.py --class "$CLASS" --casm "$CASM" \
  --oracle "$ORACLE" --vm-root "$VM_ROOT" \
  --token 77 --payer 11 --recipient 22 --spender 33 > payment.json
```

Only consume the JSON after a successful exit. The driver checks the two complete artifacts, including unused code, checks the class projection and compiles the proof modules with axiom audits. `plan.slots` gives the base keys for payer balance, recipient balance and allowance in order. Each high word follows its base. Compare the four addresses, source and artifact hashes, and profile with your intended deployment. No live blockchain identity follows from the filenames or release tag.

If an integration already uses a private audited spending build, call `test_metered_oz_pay.prove(args, lean, env, work)` after `build_abi` and `test_metered_oz_spend.audit(test_metered_oz_spend.build(lean, env, work))`. Supply absolute paths as `args.source`, `args.casm`, `args.oracle` and canonical decimal strings as `args.token`, `args.payer`, `args.recipient`, `args.spender`. The new modules reuse the [approval](MeteredOZApproval.md) support library.

## What to check

* The addresses are u251 values. The payer, recipient and spender must be nonzero. The six storage keys above must be pairwise distinct. Check them for this tuple. There is no assumption of a globally collision-free storage map.
* The profile is `cairoTesting222`. The budget is exactly 1,000,000 gas. A `Query` uses a limit of at least 1,024 steps. The demonstration uses exactly 1,024. Addresses, selectors and gas belong to the request. The direct caller is the payer. The delegated caller is the spender.
* The sparse prestate has u251 keys and field values. The event prefix is arbitrary. Both starting balances and the public amount fit u128. A delegated allowance must fit u128 or be exactly the unlimited value 2^256 − 1. A direct payment imposes no width condition on the allowance. A payment may carry into a high balance limb. Before chaining another use of the theorem, check `Query.valid` on the new world.
* `certified table cls a xs` checks the spending target, storage separation and 13 symbolic paths. The proposed `Index` contains private register and memory templates. `ClassRun.call` and `Pilot.propose` suggest them from ordinary calls. The proof checks the proposed paths against the actual code, including the arithmetic, branches, range and Pedersen ports, typed system packets, and final frame. A marker collision or unsupported path can prevent certification. The public theorem quantifies over any index passing this check.

The Lean theorem is conditional on this static check and `Query.valid`. The driver evaluates the check for the pinned image. Importing a theorem or reading the JSON does not supply a kernel proof of a particular `certified` equality, a live prestate, or evidence that a particular transaction ran.

## Use the theorem

Import [MeteredOZPay](MeteredOZPay.lean). For a checked deployment, this client shows that a denied payment restores storage and events even if a different witness is supplied.

```lean
import MeteredOZPay

open CairoVM.Contracts.Metered MeteredOZ.Pay

example {table : MeteredOZ.Spend.Table} {cls : Class} {a : Actors}
    {xs : MeteredOZ.Pay.Index} {q : Query}
    (ok : certified table cls a xs) (valid : q.valid a) (fails : (q.route a).panic) :
    ∀ r w, MeteredABI.accepts table (q.request a cls) (q.command a).entry r w →
      r.after = q.before := by
  intro r w accepted
  exact ((refusal ok valid fails).2.2.2 r w accepted).2.1

#print axioms MeteredOZ.Pay.payable_iff
#print axioms MeteredOZ.Pay.refusal
```

* `progress` constructs a witness accepted by both `MeteredABI.accepts` and `Metered.check`. It specifies the return words, step count, remaining gas and ordered operations for that witness.
* `payable_iff` gives existence of an accepted success exactly when the public route permits it. A short allowance takes priority over an empty balance. The full unlimited allowance bypasses deduction. A finite allowance of 2^128 − 1 still gets charged.
* `success` gives agreement on the entire resulting world among successes. `any_success` gives the natural-number debit, credit and allowance equations for every accepted success. A direct payment leaves the selected allowance unchanged. A finite delegated payment reduces it by exactly the amount. Unlimited approval remains unchanged.
* `refusal` exhibits the exact financial panic. Any accepted witness for this refusal must have a replayable attempted journal, a panic bit in immutable memory and complete rollback. `late_rollback` identifies the constructed grant writes and Approval event discarded on insufficient funds.
* Alternative accepted witnesses may panic even on a payable input as far as this result establishes. Gas, step count, full trace and panic reason are specified for the constructed witness. No uniqueness result for these across arbitrary accepted witnesses is claimed.

## Test boundaries

The examples in `plan.branches` use a second set of values for each path. They compare the constructed receipts and successor registers with fresh runs of the original class. The checks include zero, both shortage reasons, carry into a high limb, and the full unlimited allowance. For the default addresses, a finite allowance of 2^128 − 1 adds a high-limb check costing one step and 90 gas relative to an ordinary finite allowance on the same successful path. Negative controls change the caller, allowance, high amount, status, trace limit and charge, try to keep a failed debit and damage the symbolic instruction and range witnesses.

`plan.outside_progress_domain` contains three **individual** delegated executions with amount 2^128. One spends the exact allowance and balance. One lacks a single unit of allowance. The last lacks a single unit of balance. The driver checks the receipts and rejects these openings or amounts from the universal progress family. The [all-witness spending laws](MeteredOZSpend.md) remain useful on wider accepted calls. The result here leaves arbitrary high limbs, low-gas progress, self-transfers, authenticated signatures, and deployment or network equivalence open.
