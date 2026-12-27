# Reuse metered ERC20 witnesses after storage changes

When a token call is already checked, decide whether another valid world can reuse the same private trace. Keep the class, method, caller, arguments, budget, step bound, memory, attempted effects, steps and outcome fixed. Recompute the committed state. This is useful for testing changed prior transactions or rechecking a batch. It does not find a different execution when an old witness no longer applies.

## Run the example

Use the original OpenZeppelin ERC20Upgradeable 4.0.1 release, compiler oracle and VM setup in [the spending guide](MeteredOZSpend.md). From the HC root run

```sh
python3 -I -B tools/test_metered_oz_reuse.py --class "$CLASS" --casm "$CASM" \
  --oracle "$ORACLE" --vm-root "$VM_ROOT"
```

The command checks the pinned artifacts, spending proof dependencies, the additional theorem audits and a seven-call demonstration. Approval replaces an earlier grant. The owner starts with ten tokens. The delegate spends four and a retry fails. A direct transfer of one and a larger approval follow. An attempted spend of 42 fails after the allowance writes and Approval event. Neither takes effect. A final debit of five succeeds.

The output lists the four initial balance slots needed by the entire checked history. The initial grant, unrelated balances and previous events can change. The example actually changes them and runs the same witnesses again. It refuses changed live payer and recipient balances. It also checks that the early allowance failure alone depends on the grant but has no need to see the payer's balance.

## Reuse in Lean

Import `MeteredOZReuseHistory` and open `MeteredOZ.Reuse`. For any accepted `MeteredABI.accepts` frame, [`frame_iff`](MeteredOZReuse.lean) characterizes acceptance on a valid replacement state in terms of `reads`. A key contributes if it is read before the frame writes it. It still contributes when the frame ultimately fails. The result recalculates `close` so even provisional reads must match.

For the pinned entries, [`success_iff`](MeteredOZReusePayment.lean) replaces this private footprint with `required caller command` computed from the original public request alone. Approval success works on all valid worlds. Transfer success needs the two balances. Delegated transfer success needs both balances and the grant, including its high limb even for unlimited authority. The theorem requires a checked original success, exact arguments and the same class obligations as [the spending law](MeteredOZSpend.md). Its `conserved` corollary relates the two balances, total supply and amount to the checked delegated execution under explicit storage separation.

For a history, call `issue replacement actions`. [`history_iff`](MeteredOZReuseHistory.lean) equates successful reissue and `MeteredHistory.run` with exact agreement on `needed actions`. Committed assignments remove later input dependencies. Provisional assignments do not. The receipt and world for each reissued call change only as the verified journal dictates. Old events are preserved. The result is for one deployment and closed calls. It does not supply approval signatures, prove arbitrary new calls live or process a different class.
