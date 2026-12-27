import MeteredOZPayProgress

/-! Client contracts. Success debits and credits the public accounts,
charges only a finite delegated authority and agrees with the complete
sequential ledger. Refusals have genuine metered executions, and no
other accepted witness can commit. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredPayment.Progress
open MeteredOZ.Spend

namespace MeteredOZ.Pay
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {table : Table} {cls : Class} {a : Actors} {xs : Index} {q : Query}

theorem positions (apart : a.separate) :
    Separate a.authority a.source ∧ Separate a.authority a.sink ∧ Separate a.source a.sink := by
  have cells := of_decide_eq_true (Bool.and_eq_true_iff.mp apart).2
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at cells
  unfold Separate
  omega

def Ledger (a : Actors) (q : Query) (t : World) : Prop :=
  let allowance := amountAt q.before a.authority
  amountAt t a.source + q.amount.val = amountAt q.before a.source ∧
  amountAt t a.sink = amountAt q.before a.sink + q.amount.val ∧
  if q.delegated then
    q.amount.val ≤ allowance ∧
    if allowance = 2^256-1 then amountAt t a.authority = allowance
    else amountAt t a.authority + q.amount.val = allowance
  else amountAt t a.authority = allowance

theorem ledger {t : World} (cls : Class) (apart : a.separate)
    (paid : (q.command a).decision q.before (q.request a cls).ctx.caller = some t) :
    Ledger a q t := by
  obtain ⟨ap,bp,ab⟩ := positions apart
  let n : Amount := ⟨q.amount,⟨0,by decide⟩⟩
  have amount : n.value = q.amount.val := by simp [n,Amount.value]
  have top : maximum.value = 2^256-1 := by decide
  rw [a.grant_key,a.from_key] at ap
  rw [a.grant_key,a.to_key] at bp
  rw [a.from_key,a.to_key] at ab
  unfold Ledger
  rw [a.from_key,a.to_key,a.grant_key]
  by_cases delegated : q.delegated
  · have z : spendDecision q.before a.payer.val a.recipient.val a.spender.val n = some t := by
      simpa only [Query.command,Query.request,delegated,↓reduceIte,Command.decision] using paid
    obtain ⟨enough,grant,_,both⟩ := spend_ledger z ap bp
    obtain ⟨left,right⟩ := both ab
    simp only [amount,top] at enough grant left right
    simp only [delegated,↓reduceIte]
    exact ⟨left,right,enough,by split <;> simp_all only [↓reduceIte]⟩
  · have z : sendDecision q.before a.payer.val a.recipient.val n = some t := by
      simpa only [Query.command,Query.request,delegated,↓reduceIte,Command.decision] using paid
    obtain ⟨left,right⟩ := send_balances z ab
    rw [amount] at left right
    refine ⟨left,right,?_⟩
    rw [if_neg delegated]
    obtain ⟨_,_,_,_,_,_,eq⟩ := send_ok z
    rw [eq]
    exact (set_away _ _ bp.symm).trans (set_away _ _ ap.symm)

/-- Authorization and the payer's funds bound every success on this
deployment, even if the challenger supplies a different private trace. -/
theorem any_success (ok : certified table cls a xs) {r : Receipt} {w : Witness}
    (accepted : MeteredABI.accepts table (q.request a cls) (q.command a).entry r w)
    (paid : r.outcome.panic = false) : Ledger a q r.after := by
  obtain ⟨image,apart,_⟩ := static ok q
  exact ledger cls apart (successful (q := q.request a cls) (c := q.command a)
    image rfl accepted paid).2

theorem cannot_pay (apart : a.separate) (valid : q.valid a) (failed : (q.route a).panic)
    (cls : Class) : (q.command a).decision q.before (q.request a cls).ctx.caller = none := by
  obtain ⟨_,opened,_⟩ := Query.prepare valid
  obtain ⟨_,finite,_,debit,allowance⟩ := q.selected a
  cases h : (q.command a).decision q.before (q.request a cls).ctx.caller with
  | none => rfl
  | some t =>
    obtain ⟨balance,_,limit⟩ := ledger cls apart h
    by_cases quota : q.route a = .quota
    · have ordinary : (q.route a).finite := by rw [quota]; rfl
      have delegated := (finite ordinary).1
      have short := (allowance ordinary).mpr quota
      rw [if_pos delegated] at limit
      have enough := limit.1
      rw [amountAt,(opened.finite ordinary).2,Nat.mul_zero,Nat.add_zero] at enough
      exact False.elim (Nat.not_le.mpr short enough)
    · have poor := (debit quota).mpr failed
      rw [amountAt,amountAt,opened.payer.2,Nat.mul_zero,Nat.add_zero] at balance
      omega

/-- The exact constructed panic and a universal impossibility result
for the same caller, prestate, amount, class and gas. -/
theorem refusal (ok : certified table cls a xs) (valid : q.valid a)
    (failed : (q.route a).panic) :
    let req := q.request a cls
    let ev := build cls a xs q
    MeteredABI.accepts table req (q.command a).entry ev.result ev.witness ∧
    ev.result.outcome = ⟨true,[(q.route a).answer]⟩ ∧ ev.result.after = q.before ∧
    ∀ r w, MeteredABI.accepts table req (q.command a).entry r w →
      RolledBack req (q.command a) r w := by
  obtain ⟨image,apart,_⟩ := static ok q
  have no := cannot_pay apart valid failed cls
  have forced := fun r w h => denied (q := q.request a cls) (c := q.command a)
    (r := r) (w := w) image rfl h no
  obtain ⟨ev,_,out,_⟩ := progress ok valid
  rw [failed] at out
  exact ⟨ev,out,(forced _ _ ev).2.1,forced⟩

/-- Successful execution exists exactly when the public route permits
it. The reverse implication quantifies over arbitrary private traces. -/
theorem payable_iff (ok : certified table cls a xs) (valid : q.valid a) :
    (∃ r w, MeteredABI.accepts table (q.request a cls) (q.command a).entry r w ∧
      r.outcome.panic = false) ↔ (q.route a).panic = false := by
  constructor
  · rintro ⟨r,w,h,yes⟩
    cases branch : (q.route a).panic with
    | false => rfl
    | true =>
      have failed := ((refusal ok valid branch).2.2.2 r w h).1
      exact Bool.noConfusion (failed.symm.trans yes)
  · intro yes
    exact ⟨_,_,(progress ok valid).1,yes⟩

/-- A finite delegated debit can complete both writes and stage the
event before the payer's balance is checked. Rejecting the transfer
discards precisely those tentative effects. -/
theorem late_rollback (ok : certified table cls a xs) (valid : q.valid a)
    (late : q.route a = .rollback) :
    let ev := build cls a xs q
    MeteredABI.accepts table (q.request a cls) (q.command a).entry ev.result ev.witness ∧
    ev.result.ops.filterMap Op.key = [a.authority,a.authority+1] ∧
    ev.result.ops.filterMap Op.publication =
      [([approved,a.payer.val,a.spender.val],[q.before.get a.authority-q.amount.val,0])] ∧
    ev.result.outcome = ⟨true,[ascii "ERC20: insufficient balance"]⟩ ∧
    ev.result.after = q.before := by
  have failed : (q.route a).panic := by rw [late]; rfl
  obtain ⟨ev,out,prior,_⟩ := refusal ok valid failed
  rw [late] at out
  have fit := (Query.prepare valid).1
  have le : (q.values a).amount ≤ (q.values a).grant :=
    Nat.le_of_not_lt (fun h => by
      have e := (fit.allowance (by change (q.route a).finite = true; rw [late]; rfl)).mp h
      change q.route a = .quota at e
      rw [late] at e
      contradiction)
  have small : (q.values a).grant - (q.values a).amount < feltModulus :=
    (Nat.sub_le _ _).trans_lt (fit.ready.grant.trans (by decide))
  have word : Part.value (q.values a) .remainder = q.before.get a.authority - q.amount.val := by
    rw [Part.value,diff_nat le]
    simp only [Felt.ofNat,Nat.mod_eq_of_lt small]
    simp [Query.values,late,Route.finite]
  refine ⟨ev,?_,?_,out,prior⟩
  · simp only [build,Plan.receipt,Plan.ops,Plan.packets,pick,Query.branch,late]
    rfl
  · rw [← word]
    simp only [build,Plan.receipt,Plan.ops,Plan.packets,pick,Query.branch,late]
    rfl

#print axioms payable_iff
#print axioms late_rollback
#print axioms positions
#print axioms ledger
#print axioms any_success
#print axioms cannot_pay
#print axioms refusal
end MeteredOZ.Pay
