import MeteredOZWideHistory

/-! Mixed approval and payment accounting. The independent model sees
three natural numbers, the public calls and their observed success bits.
It does not inspect a journal or replay a witness. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredHistory (Action one run)
open MeteredOZ.Spend
open MeteredOZ.Pay (Actors positions)
open MeteredOZ.Wide (Live Order)

namespace MeteredOZ.Mixed

/-- The three two-limb values at the fixed deployment. -/
structure Funds where
  payer : Nat
  recipient : Nat
  allowance : Nat
  deriving DecidableEq, Repr

/-- Read the tracked physical cells. -/
def observe (a : Actors) (s : World) : Funds :=
  ⟨amountAt s a.source,amountAt s a.sink,amountAt s a.authority⟩

/-- Approval gas is public. Payments use the full-width payment profile. -/
inductive Call where
  | approve (value : Amount) (budget : Nat)
  | pay (order : Order)

/-- Bind caller, selector, calldata, gas, step limit, context and typed entry. -/
def Call.matches (a : Actors) : Call → Action → Prop
  | .approve n gas, r =>
    r.input = ⟨a.payer.val,.external,approveEntry.selector,data a.spender.val n,gas,1024,false⟩ ∧
    r.entry = approveEntry
  | .pay o, r => o.matches a r

/-- The observation extracted from a receipt. -/
def committed (r : Action) : Bool := !r.result.outcome.panic

/-- A debit is permitted only by the *current* grant, balance and credit capacity.
Approval has no arithmetic precondition. This is independent of available gas. -/
def allowed (f : Funds) : Call → Bool
  | .approve .. => true
  | .pay o => decide ((o.delegated → o.amount.value ≤ f.allowance) ∧
      o.amount.value ≤ f.payer ∧ f.recipient + o.amount.value < 2^256)

/-- Arithmetic update on a successful, permitted call. -/
def update (f : Funds) : Call → Funds
  | .approve n _ => {f with allowance := n.value}
  | .pay o => ⟨f.payer - o.amount.value, f.recipient + o.amount.value,
      if o.delegated ∧ f.allowance ≠ 2^256 - 1 then f.allowance - o.amount.value else f.allowance⟩

/-- Reject mismatched lengths and any claim of an unauthorized committed payment. -/
def fold : Funds → List Call → List Bool → Option Funds
  | f, [], [] => some f
  | f, c::cs, true::rest => if allowed f c then fold (update f c) cs rest else none
  | f, _::cs, false::rest => fold f cs rest
  | _, _, _ => none

/-- Local obligations at the actual state immediately before a checked call. -/
structure Effect (a : Actors) (s : World) (c : Call) (r : Action) : Prop where
  live : Live a r.result.after
  rollback : r.result.outcome.panic = true → r.result.after = s
  paid : r.result.outcome.panic = false →
    r.result.outcome.words = [1] ∧ allowed (observe a s) c ∧
    observe a r.result.after = update (observe a s) c

/-- Each individual receipt is accounted for at the preceding receipt's world. -/
def Steps (a : Actors) : World → List Call → List Action → Prop
  | _, [], [] => True
  | s, c::cs, r::rs => Effect a s c r ∧ Steps a r.result.after cs rs
  | _, _, _ => False

variable {a : Actors} {s t : World} {cls : Class} {table : Table}
  {o : Order} {c : Call} {r : Action} {cs : List Call} {rs : List Action}

/-- An admitted approval sets exactly the active grant and preserves both balances. -/
theorem replacement {n : Amount} {gas : Nat} (apart : a.separate) (start : Live a s)
    (paid : grantDecision s a.payer.val a.spender.val n.value = some t) :
    Live a t ∧ observe a t = update (observe a s) (.approve n gas) := by
  obtain ⟨left,right,_⟩ := positions apart
  rw [a.grant_key] at left right
  constructor
  · obtain ⟨_,_,small,rfl⟩ := grant_ok paid
    exact (start.store apart (.inr (.inr a.grant_key.symm)) small).log _ _ _ _
  · simp only [observe,update,a.grant_key,grant_amount paid,grant_away paid left,grant_away paid right]

/-- The payment proof yields the grant and both balance equations for the simple model. -/
theorem debit (h : Wide.Ledger a (o.query s) t) :
    observe a t = update (observe a s) (.pay o) := by
  change amountAt t a.source + o.amount.value = amountAt s a.source ∧
    amountAt t a.sink = amountAt s a.sink + o.amount.value ∧
    (if o.delegated ∧ amountAt s a.authority ≠ 2^256-1 then
      amountAt t a.authority + o.amount.value = amountAt s a.authority
      else amountAt t a.authority = amountAt s a.authority) at h
  obtain ⟨left,right,quota⟩ := h
  simp only [observe,update,Funds.mk.injEq]
  refine ⟨by omega,right,?_⟩
  split at quota <;> split <;> first | contradiction | omega

private theorem reverted (start : Live a s) (failed : r.result.outcome.panic = true)
    (rolled : r.result.after = s) : Effect a s c r :=
  ⟨rolled.symm ▸ start,fun _ => rolled,fun h => by rw [h] at failed; contradiction⟩

/-- No premise restricts the assigned memory, panic bits or hint choices beyond acceptance. -/
theorem step (image : target table cls) (apart : a.separate) (start : Live a s)
    (matching : c.matches a r) (ok : one cls table a.token.val s r) : Effect a s c r := by
  have h := (Bool.and_eq_true_iff.mp ok).2
  cases c with
  | approve n gas =>
    have bind := matching
    rw [bind.1,bind.2] at h
    let q : Approval.Query := ⟨s,a.token,n,gas,1024⟩
    let actors := Approval.Actors.make a.payer a.spender
    rcases all_witnesses (q := q.request actors cls) (c := .approve a.spender n)
        image rfl h with failed | ⟨paid,out,decision⟩
    · exact reverted start failed.1 failed.2.1
    · obtain ⟨live,updated⟩ := replacement (gas := gas) (n := n) apart start decision
      exact ⟨live,fun e => by rw [e] at paid; contradiction,fun _ => ⟨out,rfl,updated⟩⟩
  | pay order =>
    rw [matching.1,matching.2] at h
    let q := order.query s
    rcases all_witnesses (q := q.request a cls) (c := q.command a)
        image rfl h with failed | ⟨paid,out,decision⟩
    · exact reverted start failed.1 failed.2.1
    · obtain ⟨funded,ledger⟩ := Wide.ledger (q := q) cls apart decision
      exact ⟨Wide.after_payment (q := q) cls apart start decision,
        fun e => by rw [e] at paid; contradiction,
        fun _ => ⟨out,decide_eq_true funded,debit ledger⟩⟩

/-- Every delegated success is covered by the grant at the point of use,
even when an earlier approval was replaced, reverted, or unlimited. -/
theorem authorized (h : Effect a s (.pay o) r) (delegated : o.delegated)
    (success : r.result.outcome.panic = false) :
    o.amount.value ≤ amountAt s a.authority := by
  have ok := (h.paid success).2.1
  rw [allowed,decide_eq_true_eq] at ok
  exact ok.1 delegated

/-- One step cannot change the joint balance of the two parties. -/
theorem conserved (h : Effect a s c r) :
    amountAt r.result.after a.source + amountAt r.result.after a.sink =
      amountAt s a.source + amountAt s a.sink := by
  cases panic : r.result.outcome.panic with
  | true => rw [h.rollback panic]
  | false =>
    obtain ⟨_,ok,after⟩ := h.paid panic
    change (observe a r.result.after).payer + (observe a r.result.after).recipient =
      (observe a s).payer + (observe a s).recipient
    rw [after]
    cases c with
    | approve => rfl
    | pay order =>
      rw [allowed,decide_eq_true_eq] at ok
      simp only [update]
      omega

/-- Every accepted mixed history agrees with the independent public fold.
There is no progress, static plan or honest hint premise here. -/
theorem history (image : target table cls) (apart : a.separate) (start : Live a s)
    (matching : List.Forall₂ (Call.matches a) cs rs)
    (checked : run cls table a.token.val s rs = some t) :
    Live a t ∧ Steps a s cs rs ∧
    fold (observe a s) cs (rs.map committed) = some (observe a t) ∧
    amountAt t a.source + amountAt t a.sink = amountAt s a.source + amountAt s a.sink := by
  induction matching generalizing s with
  | nil => cases checked; exact ⟨start,trivial,rfl,rfl⟩
  | @cons call row calls rows binding _ ih =>
    rw [run] at checked
    split at checked
    · rename_i first
      have head := step image apart start binding first
      obtain ⟨live,steps,agree,sum⟩ := ih head.live checked
      refine ⟨live,⟨head,steps⟩,?_,sum.trans (conserved head)⟩
      rw [List.map_cons,committed]
      cases panic : row.result.outcome.panic with
      | true =>
        rw [head.rollback panic] at agree
        exact agree
      | false =>
        obtain ⟨_,ok,after⟩ := head.paid panic
        rw [after] at agree
        simp only [Bool.not_false,fold,ok,↓reduceIte]
        exact agree
    · contradiction

#print axioms replacement
#print axioms debit
#print axioms step
#print axioms authorized
#print axioms conserved
#print axioms history
end MeteredOZ.Mixed
