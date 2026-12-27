import MeteredOZWideLive
import MeteredHistory

/-! A reusable transfer schedule at one deployment. The caller fixes each
mode and amount in order. Results, hidden cells, hint choices, execution
lengths and statuses are obtained from the checked frames. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredOZ.Spend
open MeteredOZ.Pay (Actors)
open MeteredHistory (Action one run fromEvidence)

namespace MeteredOZ.Wide
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

structure Order where
  delegated : Bool
  amount : Amount

def Order.query (o : Order) (s : World) : Query := ⟨s,o.delegated,o.amount,1024⟩

def Order.input (a : Actors) (o : Order) : MeteredHistory.Input :=
  let c := (o.query ⟨[],[]⟩).command a
  ⟨if o.delegated then a.spender.val else a.payer.val,.external,c.entry.selector,c.args,1000000,1024,false⟩

def Order.matches (a : Actors) (o : Order) (row : Action) : Prop :=
  row.input = o.input a ∧ row.entry = ((o.query ⟨[],[]⟩).command a).entry

def Order.paid (onlyDelegated : Bool) (o : Order) (row : Action) :=
  if row.result.outcome.panic || (onlyDelegated && !o.delegated) then 0 else o.amount.value

def debits (onlyDelegated : Bool) : List Order → List Action → Nat
  | o :: os, r :: rs => o.paid onlyDelegated r + debits onlyDelegated os rs
  | _,_ => 0

structure Accounting (a : Actors) (s t : World) (gross charged : Nat) : Prop where
  live : Live a t
  payer : amountAt t a.source + gross = amountAt s a.source
  recipient : amountAt t a.sink = amountAt s a.sink + gross
  authority : if amountAt s a.authority = 2^256-1 then amountAt t a.authority = 2^256-1
    else amountAt t a.authority + charged = amountAt s a.authority

variable {a : Actors} {s t z : World} {cls : Class} {table : Table} {xs : Index}

private theorem nil (h : Live a s) : Accounting a s s 0 0 :=
  ⟨h,rfl,rfl,by split <;> simp_all⟩

private theorem join {p q r u : Nat} (start : Live a s)
    (first : Accounting a s t p q) (rest : Accounting a t z r u) :
    Accounting a s z (p+r) (q+u) := by
  obtain ⟨_,a1,b1,c1⟩ := first
  obtain ⟨live,a2,b2,c2⟩ := rest
  refine ⟨live,by omega,by omega,?_⟩
  have bound : amountAt s a.authority < 2^256 := by
    have h := start.pairs a.authority (.inr (.inr rfl))
    simp only [readable,decide_eq_true_eq,limb] at h
    unfold amountAt limb
    omega
  split at c1 <;> split at c2 <;> split <;> omega

theorem step (ok : certified table cls a xs) (start : Live a s)
    {o : Order} {r : Action} (binding : o.matches a r) (checked : one cls table a.token.val s r) :
    Accounting a s r.result.after (o.paid false r) (o.paid true r) := by
  let q := o.query s
  have accepted := (Bool.and_eq_true_iff.mp checked).2
  rw [binding.1,binding.2] at accepted
  change MeteredABI.accepts table (q.request a cls) (q.command a).entry r.result r.witness at accepted
  obtain ⟨image,apart,_⟩ := static ok q
  rcases all_witnesses (q := q.request a cls) (c := q.command a) image rfl accepted with
    revert | ⟨paid,_,state⟩
  · simp only [Order.paid,revert.1,Bool.true_or,↓reduceIte,revert.2.1]
    exact nil start
  · obtain ⟨_,left,right,rule⟩ := ledger cls apart state
    have live := after_payment cls apart start state
    simp only [Order.paid,paid,Bool.false_or,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte]
    refine ⟨live,left,right,?_⟩
    change (if o.delegated ∧ amountAt s a.authority ≠ 2^256-1 then
      amountAt r.result.after a.authority + o.amount.value = amountAt s a.authority
      else amountAt r.result.after a.authority = amountAt s a.authority) at rule
    cases mode : o.delegated <;> simp [mode] at rule ⊢ <;> split_ifs at * <;> omega

/-- All accepted histories with these requests preserve reusable inputs
and account exactly for the observed, successful debits. -/
theorem history {orders : List Order} {rows : List Action}
    (ok : certified table cls a xs) (start : Live a s)
    (matching : List.Forall₂ (Order.matches a) orders rows)
    (checked : run cls table a.token.val s rows = some t) :
    Accounting a s t (debits false orders rows) (debits true orders rows) := by
  induction matching generalizing s with
  | nil => cases checked; exact nil start
  | cons binding _ ih =>
    rw [run] at checked
    split at checked
    · rename_i first
      have head := step ok start binding first
      exact join start head (ih head.live checked)
    · contradiction

def generate (cls : Class) (a : Actors) (xs : Index) : World → List Order → List Action
  | _, [] => []
  | w, o::os =>
    let r := fromEvidence (build cls a xs (o.query w))
    r :: generate cls a xs r.result.after os

theorem history_progress (ok : certified table cls a xs) (start : Live a s)
    (orders : List Order) :
    let rows := generate cls a xs s orders
    List.Forall₂ (Order.matches a) orders rows ∧
    ∃ t, run cls table a.token.val s rows = some t ∧
      Accounting a s t (debits false orders rows) (debits true orders rows) := by
  induction orders generalizing s with
  | nil => exact ⟨.nil,s,rfl,nil start⟩
  | cons o os ih =>
    let r := fromEvidence (build cls a xs (o.query s))
    have binding : o.matches a r := ⟨rfl,rfl⟩
    have done := progress ok (valid (q := o.query s) start (Nat.le_refl _))
    have first : one cls table a.token.val s r :=
      Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp done.2.1).1,done.1⟩
    have head := step ok start binding first
    obtain ⟨matching,t,pass,rest⟩ := ih head.live
    refine ⟨.cons binding matching,t,?_,join start head rest⟩
    change run cls table a.token.val s (r :: _) = _
    rwa [run,if_pos first]

#print axioms step
#print axioms history
#print axioms history_progress
end MeteredOZ.Wide
