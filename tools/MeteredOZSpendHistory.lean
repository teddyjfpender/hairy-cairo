import MeteredOZSpend

/-! Account for any finite accepted spending history. A caller can audit
a finite grant through intervening unrelated writes and failed requests.
Reapproval at that slot starts a new accounting period. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredHistory

namespace MeteredOZ.Spend

/-- Count storage write requests, including a failed attempt to write zero.
A failed read carries no value. Neither kind of failure changes storage. -/
def attemptedWrites (ops : List Op) : Nat :=
  (ops.filterMap Op.key).length + ops.countP fun op =>
    match op with
    | .storageFailure _ _ (some _) => true
    | _ => false

/-- Count event syscalls. Only a successful syscall yields a publication,
and a later panic still rolls back that tentative event. -/
def attemptedEvents (ops : List Op) : Nat :=
  (ops.filterMap Op.publication).length + ops.countP fun op =>
    match op with
    | .eventFailure .. => true
    | _ => false

/-- The actual status is an observation, not an input deciding VM success. -/
structure Report where
  caller : Nat
  command : Command
  panic : Bool

def Report.matches (v : Report) (a : Action) : Prop :=
  a.input.caller = v.caller ∧ a.entry = v.command.entry ∧
  a.input.args = v.command.args ∧ a.result.outcome.panic = v.panic

def Report.next (s : World) (v : Report) : Option World :=
  if v.panic then some s else v.command.decision s v.caller

def settleReports : World → List Report → Option World
  | s, [] => some s
  | s, v :: vs => (v.next s).bind (fun t => settleReports t vs)

variable {cls : Class} {table : Table} {owner k : Nat} {s t : World} {v : Report}
  {a : Action} {vs : List Report} {as : List Action}

/-- This is a complete poststate equality for a list whose public
arguments and observed panic bits are bound to actual checked frames. -/
theorem history (image : target table cls) (reports : List.Forall₂ Report.matches vs as)
    (executed : run cls table owner s as = some t) : settleReports s vs = some t := by
  induction reports generalizing s with
  | nil => exact executed
  | @cons v a vs as matched _ ih =>
    rw [run] at executed
    split at executed
    · rename_i ok
      obtain ⟨who,entry,args,panic⟩ := matched
      have receipt := (Bool.and_eq_true_iff.mp ok).2
      rw [entry] at receipt
      let q := a.input.request cls owner s
      have decision : v.next s = some a.result.after := by
        unfold Report.next
        rcases all_witnesses (q := q) (c := v.command) image args receipt with failed | done
        · rw [← panic,failed.1,failed.2.1]; rfl
        · rw [← panic,done.1,← who]; exact done.2.2
      rw [settleReports,decision]
      exact ih executed
    · contradiction

theorem Report.frame (h : v.next s = some t) (away : k ∉ v.command.keys v.caller) :
    t.get k = s.get k := by
  unfold Report.next at h
  split at h
  · cases h; rfl
  exact decision_frame h away

theorem untouched (ok : settleReports s vs = some t)
    (away : ∀ v ∈ vs, k ∉ v.command.keys v.caller) : t.get k = s.get k := by
  induction vs generalizing s with
  | nil => cases ok; rfl
  | cons v vs ih =>
    obtain ⟨u,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact (ih rest (fun x hx => away x (List.mem_cons_of_mem _ hx))).trans
      (v.frame step (away _ List.mem_cons_self))

theorem supply_preserved (image : target table cls) (reports : List.Forall₂ Report.matches vs as)
    (executed : run cls table owner s as = some t)
    (layout : ∀ v ∈ vs, supplyKey ∉ v.command.keys v.caller ∧
      supplyKey+1 ∉ v.command.keys v.caller) :
    t.get supplyKey = s.get supplyKey ∧ t.get (supplyKey+1) = s.get (supplyKey+1) := by
  have reached := history image reports executed
  exact ⟨untouched reached (fun _ h => (layout _ h).1),untouched reached (fun _ h => (layout _ h).2)⟩

/-- A charged period may contain unrelated operations, any panics and
successful transfers from this payer by this spender. These steps must
leave both grant cells clear of overlapping balance writes. -/
inductive Period (payer : Account) (spender : Nat) : Report → Nat → Prop where
  | failed (caller c) : Period payer spender ⟨caller,c,true⟩ 0
  | elsewhere (caller : Nat) (c : Command)
      (lo : grant payer.val spender ∉ c.keys caller)
      (hi : grant payer.val spender + 1 ∉ c.keys caller) :
      Period payer spender ⟨caller,c,false⟩ 0
  | debit (b : Account) (n : Amount)
      (ap : Separate (grant payer.val spender) (balance payer.val))
      (bp : Separate (grant payer.val spender) (balance b.val)) :
      Period payer spender ⟨spender,.transferFrom payer b n,false⟩ n.value

variable {payer : Account} {spender delta : Nat} {charges : List Nat}

theorem period_step (initial : amountAt s (grant payer.val spender) < maximum.value)
    (row : Period payer spender v delta) (ok : v.next s = some t) :
    amountAt t (grant payer.val spender) + delta = amountAt s (grant payer.val spender) := by
  cases row with
  | failed =>
    change some s = some t at ok
    cases ok; rfl
  | elsewhere caller c lo hi =>
    unfold amountAt
    rw [Report.frame ok lo,Report.frame ok hi,Nat.add_zero]
  | debit b n ap bp =>
    change spendDecision s payer.val b.val spender n = some t at ok
    have charge := (spend_ledger ok ap bp).2.1
    rwa [if_neg initial.ne] at charge

theorem period_total (initial : amountAt s (grant payer.val spender) < maximum.value)
    (rows : List.Forall₂ (Period payer spender) vs charges) (ok : settleReports s vs = some t) :
    amountAt t (grant payer.val spender) + charges.sum = amountAt s (grant payer.val spender) := by
  induction rows generalizing s with
  | nil => cases ok; rfl
  | cons row _ ih =>
    obtain ⟨u,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    have first := period_step initial row step
    have tail := ih (s := u) (by omega) rest
    rw [List.sum_cons]
    omega

/-- In particular, a duplicated positive debit that would exhaust this
finite grant cannot be committed twice. No replay protection is assumed
or inferred for a grant large enough to pay twice, or for a zero debit. -/
theorem budget (image : target table cls) (reports : List.Forall₂ Report.matches vs as)
    (executed : run cls table owner s as = some t)
    (initial : amountAt s (grant payer.val spender) < maximum.value)
    (rows : List.Forall₂ (Period payer spender) vs charges) :
    amountAt t (grant payer.val spender) + charges.sum = amountAt s (grant payer.val spender) :=
  period_total initial rows (history image reports executed)

#print axioms history
#print axioms untouched
#print axioms supply_preserved
#print axioms budget
end MeteredOZ.Spend
