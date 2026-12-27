import MeteredOZMixedProgress

/-! A consumer can prove that an old grant cannot authorize a debit after
a cut, using only the public prefix, status bits and the receipt in question.
The suffix can contain unrelated calls accepted by the same history checker. -/
open CairoVM.Contracts.Metered
open MeteredHistory (Action run atIndex)
open MeteredOZ.Pay (Actors)
open MeteredOZ.Spend
open MeteredOZ.Wide (Live Order)

namespace MeteredOZ.Mixed

variable {table : Table} {cls : Class} {a : Actors} {s t : World}
  {past : List Call} {rows rest : List Action} {r : Action} {o : Order}

/-- Recover the actual point-of-use state and the grant for this occurrence,
even if the same delegated call appears several times in the history. -/
theorem at_debit (image : target table cls) (apart : a.separate) (start : Live a s)
    (prefix_calls : List.Forall₂ (Call.matches a) past rows)
    (debit_call : Call.matches a (.pay o) r)
    (checked : run cls table a.token.val s (rows ++ r :: rest) = some t) :
    ∃ u, run cls table a.token.val s rows = some u ∧
      fold (observe a s) past (rows.map committed) = some (observe a u) ∧ Effect a u (.pay o) r := by
  obtain ⟨u,pre,one,_⟩ := atIndex checked
  obtain ⟨live,_,agree,_⟩ := history image apart start prefix_calls pre
  exact ⟨u,pre,agree,step image apart live debit_call one⟩

/-- A successful delegated payment never uses more than the allowance
calculated from the public prefix. No initial plan certificate is needed. -/
theorem covered (image : target table cls) (apart : a.separate) (start : Live a s)
    (prefix_calls : List.Forall₂ (Call.matches a) past rows)
    (debit_call : Call.matches a (.pay o) r)
    (checked : run cls table a.token.val s (rows ++ r :: rest) = some t)
    (delegated : o.delegated) (success : r.result.outcome.panic = false) :
    ∃ f, fold (observe a s) past (rows.map committed) = some f ∧ o.amount.value ≤ f.allowance := by
  obtain ⟨u,_,agree,effect⟩ := at_debit image apart start prefix_calls debit_call checked
  exact ⟨observe a u,agree,authorized effect delegated success⟩

/-- Prove that a claimed debit must revert by evaluating just the public
prefix. The complete prior world, including events, is preserved. -/
theorem exhausted {f : Funds} (image : target table cls) (apart : a.separate) (start : Live a s)
    (prefix_calls : List.Forall₂ (Call.matches a) past rows)
    (debit_call : Call.matches a (.pay o) r)
    (checked : run cls table a.token.val s (rows ++ r :: rest) = some t)
    (delegated : o.delegated) (computed : fold (observe a s) past (rows.map committed) = some f)
    (short : f.allowance < o.amount.value) :
    r.result.outcome.panic = true ∧ run cls table a.token.val s rows = some r.result.after := by
  obtain ⟨u,pre,agree,effect⟩ := at_debit image apart start prefix_calls debit_call checked
  cases Option.some.inj (computed.symm.trans agree)
  cases status : r.result.outcome.panic with
  | false => exact (Nat.not_le_of_lt short (authorized effect delegated status)).elim
  | true => exact ⟨rfl,by rw [effect.rollback status,pre]⟩

#print axioms at_debit
#print axioms covered
#print axioms exhausted
end MeteredOZ.Mixed
