import MeteredOZReuse

/-! For successful spending, compute the necessary and sufficient read
set from public inputs. Approval has no read dependency. Both payment
methods read the balances, including a self-payment. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredOZ.Spend

namespace MeteredOZ.Reuse

def required (caller : Nat) : Command → List Nat
  | .approve .. => []
  | c => c.keys caller

variable {s t u : World} {ks : List Nat} {q : Request} {r : Receipt} {w : Witness}
  {table : Table} {c : Command} {k a b spender : Nat} {n : Amount}

private theorem before_pair :
    Same s t (k :: (k+1) :: (ks.filter (· != k+1)).filter (· != k)) ↔
    Same s t (k :: (k+1) :: ks) := by
  simp only [same_cons]
  refine and_congr_right (fun lo => and_congr_right (fun hi => ?_))
  constructor
  · intro eq j mem
    by_cases left : j = k
    · exact left.symm ▸ lo
    by_cases right : j = k+1
    · exact right.symm ▸ hi
    exact eq j (by simp [mem,left,right])
  · intro eq j mem
    exact eq j (List.mem_filter.mp (List.mem_filter.mp mem).1).1

theorem balance_reads (gas : Nat → Nat) (p : Nat) (update : Change n) :
    Same s t (reads (update.ops gas p a b)) ↔
    Same s t (pairKeys (balance a) ++ pairKeys (balance b)) := by
  simp only [Change.ops,takeOps,giveOps,readsAt,writesAt,publish,List.cons_append,
    List.nil_append,reads,List.filter_nil]
  exact before_pair

theorem delegated_reads (gas : Nat → Nat) (fee : Charge n spender) (update : Change n) :
    Same s t (reads (fee.ops gas a ++ update.ops gas fee.stop a b)) ↔
    Same s t (pairKeys (grant a spender) ++ pairKeys (balance a) ++ pairKeys (balance b)) := by
  have tail (p : Nat) :=
    balance_reads (s := s) (t := t) (a := a) (b := b) gas p update
  cases fee with
  | paid old new ne sub valid =>
    simp only [Charge.ops,readsAt,permitOps,writesAt,publish,List.cons_append,List.nil_append,reads]
    rw [before_pair]
    simp only [pairKeys,List.cons_append,List.nil_append,same_cons]
    simp only [pairKeys,List.cons_append,List.nil_append,same_cons] at tail
    rw [tail]
  | free =>
    simp only [Charge.ops,readsAt,pairKeys,List.cons_append,List.nil_append,reads,same_cons]
    simp only [pairKeys,List.cons_append,List.nil_append,same_cons] at tail
    rw [tail]

theorem same_success (image : target table q.cls) (args : q.args = c.args)
    (original : MeteredABI.accepts table q c.entry r w) (success : r.outcome.panic = false) :
    Same q.before t (reads r.ops) ↔ Same q.before t (required q.ctx.caller c) := by
  simp only [target,Bool.and_eq_true] at image
  obtain ⟨⟨⟨_,single⟩,approval⟩,delegated⟩ := image
  cases c with
  | transfer b n =>
    obtain ⟨_,_,_,gas,update,ops⟩ := transfer_journal single args b.isLt original success
    rw [ops]
    exact balance_reads gas 5 update
  | approve b n =>
    obtain ⟨_,_,_,gas,ops⟩ := approve_journal approval args b.isLt original success
    rw [ops]
    rfl
  | transferFrom a b n =>
    obtain ⟨_,_,_,gas,fee,update,ops⟩ :=
      transfer_from_journal delegated args a.isLt b.isLt original success
    rw [ops]
    exact delegated_reads gas fee update

/-- This public test is exact for a fixed checked success. All metadata,
private cells, system operations, gas and steps stay fixed. Only the
incoming world and resulting world may change. -/
theorem success_iff (image : target table q.cls) (args : q.args = c.args)
    (original : MeteredABI.accepts table q c.entry r w) (success : r.outcome.panic = false)
    (valid : Valid t) :
    (∃ u, MeteredABI.accepts table {q with before := t} c.entry {r with after := u} w ∧
      c.decision t q.ctx.caller = some u) ↔
    Same q.before t (required q.ctx.caller c) := by
  rw [← same_success image args original success,← frame_iff original valid]
  constructor
  · rintro ⟨u,ok,_⟩
    exact ⟨u,ok⟩
  · rintro ⟨u,ok⟩
    exact ⟨u,ok,(successful (q := {q with before := t}) (c := c) image args ok success).2⟩

theorem approval_anywhere (image : target table q.cls) (spender : Account)
    (args : q.args = data spender.val n) (original : MeteredABI.accepts table q approveEntry r w)
    (success : r.outcome.panic = false) (valid : Valid t) :
    ∃ u, MeteredABI.accepts table {q with before := t} approveEntry {r with after := u} w ∧
      grantDecision t q.ctx.caller spender.val n.value = some u :=
  (success_iff (c := .approve spender n) image args original success valid).mpr (by simp [Same,required])

/-- A grant debit changes neither total holdings of the two parties nor
the supply cells under the stated layout conditions. This also applies
to transfer_from with equal payer and recipient. -/
theorem conserved (image : target table q.cls) (a b : Account)
    (args : q.args = dataFrom a.val b.val n)
    (receipt : MeteredABI.accepts table q spendEntry r w) (success : r.outcome.panic = false)
    (ap : Separate (grant a.val q.ctx.caller) (balance a.val))
    (bp : Separate (grant a.val q.ctx.caller) (balance b.val))
    (parties : a = b ∨ Separate (balance a.val) (balance b.val))
    (layout : ∀ j ∈ pairKeys supplyKey, j ∉ (Command.transferFrom a b n).keys q.ctx.caller) :
    amountAt r.after (balance a.val) + amountAt r.after (balance b.val) =
      amountAt q.before (balance a.val) + amountAt q.before (balance b.val) ∧
    amountAt r.after supplyKey = amountAt q.before supplyKey ∧
    n.value ≤ amountAt q.before (grant a.val q.ctx.caller) := by
  let c := Command.transferFrom a b n
  have ok : spendDecision q.before a.val b.val q.ctx.caller n = some r.after :=
    (successful (c := c) image args receipt success).2
  obtain ⟨enough,_,self,separate⟩ := spend_ledger ok ap bp
  refine ⟨?_,?_,enough⟩
  · rcases parties with rfl | disjoint
    · rw [self rfl]
    · obtain ⟨left,right⟩ := separate disjoint
      omega
  · exact congrArg₂ Nat.add (isolated (c := c) image args receipt (layout _ List.mem_cons_self))
      (congrArg (MeteredOZ.Spend.limb * ·) (isolated (c := c) image args receipt
        (layout _ (List.mem_cons_of_mem _ List.mem_cons_self))))

#print axioms balance_reads
#print axioms delegated_reads
#print axioms same_success
#print axioms success_iff
#print axioms approval_anywhere
#print axioms conserved
end MeteredOZ.Reuse
