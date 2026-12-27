import MeteredOZWideDomain

/-! A finite, executable coverage condition. Failed allowance and balance
checks stop before the next decision. A full low grant limb cannot borrow. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment (B)
open MeteredOZ.Spend
open MeteredOZ.Pay (Actors)

namespace MeteredOZ.Wide

def gates : List Gate := [.direct,.unlimited] ++ cuts.map (.finite false) ++
  [.finite true .under,.finite true .equal,.finite true .spare]

def branches := gates.flatMap fun g =>
  (if g.denied then [.under] else cuts).flatMap fun debit =>
    (if debit.denied then [.ok] else rises).map fun credit => Branch.mk g debit credit

private theorem gate_list {x : Data} (small : x.amount.small) (d : Bool) : x.gate d ∈ gates := by
  unfold Data.gate
  split
  · decide
  split
  · decide
  by_cases cap : x.grant.lo = B-1
  · have le : ¬x.grant.lo < x.amount.lo := by have := small.1; omega
    simp only [cap,beq_self_eq_true,cut]
    rw [cap] at le
    simp only [le,↓reduceIte]
    split_ifs <;> decide
  · simp only [beq_eq_false_iff_ne.mpr cap]
    cases cut x.grant x.amount <;> decide

theorem listed {x : Data} (small : x.amount.small) (d : Bool) : x.select d ∈ branches := by
  let g := x.gate d
  let r := if g.denied then Cut.under else cut x.payer x.amount
  have cutAll : ∀ z : Cut, z ∈ cuts := by intro z; cases z <;> decide
  have riseAll : ∀ z : Rise, z ∈ rises := by intro z; cases z <;> decide
  refine List.mem_flatMap.mpr ⟨g,gate_list small d,List.mem_flatMap.mpr ⟨r,?_,
    List.mem_map.mpr ⟨if r.denied then .ok else rise x.recipient x.amount,?_,rfl⟩⟩⟩
  · unfold r
    split <;> simp [cutAll]
  · split <;> simp [riseAll]

theorem finite_spec {x : Data} {u : Branch} (h : Fits u x)
    {last : Bool} {c : Cut} (g : u.gate = .finite last c) :
    (x.grant.lo = B-1 ↔ last) ∧ (last → x.grant.hi ≠ B-1) ∧ cut x.grant x.amount = c := by
  obtain ⟨d,e⟩ := h.gate
  rw [g,Data.gate] at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  rename_i apart
  obtain ⟨rfl,rfl⟩ := Gate.finite.inj e
  simp only [beq_iff_eq,iff_self,ne_eq]
  exact ⟨trivial,fun lo hi => apart ⟨lo,hi⟩,trivial⟩

theorem unlimited_spec {x : Data} {u : Branch} (h : Fits u x)
    (g : u.gate = .unlimited) : x.grant.lo = B-1 ∧ x.grant.hi = B-1 := by
  obtain ⟨d,e⟩ := h.gate
  rw [g,Data.gate] at e
  split at e <;> try contradiction
  split at e <;> first | assumption | contradiction

theorem direct (x : Data) (d : Bool) : (x.select d).gate.directCall = !d := by
  change (x.gate d).directCall = _
  cases d
  · rfl
  · simp only [Data.gate,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    split <;> rfl

theorem prepare {q : Query} {a : Actors} (ok : q.valid a) :
    Fits (q.branch a) (q.data a) ∧ Opening a (q.branch a) q.before (q.data a) ∧
    1024 ≤ q.limit := by
  simp only [Query.valid,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨fuel,cells⟩,payer⟩,dest⟩,grant⟩ := ok
  have read {s : World} {k : Nat} (h : readable s k) : (Pair.get s k).small := by
    unfold readable at h; rw [decide_eq_true_eq] at h; exact h
  refine ⟨⟨⟨q.amount.lo.isLt,q.amount.hi.isLt⟩,read payer,
    read dest,?_,⟨q.delegated,rfl⟩,?_,?_⟩,⟨cells,rfl,rfl,?_⟩,fuel⟩
  · by_cases used : q.delegated
    · simp only [Query.data,used,↓reduceIte]
      exact read (grant.resolve_left (by simp [used]))
    · simp [Query.data,used]
      exact ⟨by decide,by decide⟩
  · intro yes
    simp only [Query.branch,Data.select] at yes ⊢
    rw [if_neg yes]
  · intro yes
    simp only [Query.branch,Data.select] at yes ⊢
    rw [if_neg yes]
  · intro h
    rw [Query.branch,direct] at h
    simp only [Bool.not_eq_true',Bool.not_eq_false] at h
    simp [Query.data,h]

#print axioms listed
#print axioms finite_spec
#print axioms unlimited_spec
#print axioms direct
#print axioms prepare
end MeteredOZ.Wide
