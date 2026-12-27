import MeteredOZPayDomain

/-! Select the charge, rollback or payment path from the public prior
world, distinguishing a maximum low limb from a full unlimited grant. -/
open CairoVM CairoVM.Contracts.Metered MeteredPayment MeteredPayment.Progress
open MeteredOZ.Spend (amountAt)

namespace MeteredOZ.Pay

def branches : List Branch := [
  ⟨.send,false,false⟩,⟨.funds,false,false⟩,
  ⟨.pay,false,false⟩,⟨.quota,false,false⟩,⟨.rollback,false,false⟩,
  ⟨.send,true,false⟩,⟨.pay,true,false⟩,
  ⟨.free,false,false⟩,⟨.unfunded,false,false⟩,⟨.free,true,false⟩,
  ⟨.pay,false,true⟩,⟨.rollback,false,true⟩,⟨.pay,true,true⟩]

namespace Query
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

theorem selected (q : Query) (a : Actors) :
    let r := q.route a
    r.direct = !q.delegated ∧
    (r.finite → q.delegated ∧ amountAt q.before a.authority ≠ 2^256-1) ∧
    (¬r.direct → ¬r.finite → amountAt q.before a.authority = 2^256-1) ∧
    (r ≠ .quota → (q.before.get a.source < q.amount.val ↔ r.panic)) ∧
    (r.finite → (q.before.get a.authority < q.amount.val ↔ r = .quota)) := by
  unfold route
  cases q.delegated <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte]
  all_goals split_ifs <;> simp_all [Route.direct,Route.finite,Route.panic]

theorem listed (q : Query) (a : Actors) : q.branch a ∈ branches := by
  have select := (selected q a).2.2.2.2
  have limit := q.amount.isLt
  unfold branch
  cases e : q.route a <;> simp only [Route.finite,Route.panic,Bool.not_true,Bool.not_false,
    Bool.false_and,Bool.true_and]
  all_goals try
    have less : q.before.get a.authority < q.amount.val :=
      (select (by rw [e]; rfl)).mpr e
    have ne : (q.before.get a.authority == B-1) = false := by simp; omega
    rw [ne]
  all_goals
    cases decide (B ≤ q.before.get a.sink + q.amount.val) <;>
      cases (q.before.get a.authority == B-1) <;> decide

variable {q : Query} {a : Actors}

theorem prepare (ok : q.valid a) :
    Fits (q.branch a) (q.values a) ∧ Opening a (q.branch a) q.before (q.values a) ∧
      1024 ≤ q.limit := by
  obtain ⟨direct,finite,free,debit,allowance⟩ := selected q a
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨fuel,cells⟩,fromSmall,fromHigh⟩,toSmall,toHigh⟩,grant⟩ := ok
  have regular (h : (q.route a).finite) :
      q.before.get a.authority < B ∧ q.before.get (a.authority+1) = 0 := by
    obtain ⟨yes,funded⟩ := finite h
    rcases grant with (no|good)|⟨lo,hi⟩
    · exact Bool.noConfusion (yes.symm.trans no)
    · exact good
    · apply False.elim ∘ funded
      rw [amountAt,lo,hi]
      decide
  have unlimited (d : ¬(q.route a).direct) (f : ¬(q.route a).finite) :
      q.before.get a.authority = B-1 ∧ q.before.get (a.authority+1) = B-1 := by
    have full := free d f
    rcases grant with (no|⟨lo,hi⟩)|good
    · simp [direct,no] at d
    · rw [amountAt,hi,Nat.mul_zero,Nat.add_zero] at full
      rw [full] at lo
      contradiction
    · exact good
  have bound : (q.values a).grant < B := by
    unfold values
    split
    · exact (regular ‹_›).1
    · change 0 < B; decide
  have enough : Ready (q.branch a).path (q.values a) :=
    ⟨bound.trans (by decide),a.token.isLt,show B-1 < 2^251 by decide,
      fromSmall,toSmall,bound,q.amount.isLt,show 1000000 < 2^64 by decide,
      show 52620 ≤ 1000000 by decide,.inl rfl⟩
  refine ⟨⟨enough,rfl,rfl,?_,debit,?_,?_⟩,⟨cells,⟨rfl,fromHigh⟩,⟨rfl,toHigh⟩,
    ?_,unlimited⟩,fuel⟩
  · simp only [branch,values,Bool.and_eq_true,beq_iff_eq]
    split <;> simp_all only [Bool.false_eq_true,false_and,true_and]
    decide
  · intro f
    change (q.route a).finite = true at f
    simpa [values,f] using allowance f
  · intro h
    change ¬(q.route a).panic at h
    simp [values,branch,h]
  · intro f
    change (q.route a).finite = true at f
    exact ⟨by simp [values,f],(regular f).2⟩

#print axioms selected
#print axioms listed
#print axioms prepare
end Query
end MeteredOZ.Pay
