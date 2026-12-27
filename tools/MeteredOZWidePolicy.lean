import MeteredOZWideSelection

/-! A credit cannot be paid beyond the u256 maximum, even if the payer
has sufficient funds. Distinguish all three financial failures with a
priority derived from the original wrapper's order of checks. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredPayment (B)
open MeteredOZ.Spend
open MeteredOZ.Pay (Actors)

namespace MeteredOZ.Wide
set_option maxHeartbeats 800000

def Funded (a : Actors) (q : Query) : Prop :=
  let s := q.before
  (q.delegated → q.amount.value ≤ amountAt s a.authority) ∧
  q.amount.value ≤ amountAt s a.source ∧
  amountAt s a.sink + q.amount.value < 2^256

private theorem sub_ok {v n : Pair} (l : v.small) (r : n.small) :
    (cut v n).denied = false ↔ n.num ≤ v.num := by
  unfold cut
  simp only [Pair.small,Pair.num,B] at l r ⊢
  split_ifs <;> simp [Cut.denied] <;> omega

private theorem add_ok {v n : Pair} (l : v.small) (r : n.small) :
    (rise v n).denied = false ↔ v.num + n.num < 2^256 := by
  unfold rise
  simp only [Pair.small,Pair.num,B] at l r ⊢
  split_ifs <;> simp [Rise.denied] <;> omega

private theorem gate_ok {x : Data} (l : x.grant.small) (r : x.amount.small) (d : Bool) :
    (x.gate d).denied = false ↔ (d → x.amount.num ≤ x.grant.num) := by
  cases d
  · simp [Data.gate,Gate.denied]
  · simp only [Data.gate,Bool.not_true,Bool.false_eq_true,↓reduceIte,true_implies]
    split
    · rename_i high
      simp only [Gate.denied,Pair.num,Pair.small,B] at high r ⊢
      exact iff_of_true trivial (by omega)
    · exact sub_ok l r

private theorem select_ok {x : Data} {u : Branch} (ok : Fits u x) (d : Bool) :
    (x.select d).panic = false ↔ (d → x.amount.num ≤ x.grant.num) ∧
      x.amount.num ≤ x.payer.num ∧ x.recipient.num + x.amount.num < 2^256 := by
  rw [← sub_ok ok.payer ok.amount,← add_ok ok.recipient ok.amount,← gate_ok ok.grant ok.amount]
  cases auth : (x.gate d).denied <;> cases debit : (cut x.payer x.amount).denied <;>
    simp [Branch.panic,Data.select,auth,debit,show Cut.under.denied = true from rfl]

theorem funded_iff {a : Actors} {q : Query} (ok : q.valid a) :
    (q.branch a).panic = false ↔ Funded a q := by
  have h := select_ok (prepare ok).1 q.delegated
  rw [Query.branch,h]
  unfold Funded
  cases yes : q.delegated <;> simp only [Query.data,yes,Bool.false_eq_true,↓reduceIte,
    false_implies,true_implies] <;> rfl

def failureWord (a : Actors) (q : Query) :=
  if q.delegated && q.amount.value > amountAt q.before a.authority then
    ascii "ERC20: insufficient allowance"
  else if q.amount.value > amountAt q.before a.source then ascii "ERC20: insufficient balance"
  else ascii "u256_add Overflow"

theorem failed_word {a : Actors} {q : Query} (ok : q.valid a)
    (failed : ¬Funded a q) : (q.branch a).answer = failureWord a q := by
  have h := (prepare ok).1
  have grant : (q.branch a).gate.denied = false ↔
      (q.delegated → q.amount.value ≤ amountAt q.before a.authority) := by
    rw [show (q.branch a).gate = (q.data a).gate q.delegated from rfl,
      gate_ok h.grant h.amount]
    cases yes : q.delegated <;> simp only [Query.data,yes,Bool.false_eq_true,↓reduceIte,
      false_implies,true_implies] ; rfl
  have key : (q.delegated && q.amount.value > amountAt q.before a.authority) =
      (q.branch a).gate.denied := by
    cases pos : (q.branch a).gate.denied
    · by_cases yes : q.delegated
      · simp [yes,Nat.not_lt.mpr (grant.mp pos yes)]
      · simp [yes]
    · have no : ¬(q.delegated → q.amount.value ≤ amountAt q.before a.authority) :=
        fun yes => Bool.noConfusion (pos.symm.trans (grant.mpr yes))
      have yes : q.delegated := by
        by_contra noAuth
        exact no (fun auth => False.elim (noAuth auth))
      have short : q.amount.value > amountAt q.before a.authority :=
        Nat.lt_of_not_ge (fun enough => no (fun _ => enough))
      simp [yes,short]
  rw [failureWord,key,Branch.answer]
  split
  · rfl
  · rename_i used
    have debit : (q.branch a).debit.denied = false ↔ q.amount.value ≤ amountAt q.before a.source := by
      rw [← h.debit used,sub_ok h.payer h.amount]; rfl
    have panic := mt (funded_iff ok).mp failed
    unfold Branch.panic at panic
    split
    · rename_i short
      have poor : ¬q.amount.value ≤ amountAt q.before a.source :=
        fun yes => Bool.noConfusion (short.symm.trans (debit.mpr yes))
      rw [if_pos (Nat.lt_of_not_ge poor)]
    · rename_i rich
      have enough := debit.mp (by simpa using rich)
      have high : (q.branch a).credit.denied := by
        cases h : (q.branch a).credit.denied
        · exact False.elim (panic (by simp [rich,h]))
        · rfl
      rw [if_neg (Nat.not_lt.mpr enough),if_pos high]

#print axioms funded_iff
#print axioms failed_word
end MeteredOZ.Wide
