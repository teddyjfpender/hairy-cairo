import MeteredCounterSteps

/-! The PC 40 test is a hint. A false negative has to give a canonical
two-limb decomposition of the actual storage result with nonzero high
limb. The PC 49 split handles the largest possible high limb separately. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter
set_option maxRecDepth 8192

/-- A read at any assigned range-check offset has a 128-bit value. -/
def Ranges (m : Store) := ∀ (i : Nat) (v : Value), m.read ⟨2,i⟩ = some v →
  ∃ f : Felt, v = .felt f ∧ f.val < 2^128

private abbrev base := 340282366920938463463374607431768211456
private abbrev top := 10633823966279327296825105735305134080

private theorem bound_add (f : Felt) {d : Nat} (bound : f.val < base) (db : d ≤ base)
    (check : (f + Felt.ofNat d).val < base) : f.val + d < base := by
  have large : base + base < feltModulus := by decide
  have di : d < feltModulus := by omega
  have sum : f.val + d < feltModulus := by omega
  simpa only [Felt.ofNat, Fin.val_add, Nat.mod_eq_of_lt di, Nat.mod_eq_of_lt sum] using check

private theorem max_limb {f : Felt}
    (eq : f + Felt.ofNat (feltModulus-top) = Felt.ofNat 0) : f.val = top := by
  have h : Felt.ofNat (feltModulus-top) + Felt.ofNat top = 0 := by decide
  have same : f = Felt.ofNat top := by
    calc
      _ = f + (Felt.ofNat (feltModulus-top) + Felt.ofNat top) := by rw [h,add_zero]
      _ = _ := by rw [← add_assoc,eq]; exact zero_add _
  rw [same]
  rfl

private theorem small_high {v : Nat} {hi lo : Felt} (small : v < base)
    (low : lo.val < base) (cap : hi.val < top ∨ (hi.val = top ∧ lo.val = 0))
    (eq : Felt.ofNat v = hi * Felt.ofNat base + lo) : hi = Felt.ofNat 0 := by
  have prime : feltModulus = top * base + 1 := rfl
  have bound : hi.val * base + lo.val < feltModulus := by
    conv => rhs; rw [prime]
    rcases cap with lt|⟨a,b⟩
    · have h := Nat.mul_le_mul_right base lt
      rw [Nat.succ_mul] at h
      omega
    · rw [a,b]; omega
  have pos : base < feltModulus := by decide
  have h := congrArg Fin.val eq
  have productSmall : hi.val * base < feltModulus := by omega
  simp only [Felt.ofNat,Fin.val_add,Fin.val_mul,Nat.mod_eq_of_lt pos,
    Nat.mod_eq_of_lt (small.trans pos), Nat.mod_eq_of_lt productSmall,
    Nat.mod_eq_of_lt bound] at h
  apply Fin.ext
  change hi.val = 0
  by_contra ne
  have lower := Nat.mul_le_mul_right base (show 1 ≤ hi.val by omega)
  rw [Nat.one_mul] at lower
  omega

variable {m : Store} {last n : Nat}
local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

private theorem overflowTest (p : Program m (image contract))
    (rc : Read m 0 (ptr 2 0)) (returnPc : Read m 6 (ptr 5 0)) (ok : Ranges m)
    (run : Walk m last n (reg 57 21 7)) {hi d : Felt}
    (high : Read m 19 (.felt hi)) (extra : Read m 18 (.felt d)) :
    d.val < base ∧ hi ≠ Felt.ofNat 0 := by
  obtain ⟨a,_,dst,cell,r58,_⟩ := indexed p run 18 0 2 3 false rc win rfl rfl rfl rfl
  obtain ⟨f,same,bound⟩ := ok 3 a cell
  have h : f = d := Value.felt.inj (same.symm.trans (stack dst extra))
  subst f
  refine ⟨bound,?_⟩
  intro zero
  obtain ⟨_,_,test,tail,_⟩ := jumpIf p r58 19 6 21 false win rfl
    (immediate p 59 21 (by decide) rfl) rfl rfl rfl
  rw [stack test high,zero,if_pos (show Value.felt (Felt.ofNat 0) = word 0 from rfl)] at tail
  obtain ⟨_,_,_,a,b,sum,_,_⟩ := plainAdd p tail 6 6 1 win rfl
    (immediate p 61 1 (by decide) rfl) rfl rfl
  rw [stack a returnPc,stack b returnPc] at sum
  have impossible : ptr 5 0 = ptr 5 1 := plusOne sum
  contradiction

private theorem splitBound (p : Program m (image contract))
    (rc : Read m 0 (ptr 2 0)) (returnPc : Read m 6 (ptr 5 0)) (ok : Ranges m)
    (run : Walk m last n (reg 47 20 7)) {hi lo : Felt}
    (high : Read m 19 (.felt hi)) (low : Read m 20 (.felt lo))
    (boundH : hi.val < base) (boundL : lo.val < base) :
    (hi.val < top ∨ (hi.val = top ∧ lo.val = 0)) ∧ hi ≠ Felt.ofNat 0 := by
  obtain ⟨_,_,_,rd,rl,sum,r49,_⟩ := addCell p run 17 19 ⟨0,48⟩ win rfl
    (immediate p 48 (feltModulus-top) (by decide) rfl) rfl 49 rfl
  rw [stack rl high] at sum
  obtain ⟨_,_,flag,tail,_⟩ := jumpIf p r49 17 6 6 false win rfl
    (immediate p 50 6 (by decide) rfl) rfl rfl rfl
  rw [stack flag rd] at tail
  split at tail
  · rename_i equal
    have isTop := max_limb (f := hi) (Value.felt.inj (Eq.trans (Eq.symm sum) equal))
    obtain ⟨_,_,_,a,b,add,r53,_⟩ := plainAdd p tail 18 20 (base-1) win rfl
      (immediate p 52 (base-1) (by decide) rfl) rfl rfl
    rw [stack b low] at add
    change _ = Value.felt (lo + Felt.ofNat (base-1)) at add
    rw [add] at a
    obtain ⟨_,r57,_⟩ := jumpRel p r53 6 6 4 win rfl (immediate p 54 4 (by decide) rfl) rfl rfl
    obtain ⟨checked,nonzero⟩ := overflowTest p rc returnPc ok r57 high a
    have bound := bound_add lo boundL (Nat.sub_le _ _) checked
    exact ⟨.inr ⟨isTop,by omega⟩,nonzero⟩
  · obtain ⟨_,_,_,a,b,add,r57,_⟩ := plainAdd p tail 18 19 (base-top) win rfl
      (immediate p 56 (base-top) (by decide) rfl) rfl rfl
    rw [stack b high] at add
    change _ = Value.felt (hi + Felt.ofNat (base-top)) at add
    rw [add] at a
    obtain ⟨checked,nonzero⟩ := overflowTest p rc returnPc ok r57 high a
    have bound := bound_add hi boundH (Nat.sub_le _ _) checked
    exact ⟨.inl (by omega),nonzero⟩

/-- A lying comparison cannot send a valid u128 through the invalid-value
path. No assumptions on comparison or quotient/remainder hints. -/
theorem falseNegative (p : Program m (image contract))
    (rc : Read m 0 (ptr 2 0)) (returnPc : Read m 6 (ptr 5 0)) (ok : Ranges m)
    (run : Walk m last n (reg 42 16 7)) {v : Nat} (small : v < 2^128)
    (value : Read m 14 (word v)) : False := by
  obtain ⟨a,_,rd,cell,r43,_⟩ := indexed p run 19 0 2 1 true rc win rfl rfl rfl rfl
  obtain ⟨hi,same,highBound⟩ := ok 1 a cell
  rw [same] at rd
  obtain ⟨b,_,rd',cell',r44,_⟩ := indexed p r43 20 0 2 2 true rc win rfl rfl rfl rfl
  obtain ⟨lo,equal,lowBound⟩ := ok 2 b cell'
  rw [equal] at rd'
  obtain ⟨_,_,a19,a16,r46,_⟩ := product p r44 16 19 base win rfl
    (immediate p 45 base (by decide) rfl) rfl rfl
  rw [Value.felt.inj (stack a19 rd)] at a16
  obtain ⟨_,_,_,a14,d16,sum,r47,_⟩ := addCell p r46 14 16 ⟨1,20⟩ win rfl rd' rfl 47 rfl
  rw [stack a14 value,stack d16 a16] at sum
  obtain ⟨cap,nonzero⟩ := splitBound p rc returnPc ok r47 rd rd' highBound lowBound
  exact nonzero (small_high small lowBound cap (Value.felt.inj sum))

#print axioms falseNegative
end MeteredCounter
