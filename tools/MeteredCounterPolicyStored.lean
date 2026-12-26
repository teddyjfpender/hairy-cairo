import MeteredCounterUpdateReturn

/-! The live callback adds one interior decomposition site. The range-check
base in this case is slot 15 at offset 2, and the first limb is at offset 5.
As in MeteredCounterU128, no error-path hint is trusted. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.Callback.Stored
set_option maxRecDepth 8192
private abbrev base := 340282366920938463463374607431768211456
private abbrev top := 10633823966279327296825105735305134080

/-- The bad branch requires a nonzero high limb under the canonical
field bound. This is impossible for a valid u128 value. -/
private theorem canonical {v : Nat} {hi lo : Felt} (small : v < base)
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
    Nat.mod_eq_of_lt (small.trans pos),Nat.mod_eq_of_lt productSmall,
    Nat.mod_eq_of_lt bound] at h
  apply Fin.ext
  change hi.val = 0
  by_contra ne
  have lower := Nat.mul_le_mul_right base (show 1 ≤ hi.val by omega)
  rw [Nat.one_mul] at lower
  omega

private theorem largest {f : Felt}
    (eq : f + Felt.ofNat (feltModulus-top) = Felt.ofNat 0) : f.val = top := by
  have h : Felt.ofNat (feltModulus-top) + Felt.ofNat top = 0 := by decide
  have same : f = Felt.ofNat top := by
    calc
      _ = f + (Felt.ofNat (feltModulus-top) + Felt.ofNat top) := by rw [h,add_zero]
      _ = _ := by rw [← add_assoc,eq]; exact zero_add _
  rw [same]
  rfl


variable {m : Store} {last n : Nat}

structure Env (m : Store) : Prop where
  program : Program m (image contract)
  rc : Read m 15 (ptr 2 2)
  back : Read m 20 (ptr 0 293)
  checked : Ranges m

local notation "win" => (Window.mk (by decide) rfl (And.intro rfl rfl) (And.intro rfl rfl))

private theorem finalBound (ctx : Env m) (run : Walk m last n (reg 902 56 21))
    {hi d : Felt} (high : Read m 54 (.felt hi)) (extra : Read m 53 (.felt d)) :
    d.val < base ∧ hi ≠ Felt.ofNat 0 := by
  have p := ctx.program
  obtain ⟨_,_,dst,cell,r16,_⟩ := relative p run 53 15 2 2
    5 false ctx.rc win rfl rfl rfl rfl
  refine ⟨bounded ctx.checked cell (stack dst extra),?_⟩
  intro zero
  obtain ⟨_,_,test,tail,_⟩ := jumpIf p r16 54 20 160 false
    win rfl (immediate p 904 160 (by decide) rfl)
    rfl rfl rfl
  rw [stack test high,zero,if_pos (show Value.felt (Felt.ofNat 0) = word 0 from rfl)] at tail
  obtain ⟨_,_,_,a,b,sum,_,_⟩ := plainAdd p tail 20 20 1 win rfl
    (immediate p 906 1 (by decide) rfl) rfl rfl
  rw [stack a ctx.back,stack b ctx.back] at sum
  have impossible := congrArg Address.offset (Value.relocatable.inj (plusOne sum))
  change 293 = 293 + 1 at impossible
  omega

private theorem splitBound (ctx : Env m) (run : Walk m last n (reg 892 55 21))
    {hi lo : Felt} (high : Read m 54 (.felt hi)) (low : Read m 55 (.felt lo))
    (boundH : hi.val < base) (boundL : lo.val < base) :
    (hi.val < top ∨ (hi.val = top ∧ lo.val = 0)) ∧ hi ≠ Felt.ofNat 0 := by
  have p := ctx.program
  obtain ⟨_,_,_,rd,rl,sum,r7,_⟩ := addCell p run 52 54 ⟨0,893⟩
    win rfl (immediate p 893 (feltModulus-top) (by decide) rfl)
    rfl 894 rfl
  rw [stack rl high] at sum
  obtain ⟨_,_,flag,tail,_⟩ := jumpIf p r7 52 20 6 false win rfl
    (immediate p 895 6 (by decide) rfl) rfl rfl rfl
  rw [stack flag rd] at tail
  split at tail
  · rename_i equal
    have isTop := largest (f := hi) (Value.felt.inj (Eq.trans (Eq.symm sum) equal))
    obtain ⟨_,_,_,a,b,add,r11,_⟩ := plainAdd p tail 53 55 (base-1)
      win rfl (immediate p 897 (base-1) (by decide) rfl)
      rfl rfl
    rw [stack b low] at add
    change _ = Value.felt (lo + Felt.ofNat (base-1)) at add
    rw [add] at a
    obtain ⟨_,r15,_⟩ := jumpRel p r11 20 20 4 win rfl
      (immediate p 899 4 (by decide) rfl) rfl rfl
    obtain ⟨checked,nonzero⟩ := finalBound ctx r15 high a
    have bound := AddressTest.low_bound boundL (Nat.sub_le _ _) checked
    exact ⟨.inr ⟨isTop,by omega⟩,nonzero⟩
  · obtain ⟨_,_,_,a,b,add,r15,_⟩ := plainAdd p tail 53 54 (base-top)
      win rfl (immediate p 901 (base-top) (by decide) rfl)
      rfl rfl
    rw [stack b high] at add
    change _ = Value.felt (hi + Felt.ofNat (base-top)) at add
    rw [add] at a
    obtain ⟨checked,nonzero⟩ := finalBound ctx r15 high a
    have bound := AddressTest.low_bound boundH (Nat.sub_le _ _) checked
    exact ⟨.inl (by omega),nonzero⟩

/-- A valid u128 can never go through the invalid-limb arm. The method,
source address and saved return address are explicit. -/
theorem validBranch (ctx : Env m) (run : Walk m last n (reg 887 51 21))
    {v : Nat} (small : v < 2^128) (value : Read m 49 (word v)) : False := by
  have p := ctx.program
  obtain ⟨a,_,rd,cell,r1,_⟩ := relative p run 54 15 2 2 3
    true ctx.rc win rfl rfl rfl rfl
  obtain ⟨hi,same,highBound⟩ := ctx.checked _ a cell
  rw [same] at rd
  obtain ⟨b,_,rd',cell',r2,_⟩ := relative p r1 55 15 2 2 4
    true ctx.rc win rfl rfl rfl rfl
  obtain ⟨lo,equal,lowBound⟩ := ctx.checked _ b cell'
  rw [equal] at rd'
  obtain ⟨_,_,high,mul,r4,_⟩ := product p r2 51 54 base win rfl
    (immediate p 890 base (by decide) rfl) rfl rfl
  rw [Value.felt.inj (stack high rd)] at mul
  obtain ⟨_,_,_,vv,dst,sum,r5,_⟩ := addCell p r4 49 51 ⟨1,55⟩
    win rfl rd' rfl 892 rfl
  rw [stack vv value,stack dst mul] at sum
  obtain ⟨cap,nonzero⟩ := splitBound ctx r5 rd rd' highBound lowBound
  exact nonzero (canonical small lowBound cap (Value.felt.inj sum))


#print axioms validBranch
end MeteredCounter.Callback.Stored
