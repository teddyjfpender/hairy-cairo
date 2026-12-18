import HairyCairoSpec.Sierra.Libfuncs.Enum
import HairyCairoSpec.Sierra.Libfuncs.Box

/-! # Boxed enum matching

Upstream enm.rs. Match the word at the box address and keep the
payload right-aligned in the original allocation. The result is the
actual payload address. No allocation hint is involved.
-/

namespace HairyCairoSpec.Sierra

/-- The variant index for short matches and relative jump for long ones. -/
def variantTag (n k : Nat) : Felt :=
  Felt.ofInt (if n ≤ 2 then (k : Int) else longSelector n k)

/-- Skip the selector and padding. -/
def variantOffset (sizes : List Nat) (k : Nat) : Nat :=
  1 + (sizes.foldl max 0 - sizes.getD k 0)

/-- A single selector cell fixes the branch and the payload address. -/
def boxedEnum (sizes : List Nat) : HeapSem := fun H =>
  { branches := sizes.length
    pre := fun vs => ∃ p : Felt, vs = [[p]] ∧
      ∃ k, k < sizes.length ∧ H p.val = some (variantTag sizes.length k)
    rel := fun k vs ws => ∃ p : Felt, vs = [[p]] ∧ k < sizes.length ∧
      H p.val = some (variantTag sizes.length k) ∧
      ws = [[p + Felt.ofNat' (variantOffset sizes k)]] }

theorem variantTag_injective {n k j : Nat} (hn : n < 2 ^ 30) (hk : k < n) (hj : j < n)
    (h : variantTag n k = variantTag n j) : k = j := by
  have val := congrArg Fin.val h
  unfold variantTag at val
  split at val
  · rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega),
      Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at val
    omega
  · unfold longSelector at val
    rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega),
      Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at val
    omega

theorem boxedEnum_det (sizes : List Nat) (hn : sizes.length < 2 ^ 30) (H : Heap) :
    (boxedEnum sizes H).Deterministic := by
  rintro _ k j _ _ _ ⟨p, rfl, hk, h, rfl⟩ ⟨q, he, hj, h', rfl⟩
  simp only [List.cons.injEq, and_true] at he
  subst q
  have same := variantTag_injective hn hk hj (Option.some.inj (h.symm.trans h'))
  subst j
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
