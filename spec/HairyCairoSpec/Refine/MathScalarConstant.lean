import HairyCairoSpec.Math.ScalarConstant
import HairyCairoSpec.Math.BoundedArithmetic
import HairyCairoSpec.Refine.MathField

/-! # From raw scalar constants to a single encoded result -/

namespace HairyCairoSpec.Refine.MathScalarConstant

open Math.ScalarConstant MathUnsigned Sierra

/-- The admitted scalar domain at the Cairo modulus. -/
abbrev Valid := Admits PRIME

/-- Exact single-cell result on the first and only branch. -/
def answer (n : Int) : Answer := ⟨0, [[MathField.constant n]]⟩

variable {k : Kind} {wrapped : Bool} {n : Int}

private theorem legal_iff (legal : Legal PRIME k) : Valid k wrapped n ↔
    (interval PRIME k).1 ≤ n ∧ n ≤ (interval PRIME k).2 ∧
      (wrapped = true → wrappable k = true ∧ n ≠ 0) :=
  ⟨fun h => h.2, fun h => ⟨legal, h⟩⟩

/-- Both signed names of a nonzero field residue are permitted, but ±P
itself is never a legal raw constant. -/
theorem field_iff : Valid .field wrapped n ↔
    -(PRIME : Int) < n ∧ n < PRIME ∧ (wrapped = true → n ≠ 0) := by
  rw [legal_iff (by decide : Legal PRIME .field)]
  simp [interval, wrappable]
  constructor <;> rintro ⟨l, u, nz⟩ <;> exact ⟨by omega, by omega, nz⟩

theorem explicit_iff {l h : Int} : Valid (.bounded l h) wrapped n ↔
    (Math.BoundedArithmetic.Interval.mk l h).valid PRIME ∧ l ≤ n ∧ n ≤ h ∧
      (wrapped = true → n ≠ 0) := by
  simp [Valid, Admits, Legal, interval, supported, wrappable, Math.BoundedArithmetic.Interval.valid]

theorem word_iff {signed : Bool} {bits : Nat} : Valid (.word signed bits) wrapped n ↔
    bits ∈ [8, 16, 32, 64, 128] ∧ (Math.BoundedArithmetic.machine signed bits).contains n ∧
      (wrapped = true → n ≠ 0) := by
  by_cases widths : bits ∈ [8, 16, 32, 64, 128]
  · have domain : Legal PRIME (.word signed bits) ∧
        interval PRIME (.word signed bits) =
          ((Math.BoundedArithmetic.machine signed bits).lo, (Math.BoundedArithmetic.machine signed bits).hi) := by
      simp at widths
      rcases widths with rfl | rfl | rfl | rfl | rfl <;> cases signed <;> decide
    rw [legal_iff domain.1]
    simp [domain.2, widths, wrappable,
      Math.BoundedArithmetic.Interval.contains, and_assoc]
  · simp [Valid, Admits, Legal, supported, widths]

theorem bytes_iff : Valid .bytes31 wrapped n ↔
    0 ≤ n ∧ n < 2^248 ∧ (wrapped = true → n ≠ 0) := by
  have legal : Legal PRIME .bytes31 := by decide
  rw [legal_iff legal]
  simp [wrappable, interval]
  omega

theorem address_iff (kind : k = .contract ∨ k = .classHash) :
    Valid k wrapped n ↔ wrapped = false ∧ 0 ≤ n ∧ n < 2^251 := by
  have legal : Legal PRIME k := by rcases kind with rfl | rfl <;> decide
  rw [legal_iff legal]
  rcases kind with rfl | rfl <;> cases wrapped <;> simp [wrappable, interval] <;> omega

theorem encoded (valid : Valid k wrapped n) :
    ((Felt.ofInt n).val : Int) = residue PRIME n := by
  have ⟨_, _, lo, _, equation⟩ := canonical valid
  rw [Felt.val_ofInt, equation, Int.toNat_of_nonneg lo]

theorem encoded_nonzero (valid : Valid k true n) : Felt.ofInt n ≠ 0 := by
  intro eq
  have hz := encoded valid
  rw [eq] at hz
  exact nonzero valid hz.symm

/-- The field type itself admits more than one name for the same residue.
For that type the declaration still fixes the raw payload uniquely. -/
theorem output (valid : Valid k wrapped n) :
    ∃ z, (answer n).outputs = [[z]] ∧ (z.val : Int) = residue PRIME n ∧
      (wrapped = true → z ≠ 0) ∧ (k ≠ .field → decode PRIME k z.val = n) := by
  refine ⟨Felt.ofInt n, by simp [answer, MathField.constant_eq], encoded valid, ?_, ?_⟩
  · rintro rfl
    exact encoded_nonzero valid
  · intro distinct
    rw [encoded valid]
    exact recovers valid distinct

end HairyCairoSpec.Refine.MathScalarConstant
