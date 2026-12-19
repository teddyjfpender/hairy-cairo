/-! # Checked arithmetic on two signed bytes

Subtract the second operand from the first in the signed-byte domain.
Negate a negative difference before halving it. Double a nonnegative
difference. Each intermediate operation is checked in its stated domain.
Failure carries no numerical result. The first component counts range checks.
-/

namespace HairyCairoSpec.Math.SignedMix

/-- Exactly 256 consecutive signed integers. -/
abbrev Byte (x : Int) := -128 ≤ x ∧ x < 128

/-- Enumerate the domain without an integer or field alias. -/
def operand (i : Fin 256) : Int := (i.val : Int) - 128

theorem operand_exact (x : Int) : Byte x ↔ ∃ i, operand i = x ∧ ∀ j, operand j = x → j = i := by
  unfold Byte operand
  constructor
  · intro h
    refine ⟨⟨(x+128).toNat,by omega⟩,by simp; omega,?_⟩
    intro j hj
    apply Fin.ext
    simp
    omega
  · rintro ⟨i,rfl,_⟩
    omega

/-- Integer arithmetic and the range-check count before returning or panicking. -/
def answer (a b : Int) : Nat × Option Int :=
  let d := a-b
  if d < -128 ∨ 128 ≤ d then (1,none)
  else if d < 0 then
    if d = -128 then (3,none) else (7,some ((-d)/2))
  else if 2*d < 128 then (5,some (2*d)) else (4,none)

theorem success_iff (a b z : Int) :
    (answer a b).2 = some z ↔
      (-127 ≤ a-b ∧ a-b < 0 ∧ z = (b-a)/2) ∨
      (0 ≤ a-b ∧ a-b ≤ 63 ∧ z = 2*(a-b)) := by
  simp only [answer]
  split
  · exact iff_of_false (by simp) (by omega)
  split
  · split
    · exact iff_of_false (by simp) (by omega)
    · simp only [Option.some.injEq]
      omega
  split
  · simp only [Option.some.injEq]
    omega
  · exact iff_of_false (by simp) (by omega)

theorem panic_iff (a b : Int) : (answer a b).2 = none ↔ a-b ≤ -128 ∨ 64 ≤ a-b := by
  simp only [answer]
  repeat first | split | exact iff_of_true rfl (by omega) | exact iff_of_false (by simp) (by omega)

theorem success_bounds {a b z : Int} (h : (answer a b).2 = some z) : 0 ≤ z ∧ z ≤ 126 := by
  have := (success_iff a b z).mp h
  omega

/-- The exact range-check budget on each mutually exclusive path. -/
theorem checks_iff (a b : Int) (n : Nat) :
    (answer a b).1 = n ↔
      ((a-b < -128 ∨ 128 ≤ a-b) ∧ n = 1) ∨
      (a-b = -128 ∧ n = 3) ∨
      (-127 ≤ a-b ∧ a-b < 0 ∧ n = 7) ∨
      (0 ≤ a-b ∧ a-b ≤ 63 ∧ n = 5) ∨
      (64 ≤ a-b ∧ a-b < 128 ∧ n = 4) := by
  simp only [answer]
  repeat first | split | omega

theorem operand_range (i : Fin 256) : Byte (operand i) := by
  unfold operand Byte
  omega

theorem operand_injective {i j : Fin 256} (e : operand i = operand j) : i = j := by
  apply Fin.ext
  unfold operand at e
  omega

end HairyCairoSpec.Math.SignedMix
