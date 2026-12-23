/-! # Specializing unsigned two-limb multiplication

The inputs are packed little endian with radix `2^128`. All equations
are in the naturals. The product of the high limbs affects only the
overflow bit. A cross product contributes its low limb to the result
and its high limb to the overflow test.

These lemmas concern arithmetic once the products, splits and input
bounds are established. A Sierra rewrite must also justify the input
facts on every incoming path and verify each retained product guarantee.
-/

namespace HairyCairoSpec.Opt.Limbs

local notation "D" => (2 ^ 128 : Nat)

/-- Interpret a low and a high limb. -/
def pack (lo hi : Nat) : Nat := lo + D * hi

/-- Both output limbs fit. Their value is the residue of the exact
product and the indicated branch fires exactly on unsigned overflow. -/
def Correct (product lo hi : Nat) (flag : Prop) : Prop :=
  lo < D ∧ hi < D ∧ pack lo hi = product % (D ^ 2) ∧ (flag ↔ D ^ 2 ≤ product)

/-- Only the low-by-low product contributes to the low output. -/
def low (a c : Nat) : Nat := a * c % D

/-- The high limb includes the high half of the low-by-low product. -/
def high (a b c d : Nat) : Nat :=
  (a * c / D + a * d % D + b * c % D) % D

/-- The second addition sees the wrapped result of the first. -/
def carry (x y z : Nat) : Prop := D ≤ x + y ∨ D ≤ (x + y) % D + z

/-- The high-by-high term, each cross-product spill and both possible
addition carries contribute to the flag. -/
def overflow (a b c d : Nat) : Prop :=
  (b ≠ 0 ∧ d ≠ 0) ∨ 0 < a * d / D ∨ 0 < b * c / D ∨
    carry (a * c / D) (a * d % D) (b * c % D)

/-- Two successive wrapping additions produce the stated high limb. -/
theorem high_steps (a b c d : Nat) :
    ((a * c / D + a * d % D) % D + b * c % D) % D = high a b c d := by
  rw [Nat.mod_add_mod, high]

private theorem carry_iff (x y z : Nat) : 0 < (x + y + z) / D ↔ carry x y z := by
  rw [Nat.div_pos_iff, carry]
  by_cases h : x + y < D
  · rw [Nat.mod_eq_of_lt h]
    omega
  · omega

private theorem expand (a b c d : Nat) :
    pack a b * pack c d = a * c + D * (a * d + b * c) + D ^ 2 * (b * d) := by
  unfold pack
  rw [Nat.pow_two D, Nat.add_mul, Nat.mul_add a, Nat.mul_add (D * b), Nat.mul_add D]
  ac_rfl

-- Separate the three products into limbs, then split the high sum once.
-- The final coefficient of D² counts all discarded units, including
-- the case where both additions carry.
private theorem decompose (u v w t : Nat) :
    u + D * (v + w) + D ^ 2 * t =
      pack (u % D) ((u / D + v % D + w % D) % D) +
        D ^ 2 * (t + (v / D + (w / D + (u / D + v % D + w % D) / D))) := by
  unfold pack
  have hu := Nat.div_add_mod u D
  have hv := Nat.div_add_mod v D
  have hw := Nat.div_add_mod w D
  have hs := Nat.div_add_mod (u / D + v % D + w % D) D
  omega

private theorem spilled (u v w b d : Nat) :
    0 < b * d + (v / D + (w / D + (u / D + v % D + w % D) / D)) ↔
      (b ≠ 0 ∧ d ≠ 0) ∨ 0 < v / D ∨ 0 < w / D ∨ carry (u / D) (v % D) (w % D) := by
  rw [Nat.add_pos_iff_pos_or_pos, Nat.add_pos_iff_pos_or_pos, Nat.add_pos_iff_pos_or_pos,
      Nat.pos_iff_ne_zero (n := b * d), Nat.mul_ne_zero_iff, carry_iff]

private theorem normalized {lo hi : Nat} (hl : lo < D) (hh : hi < D) (spill : Nat) :
    Correct (pack lo hi + D ^ 2 * spill) lo hi (0 < spill) := by
  have small : pack lo hi < D ^ 2 := by
    unfold pack
    omega
  refine ⟨hl, hh, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  · omega

/-- Full multiplication with the exact wrapped word and overflow flag.
The arithmetic identity holds even before using the input limb bounds. -/
theorem mul (a b c d : Nat) :
    Correct (pack a b * pack c d) (low a c) (high a b c d) (overflow a b c d) := by
  rw [expand, decompose, low, high, overflow, ← spilled (a * c) (a * d) (b * c) b d]
  exact normalized (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) _

private theorem quotient_lt {a c : Nat} (ha : a < D) (hc : c < D) : a * c / D < D :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < D)).mpr (Nat.mul_lt_mul_of_lt_of_lt ha hc)

/-- A zero left high limb removes the second cross product and its addition. -/
theorem narrowLeft (a c d : Nat) :
    Correct (a * pack c d) (low a c) ((a * c / D + a * d % D) % D)
      (0 < a * d / D ∨ D ≤ a * c / D + a * d % D) := by
  have h := Nat.mod_lt (a * c / D + a * d) (by decide : 0 < D)
  simpa [pack, high, overflow, carry, Nat.not_le_of_gt h] using mul a 0 c d

/-- A zero right high limb removes the first cross product. The high
half of the low-by-low product already fits before the remaining add. -/
theorem narrowRight {a c : Nat} (ha : a < D) (hc : c < D) (b : Nat) :
    Correct (pack a b * c) (low a c) ((a * c / D + b * c % D) % D)
      (0 < b * c / D ∨ D ≤ a * c / D + b * c % D) := by
  have h := quotient_lt ha hc
  simpa [pack, high, overflow, carry, Nat.mod_eq_of_lt h, Nat.not_le_of_gt h] using mul a b c 0

/-- With both high limbs zero, one verified product suffices. -/
theorem narrowBoth {a c : Nat} (ha : a < D) (hc : c < D) :
    Correct (a * c) (low a c) (a * c / D) False := by
  have h := quotient_lt ha hc
  simpa [pack, Nat.mod_eq_of_lt h, Nat.not_le_of_gt h] using narrowLeft a c 0

/-- Equal operands allow a single shared cross product. The square
overflows exactly when the common high limb is nonzero. -/
theorem square {a : Nat} (ha : a < D) (b : Nat) :
    Correct (pack a b * pack a b) (low a a)
      ((a * a / D + a * b % D + a * b % D) % D) (b ≠ 0) := by
  have same : high a b a b = (a * a / D + a * b % D + a * b % D) % D := by
    unfold high
    rw [Nat.mul_comm b a]
  rw [← same]
  obtain ⟨hl, hh, word, _⟩ := mul a b a b
  refine ⟨hl, hh, word, ?_⟩
  rw [Nat.pow_two D]
  constructor
  · intro hb
    have h : D ≤ pack a b := by
      unfold pack
      omega
    exact Nat.mul_le_mul h h
  · intro hp hb
    subst b
    have small := Nat.mul_lt_mul_of_lt_of_lt ha ha
    apply Nat.not_le_of_gt small
    simpa [pack] using hp

/-- The cross products may be added before they are split, together with the high half of the
low-by-low product. Any excess is an overflow. -/
theorem crossSum (a b c d : Nat) :
    Correct (pack a b * pack c d) (low a c) ((a * c / D + a * d + b * c) % D)
      ((b ≠ 0 ∧ d ≠ 0) ∨ D ≤ a * c / D + a * d + b * c) := by
  have split (u v w t : Nat) : u + D * (v + w) + D ^ 2 * t =
      pack (u % D) ((u / D + v + w) % D) + D ^ 2 * (t + (u / D + v + w) / D) := by
    unfold pack
    have hu := Nat.div_add_mod u D
    have hs := Nat.div_add_mod (u / D + v + w) D
    omega
  have h := normalized (Nat.mod_lt (a * c) (by decide)) (Nat.mod_lt (a * c / D + a * d + b * c)
    (by decide)) (b * d + (a * c / D + a * d + b * c) / D)
  rw [← split, ← expand] at h
  refine ⟨h.1, h.2.1, h.2.2.1, Iff.trans ?_ h.2.2.2⟩
  rw [Nat.add_pos_iff_pos_or_pos, Nat.pos_iff_ne_zero (n := b * d), Nat.mul_ne_zero_iff,
    Nat.div_pos_iff]
  simp

/-- A two-limb numerator whose high limb is at most one becomes narrow
after exact unsigned division by two, independently of its low bit. -/
theorem half_high_zero {a b : Nat} (ha : a < D) (hb : b ≤ 1) :
    (pack a b / 2) / D = 0 := by
  apply Nat.div_eq_of_lt
  unfold pack
  omega

end HairyCairoSpec.Opt.Limbs
