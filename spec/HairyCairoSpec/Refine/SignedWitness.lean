import HairyCairoSpec.Source.SignedCast
import HairyCairoSpec.Refine.Field

/-! # All legal signed interval decompositions

On failure the ordinary encoded value less the positive endpoint lies in
[0, PRIME - 2*half). The CASM quotient uses 2^128 - 2 as divisor when it
splits this interval. The last block can be longer than the radix. Keep
both bounds explicit so every valid decomposition is permitted.
-/

namespace HairyCairoSpec.Refine.SignedWitness

open HairyCairoSpec.Source.SignedOps

/-- Largest allowed high limb strictly below the guard value. -/
def maximum : Nat := 2^128 - 2

/-- Length of the complement of the signed interval. -/
def span (w : Width) := PRIME - 2*w.half

/-- Radix used in the complement branch. -/
def radix (w : Width) := span w / maximum

/-- Exact exclusive limit on the permitted low limb. -/
def limit (w : Width) := span w % maximum

theorem room (w : Width) : 0 < radix w ∧ radix w ≤ limit w ∧ limit w < 2^128 := by
  cases w <;> decide

/-- A legal decomposition in ordinary integers, without any field reduction. -/
structure Split (w : Width) (x : Felt) (d : Nat × Nat) : Prop where
  /-- The guard excludes 2^128 - 1. -/
  hi : d.1 ≤ maximum
  /-- Both low-limb range checks hold. -/
  lo : d.2 < limit w
  /-- The product and remainder represent the actual operand after shifting. -/
  exact : d.1 * radix w + d.2 = x.val - w.half

/-- All failures of relevant widths need exact decomposition, with no
restriction at an inactive site or a successful conversion. -/
def Legal (mode : Mode) (x : Felt) (d : Width → Nat × Nat) : Prop :=
  ∀ w, (if mode = .full then w = .i128 else w ≠ .i128) → fits w x = false → Split w x (d w)

/-- Choose the last block exactly when its lower endpoint has been reached. -/
def chooseSplit (x : Felt) (w : Width) : Nat × Nat :=
  let v := x.val - w.half
  if maximum * radix w ≤ v then (maximum,v-maximum*radix w)
  else (v/radix w,v%radix w)

variable {w : Width} {x : Felt}

theorem outside (failed : fits w x = false) :
    w.half ≤ x.val ∧ x.val - w.half < span w := by
  have hx := x.isLt
  have hw := w.bounds
  unfold fits at failed
  have bad := of_decide_eq_false failed
  clear failed
  unfold centered at bad
  unfold span
  simp only [PRIME_eq] at *
  split at bad <;> omega

theorem choose_ok (mode : Mode) (x : Felt) : Legal mode x (chooseSplit x) := by
  intro w _ failed
  have h := outside failed
  have z := room w
  simp only [chooseSplit]
  split
  · have hd : maximum * radix w + limit w = span w := Nat.div_add_mod _ _
    exact ⟨Nat.le_refl _,by simp only; omega,by simp only; omega⟩
  · rename_i last
    refine ⟨Nat.le_of_lt ((Nat.div_lt_iff_lt_mul z.1).mpr (Nat.lt_of_not_ge last)),
      Nat.lt_of_lt_of_le (Nat.mod_lt _ z.1) z.2.1,?_⟩
    simp only
    rw [Nat.mul_comm,Nat.div_add_mod]

/-- Both successful range checks, even if this width needs only one of them. -/
theorem success (ok : fits w x = true) :
    (x + Felt.ofInt w.half).val < 2^128 ∧
    (x + Felt.ofInt ((2^128 - w.half : Nat) : Int)).val < 2^128 := by
  have hx := x.isLt
  have hw := w.bounds
  unfold fits at ok
  have good := of_decide_eq_true ok
  clear ok
  unfold centered at good
  simp only [Felt.val_add,Felt.ofInt_natCast,Felt.val_ofNat']
  simp only [PRIME_eq] at *
  split at good <;> omega

end HairyCairoSpec.Refine.SignedWitness
