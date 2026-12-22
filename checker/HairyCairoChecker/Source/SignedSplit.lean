import HairyCairoChecker.Source.SymbolicTrace
import HairyCairoSpec.Source.SignedCast
import HairyCairoSpec.Refine.Libfuncs.Overflow

/-! # Range evidence of a signed conversion from felt252, at every width

`iN_try_from_felt252` shifts an accepted operand by half the interval and
bounds the result. For a rejected operand the producer splits the offset
`x - half` linearly into a quotient and a remainder. The split is computed
here from the operand, by the producer's rule, and every equation, range and
branch fact of the failure path is proved for all five widths. In particular
the trap after the final nonzero test cannot be reached.
-/

namespace HairyCairoChecker.Source.SignedSplit

open HairyCairoSpec HairyCairoSpec.Refine
open HairyCairoSpec.Source.SignedOps

/-- Length of the signed interval. -/
def len (w : Width) : Nat := 2 * w.half

/-- Largest quotient the producer's split may choose. -/
def bound : Nat := 2^128 - 2

/-- Quotient scale of the linear split. -/
def scale (w : Width) : Nat := (PRIME - len w) / bound

/-- Permitted remainder length of the linear split. -/
def rest (w : Width) : Nat := (PRIME - len w) % bound

/-- Offset moving a permitted remainder to the top of the 128-bit range. -/
def lift (w : Width) : Nat := 2^128 - rest w

/-- The trap value tested by the final branch of the failure path. -/
def top : Nat := 2^128 - 1

/-- Witness split of a rejected offset `v`, following the producer's rule. -/
def split (w : Width) (v : Nat) : Nat × Nat :=
  if bound * scale w ≤ v then (bound, v - bound * scale w) else (v / scale w, v % scale w)

theorem prime_big : 2^252 > PRIME ∧ PRIME > 2^251 := by
  rw [PRIME_eq]; decide

/-- Constants below 2^128 keep their value in the field. -/
theorem small_val {n : Nat} (h : n < 2^128) : (Felt.ofNat' n).val = n := by
  have := prime_big
  rw [Felt.val_ofNat']; exact Nat.mod_eq_of_lt (by omega)

private theorem room (w : Width) : 0 < scale w ∧ scale w < 2^128 ∧ scale w ≤ rest w ∧ rest w < 2^128 ∧
    bound * scale w + rest w = PRIME - len w := by
  refine ⟨?_, ?_, ?_, ?_, Nat.div_add_mod (PRIME - len w) bound⟩ <;> cases w <;> decide

/-- An accepted operand has a shifted value inside the interval length, and a
second shift to the top of the 128-bit range bounds it from above. -/
theorem accepted {w : Width} {x : Felt} (h : fits w x = true) :
    (x + Felt.ofNat' w.half).val < 2^128 ∧ (x + Felt.ofNat' (2^128 - w.half)).val < 2^128 := by
  have size := w.bounds
  have hp := prime_big
  simp only [fits, decide_eq_true_eq] at h
  have shifted (k : Nat) (lo : 0 ≤ centered x + k) (hi : centered x + k < 2^128) :
      (x + Felt.ofNat' k).val < 2^128 := by
    have e : x + Felt.ofNat' k = Felt.ofInt (centered x + k) := by
      rw [← encode_add, centered_exact, Felt.ofInt_natCast]
    rw [e, Felt.val_ofInt_of_nonneg lo (by omega)]
    omega
  exact ⟨shifted _ (by omega) (by omega), shifted _ (by omega) (by omega)⟩

/-- Rejection bounds the shifted offset below `PRIME - len`. -/
private theorem rejected {w : Width} {x : Felt} (h : fits w x = false) :
    (x - Felt.ofNat' w.half).val = x.val - w.half ∧ x.val - w.half < PRIME - len w := by
  have hp := prime_big
  have hx := x.isLt
  have size := w.bounds
  replace h := of_decide_eq_false h
  unfold centered at h
  have facts : w.half ≤ x.val ∧ x.val - w.half < PRIME - len w := by
    unfold len
    split at h <;> omega
  refine ⟨?_, facts.2⟩
  rw [Felt.val_sub, small_val (by omega),
    show PRIME - w.half + x.val = PRIME + (x.val - w.half) by omega, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

private theorem split_spec {w : Width} {v : Nat} (h : v < PRIME - len w) :
    (split w v).1 ≤ bound ∧ (split w v).2 < rest w ∧ (split w v).1 * scale w + (split w v).2 = v := by
  obtain ⟨pos, _, le, _, total⟩ := room w
  by_cases last : bound * scale w ≤ v
  · simp only [split, last, ite_true]
    exact ⟨Nat.le_refl _, by omega, by omega⟩
  · simp only [split, last, ite_false]
    refine ⟨Nat.le_of_lt ((Nat.div_lt_iff_lt_mul pos).mpr (by omega)),
      Nat.lt_of_lt_of_le (Nat.mod_lt _ pos) le, ?_⟩
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- The split of `x - half` as field elements. -/
def witness (w : Width) (x : Felt) : Felt × Felt :=
  let s := split w (x - Felt.ofNat' w.half).val
  (Felt.ofNat' s.1, Felt.ofNat' s.2)

/-- Every condition of the failure path holds at the computed split. -/
theorem refused {w : Width} {x : Felt} (h : fits w x = false) :
    let q := (witness w x).1
    let r := (witness w x).2
    q * Felt.ofNat' (scale w) + r = x - Felt.ofNat' w.half ∧ q - Felt.ofNat' top ≠ 0 ∧
      r.val < 2^128 ∧ (r + Felt.ofNat' (lift w)).val < 2^128 ∧ q.val < 2^128 := by
  have hp := prime_big
  obtain ⟨hv, lt⟩ := rejected h
  obtain ⟨pos, ss, le, r128, _⟩ := room w
  simp only [witness]
  rw [hv]
  have spec := split_spec lt
  generalize split w (x.val - w.half) = s at spec ⊢
  obtain ⟨q, r⟩ := s
  simp only at spec ⊢
  obtain ⟨hq, hr, sum⟩ := spec
  have lq : q < 2^128 := by unfold bound at hq; omega
  have rq : r < 2^128 := by omega
  refine ⟨?_, ?_, by rw [small_val rq]; exact rq, ?_, by rw [small_val lq]; exact lq⟩
  · apply Fin.ext
    rw [hv, Felt.val_add, Felt.val_mul, small_val lq, small_val rq, small_val ss,
      Nat.mod_eq_of_lt (by omega : q * scale w < PRIME), sum]
    exact Nat.mod_eq_of_lt (by omega)
  · intro zero
    have h := congrArg Fin.val zero
    rw [Felt.val_sub, small_val lq, small_val (by unfold top; omega : top < 2^128)] at h
    unfold bound at hq
    unfold top at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    change PRIME - (2^128 - 1) + q = 0 at h
    omega
  · have hl : lift w < 2^128 := by unfold lift; omega
    rw [Felt.val_add, small_val rq, small_val hl, Nat.mod_eq_of_lt (by unfold lift; omega)]
    unfold lift
    omega

end HairyCairoChecker.Source.SignedSplit
