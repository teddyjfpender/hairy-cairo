import HairyCairoSpec.Math.Signed
import HairyCairoSpec.Refine.MathUnsigned
import HairyCairoSpec.Sierra.Libfuncs.Overflow

/-! # Exact signed mathematical results for Sierra primitives

The calculation on ordinary integers determines the branch, every result
cell and each range-check advance. Exact.iff supplies the reverse direction.
-/

namespace HairyCairoSpec.Refine.MathSigned

open Sierra Math.Signed
open MathUnsigned (Answer Exact)

variable {h k : Int} {n : Nat} {p x y : Felt}

private theorem encoded {z : Int} (fit : h ≤ 2^128) (hz : InRange h z) :
    InRange h (asInt (Felt.ofInt z)) := by
  unfold InRange at *
  rwa [asInt_ofInt (by omega) (by omega)]

/-- Equality on balanced integer representatives. -/
def equal (x y : Felt) : Answer := ⟨if asInt x = asInt y then 1 else 0, []⟩

theorem eq_exact : Exact uintEq [[x], [y]] (equal x y) := by
  have law : asInt x = asInt y ↔ x.val = y.val := by
    constructor
    · intro h
      simpa only [ofInt_asInt] using congrArg (fun z => (Felt.ofInt z).val) h
    · exact fun h => congrArg asInt (Fin.ext h)
  simpa [equal, MathUnsigned.equal, Math.Unsigned.equalNat_iff, law] using
    (MathUnsigned.eq_exact (x := x) (y := y))

theorem toField_exact : Exact passthrough [[x]] ⟨0, [[Felt.ofInt (asInt x)]]⟩ := by
  rw [ofInt_asInt]
  exact ⟨trivial, Nat.zero_lt_one, ⟨rfl, rfl⟩, passthrough_det⟩

/-- Only the in-range branch on a narrow word uses a second range check. -/
def overflow (sub : Bool) (h : Int) (p x y : Felt) : Answer :=
  let r := overflowing sub h (asInt x) (asInt y)
  let branch := match r.1 with | .eq => 0 | .lt => 1 | .gt => 2
  let cost := if r.1 == .eq then (if h = 2^127 then 1 else 2) else 1
  ⟨branch, [[p + Felt.ofNat' cost], [Felt.ofInt r.2]]⟩

theorem overflow_exact (sub : Bool) (hx : InRange h (asInt x)) (hy : InRange h (asInt y)) :
    Exact (signedOverflow sub h) [[p], [x], [y]] (overflow sub h p x y) := by
  have pre : (signedOverflow sub h).pre [[p], [x], [y]] := ⟨p, x, y, rfl, hx.1, hx.2, hy⟩
  have det := signedOverflow_det sub h (by unfold InRange at hx; omega)
  unfold overflow
  rw [overflowing_eq sub hx hy]
  split
  · rename_i low
    exact ⟨pre, (by decide : 1 < 3), ⟨p, x, y, rfl, .inr (.inl ⟨rfl, low, rfl⟩)⟩, det⟩
  · split
    · rename_i high
      exact ⟨pre, (by decide : 2 < 3), ⟨p, x, y, rfl, .inr (.inr ⟨rfl, high, rfl⟩)⟩, det⟩
    · rename_i lo hi
      exact ⟨pre, (by decide : 0 < 3), ⟨p, x, y, rfl, .inl
        ⟨rfl, Int.le_of_not_gt lo, Int.lt_of_not_ge hi, rfl⟩⟩, det⟩

theorem overflow_bounds (sub : Bool) (fit : h ≤ 2^128)
    (hx : InRange h (asInt x)) (_hy : InRange h (asInt y)) :
    ∃ q z, (overflow sub h p x y).outputs = [[q], [z]] ∧ InRange h (asInt z) :=
  ⟨_, _, rfl, encoded fit (overflowing_bounds sub (by unfold InRange at hx; omega) _ _)⟩

/-- A difference consumes one range check on either branch. -/
def diff (n : Nat) (p x y : Felt) : Answer :=
  let r := difference n (asInt x) (asInt y)
  ⟨r.1.toNat, [[p + 1], [Felt.ofInt r.2]]⟩

theorem diff_exact (twice : (n : Int) = 2*h)
    (hx : InRange h (asInt x)) (hy : InRange h (asInt y)) :
    Exact (intDiff n) [[p], [x], [y]] (diff n p x y) := by
  have near : Near n x y := by unfold InRange at hx hy; unfold Near; omega
  have pre : (intDiff n).pre [[p], [x], [y]] := ⟨p, x, y, rfl, near⟩
  unfold diff
  rw [difference_eq twice hx hy]
  split
  · rename_i lt
    exact ⟨pre, (by decide : 1 < 2), ⟨p, x, y, rfl, .inr ⟨rfl, lt, rfl⟩⟩, intDiff_det n⟩
  · rename_i ge
    exact ⟨pre, (by decide : 0 < 2), ⟨p, x, y, rfl, .inl
      ⟨rfl, Int.le_of_not_gt ge, rfl⟩⟩, intDiff_det n⟩

theorem diff_value (pos : 0 < n) (fit : n ≤ PRIME) (a b : Int) :
    ((Felt.ofInt (difference n a b).2).val : Int) = (difference n a b).2 := by
  obtain ⟨lo, hi⟩ := difference_bounds pos a b
  rw [Felt.val_ofInt, Int.emod_eq_of_lt lo (by omega), Int.toNat_of_nonneg lo]

theorem diff_bounds (twice : (n : Int) = 2*h)
    (hx : InRange h (asInt x)) (hy : InRange h (asInt y)) :
    ∃ q z, (diff n p x y).outputs = [[q], [z]] ∧ z.val < n := by
  unfold InRange at hx hy
  obtain ⟨lo, hi⟩ := difference_bounds (show 0 < n by omega) (asInt x) (asInt y)
  refine ⟨_, Felt.ofInt (difference n (asInt x) (asInt y)).2, rfl, ?_⟩
  rw [← Int.toNat_of_nonneg lo, Felt.ofInt_natCast, Felt.val_ofNat']
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- The wide multiplication primitive has no pointer input or output. -/
def wide (x y : Felt) : Answer := ⟨0, [[Felt.ofInt (product (asInt x) (asInt y))]]⟩

theorem wide_exact : Exact intWideMul [[x], [y]] (wide x y) := by
  refine ⟨⟨x, y, rfl⟩, Nat.zero_lt_one, ⟨rfl, x, y, rfl, rfl⟩, ?_⟩
  rintro _ _ _ _ _ _ ⟨rfl, a, b, rfl, rfl⟩ ⟨rfl, c, d, he, rfl⟩
  cases he
  exact ⟨rfl, rfl⟩

theorem wide_bounds (size : h * h < k) (fit : k ≤ 2^128)
    (hx : InRange h (asInt x)) (hy : InRange h (asInt y)) :
    ∃ z, (wide x y).outputs = [[z]] ∧ InRange k (asInt z) :=
  ⟨_, rfl, encoded fit (product_bounds size hx hy)⟩

/-- Signed narrowing is a membership test, including the negative endpoint. -/
def fromField (shift cost : Nat) (p x : Felt) : Answer :=
  match narrow shift (asInt x) with
  | some z => ⟨0, [[p + Felt.ofNat' cost], [Felt.ofInt z]]⟩
  | none => ⟨1, [[p + Felt.ofNat' 3]]⟩

variable {shift cost : Nat}

theorem fromField_exact (twice : n = 2 * shift) (fit : n ≤ 2^128) :
    Exact (intoInterval shift n cost 3) [[p], [x]] (fromField shift cost p x) := by
  have interval : (x + Felt.ofInt shift).val < n ↔ InRange shift (asInt x) := by
    have := x.isLt
    rw [Felt.val_add, Felt.ofInt_natCast, Felt.val_ofNat']
    unfold InRange asInt
    simp only [PRIME_eq] at *
    split <;> omega
  have det := intoInterval_det shift n cost 3
  by_cases h : -(shift : Int) ≤ asInt x ∧ asInt x < shift
  · rw [fromField, narrow, ite_eq_left h]
    simp only [ofInt_asInt]
    exact ⟨⟨p, x, rfl⟩, (by decide : 0 < 2), ⟨p, x, rfl, .inl ⟨rfl, rfl, interval.mpr h⟩⟩, det⟩
  · simp only [fromField, narrow, h, ite_false]
    exact ⟨⟨p, x, rfl⟩, (by decide : 1 < 2), ⟨p, x, rfl, .inr
      ⟨rfl, rfl, Nat.le_of_not_lt (fun lt => h (interval.mp lt))⟩⟩, det⟩

theorem fromField_bounds :
    let a := fromField shift cost p x
    (a.branch = 0 ∧ ∃ q z, a.outputs = [[q], [z]] ∧ InRange shift (asInt z)) ∨
    (a.branch = 1 ∧ ∃ q, a.outputs = [[q]]) := by
  by_cases h : -(shift : Int) ≤ asInt x ∧ asInt x < shift
  · rw [fromField, narrow, ite_eq_left h]
    refine .inl ⟨rfl, _, _, rfl, ?_⟩
    rwa [ofInt_asInt]
  · rw [fromField, narrow, ite_eq_right h]
    exact .inr ⟨rfl, _, rfl⟩

end HairyCairoSpec.Refine.MathSigned
