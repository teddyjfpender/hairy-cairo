import HairyCairoSpec.Math.Unsigned
import HairyCairoSpec.Sierra.Libfuncs.Uint
import HairyCairoSpec.Sierra.Libfuncs.Arith
import HairyCairoSpec.Sierra.Libfuncs.Divmod
import HairyCairoSpec.Sierra.Libfuncs.Felt252
import HairyCairoSpec.Sierra.Libfuncs.Sqrt
import HairyCairoSpec.Sierra.Libfuncs.FromFelt
import HairyCairoSpec.Sierra.Libfuncs.Locals

/-! # Exact unsigned mathematical results for Sierra primitives

A bridge fixes the entire branch and output tuple, including range-check
pointers. Field embedding is justified by bounds before any result is used.
The logical preconditions remain explicit. -/

namespace HairyCairoSpec.Refine.MathUnsigned

open Sierra Math.Unsigned

/-- The branch and all returned cells in Sierra order. -/
structure Answer where
  /-- Zero-based branch. -/
  branch : Nat
  /-- One list of cells per result variable. -/
  outputs : List Value
  deriving DecidableEq, Repr

/-- An admissible input has this result, and no other result is permitted. -/
structure Exact (sem : LibfuncSem) (xs : List Value) (answer : Answer) : Prop where
  /-- Semantic admission at the actual inputs. -/
  typed : sem.pre xs
  /-- The predicted branch is declared. -/
  declared : answer.branch < sem.branches
  /-- Forward direction, including actual existence of a Sierra outcome. -/
  valid : sem.rel answer.branch xs answer.outputs
  /-- Every alternative permitted outcome agrees on the entire answer. -/
  det : sem.Deterministic

theorem Exact.iff {sem : LibfuncSem} {xs : List Value} {answer : Answer}
    (proof : Exact sem xs answer) (b : Nat) (ys : List Value) :
    sem.rel b xs ys ↔ b = answer.branch ∧ ys = answer.outputs := by
  constructor
  · exact fun h => proof.det xs _ _ _ _ proof.typed h proof.valid
  · rintro ⟨rfl, rfl⟩
    exact proof.valid

/-- Recover the ordinary natural without modular aliasing. -/
theorem read_nat {k n : Nat} (small : k < n) (fits : n ≤ PRIME) :
    (Felt.ofNat' k).val = k := by
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small fits)]

/-- Either unsigned wrapping operation advances the range-check pointer once. -/
def wrap (p : Felt) (r : Result) : Answer :=
  ⟨r.overflow.toNat, [[p + 1], [Felt.ofNat' r.value]]⟩

variable {n : Nat} {p x y : Felt}

theorem add_result {r : Result} (fits : n ≤ PRIME) (hx : x.val < n) (hy : y.val < n)
    (law : Sum n x.val y.val r) :
    Exact (uintOverflowingAdd n) [[p], [x], [y]] (wrap p r) := by
  obtain ⟨bound, reconstruct⟩ := law
  refine ⟨⟨p, x, y, rfl, hx, hy⟩, ?_, ⟨p, x, y, Felt.ofNat' r.value, rfl, rfl, ?_⟩,
    uintOverflowingAdd_det n⟩
  · simp only [wrap, uintOverflowingAdd]
    cases r.overflow <;> decide
  · rw [read_nat bound fits]
    cases h : r.overflow <;> simp [wrap, h] at reconstruct ⊢ <;> omega

theorem sub_result {r : Result} (fits : n ≤ PRIME) (hx : x.val < n) (hy : y.val < n)
    (law : Difference n x.val y.val r) :
    Exact (uintOverflowingSub n) [[p], [x], [y]] (wrap p r) := by
  obtain ⟨bound, reconstruct⟩ := law
  refine ⟨⟨p, x, y, rfl, hx, hy⟩, ?_, ⟨p, x, y, Felt.ofNat' r.value, rfl, rfl, ?_⟩,
    uintOverflowingSub_det n⟩
  · simp only [wrap, uintOverflowingSub]
    cases r.overflow <;> decide
  · rw [read_nat bound fits]
    cases h : r.overflow <;> simp [wrap, h] at reconstruct ⊢ <;> omega

theorem add_exact (fits : n ≤ PRIME) (hx : x.val < n) (hy : y.val < n) :
    Exact (uintOverflowingAdd n) [[p], [x], [y]] (wrap p (addMod n x.val y.val)) :=
  add_result fits hx hy (add_spec hx hy)

theorem sub_exact (fits : n ≤ PRIME) (hx : x.val < n) (hy : y.val < n) :
    Exact (uintOverflowingSub n) [[p], [x], [y]] (wrap p (subMod n x.val y.val)) :=
  sub_result fits hx hy (sub_spec hx hy)

theorem add_progress (fits : n ≤ PRIME) (hx : x.val < n) (hy : y.val < n) :
    ∃ b outs, (uintOverflowingAdd n).rel b [[p], [x], [y]] outs :=
  ⟨_, _, (add_exact (p := p) fits hx hy).valid⟩

theorem sub_progress (fits : n ≤ PRIME) (hx : x.val < n) (hy : y.val < n) :
    ∃ b outs, (uintOverflowingSub n).rel b [[p], [x], [y]] outs :=
  ⟨_, _, (sub_exact (p := p) fits hx hy).valid⟩

theorem add_preserves {b : Nat} {outs : List Value} (hx : x.val < n) (hy : y.val < n)
    (h : (uintOverflowingAdd n).rel b [[p], [x], [y]] outs) :
    b < 2 ∧ ∃ q z : Felt, outs = [[q], [z]] ∧ z.val < n := by
  obtain ⟨_, _, _, r, he, rfl, h⟩ := h
  cases he
  exact ⟨by omega, _, r, rfl, by omega⟩

theorem sub_preserves {b : Nat} {outs : List Value} (hx : x.val < n) (hy : y.val < n)
    (h : (uintOverflowingSub n).rel b [[p], [x], [y]] outs) :
    b < 2 ∧ ∃ q z : Felt, outs = [[q], [z]] ∧ z.val < n := by
  obtain ⟨_, _, _, r, he, rfl, h⟩ := h
  cases he
  exact ⟨by omega, _, r, rfl, by omega⟩

/-- Compare natural values, preserving the no-output convention for both arms. -/
def equal (x y : Felt) : Answer :=
  ⟨if equalNat x.val y.val then 1 else 0, []⟩

theorem eq_exact : Exact uintEq [[x], [y]] (equal x y) := by
  simp only [equal, equalNat_iff]
  refine ⟨⟨x, y, rfl⟩, ?_, ⟨x, y, rfl, rfl, ?_⟩, uintEq_det⟩
  · simp only [uintEq]; split <;> decide
  · by_cases h : x.val = y.val
    · exact .inr ⟨by simp [h], Fin.ext h⟩
    · exact .inl ⟨by simp [h], fun e => h (congrArg Fin.val e)⟩

/-- The nonzero branch returns the original nonzero value. -/
def isZero (x : Felt) : Answer :=
  if equalNat x.val 0 then ⟨0, []⟩ else ⟨1, [[x]]⟩

theorem zero_exact : Exact felt252IsZero [[x]] (isZero x) := by
  simp only [isZero, equalNat_iff]
  refine ⟨⟨x, rfl⟩, ?_, ⟨x, rfl, ?_⟩, felt252IsZero_det⟩
  · split <;> simp [felt252IsZero]
  · by_cases h : x.val = 0
    · rw [ite_eq_left h]; exact .inl ⟨rfl, Fin.ext h, rfl⟩
    · rw [ite_eq_right h]; exact .inr ⟨rfl, fun e => h (congrArg Fin.val e), rfl⟩

/-- The widening operation returns the entire ordinary product. -/
def product (x y : Felt) : Answer := ⟨0, [[Felt.ofNat' (x.val * y.val)]]⟩

theorem mul_exact (fits : n * n ≤ PRIME) (hx : x.val < n) (hy : y.val < n) :
    Exact (uintWideMul n) [[x], [y]] (product x y) :=
  ⟨⟨x, y, rfl, hx, hy⟩, Nat.zero_lt_one,
    ⟨rfl, x, y, _, rfl, rfl, read_nat (Nat.mul_lt_mul_of_lt_of_lt hx hy) fits⟩, uintWideMul_det n⟩

/-- Euclidean quotient and remainder, with the caller-selected resource advance. -/
def division (cells : Nat) (p : Felt) (q r : Nat) : Answer :=
  ⟨0, [[p + Felt.ofNat' cells], [Felt.ofNat' q], [Felt.ofNat' r]]⟩

private theorem quotient_cells {q r : Nat} (law : x.val = q * y.val + r ∧ r < y.val) :
    0 < y.val ∧ (Felt.ofNat' q).val = x.val / y.val ∧ (Felt.ofNat' r).val = x.val % y.val := by
  have hd := (divmod_iff ..).mpr law
  have pos : 0 < y.val := Nat.lt_of_le_of_lt (Nat.zero_le _) law.2
  unfold divmod at hd
  rw [ite_eq_right (Nat.ne_of_gt pos)] at hd
  cases hd
  exact ⟨pos, read_nat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt) (Nat.le_refl _),
    read_nat law.2 (Nat.le_of_lt y.isLt)⟩

theorem div_exact {q r : Nat} (hx : x.val < n) (hy : y.val < n)
    (law : x.val = q * y.val + r ∧ r < y.val) :
    Exact (uintSafeDivmod n) [[p], [x], [y]] (division 3 p q r) := by
  obtain ⟨pos, hq, hr⟩ := quotient_cells (x := x) (y := y) law
  exact ⟨⟨p, x, y, rfl, hx, hy, pos⟩, Nat.zero_lt_one,
    ⟨rfl, p, x, y, _, _, rfl, rfl, hq, hr⟩, uintSafeDivmod_det n⟩

/-- Each permitted product and division agrees with the mathematical low
limb and overflow bit. Both the ordinary and singleton checks apply to this
same dividend. Neither stage can fail or select an alternative result. -/
theorem split_product_exact (fits : n * n ≤ PRIME) (hn : n < PRIME)
    (hx : x.val < n) (hy : y.val < n) :
    Exact (uintWideMul n) [[x], [y]] (product x y) ∧
    ∃ q r : Nat, q < n ∧ r < n ∧ mulMod n x.val y.val = ⟨r, decide (q ≠ 0)⟩ ∧
      let inputs := [[p], [Felt.ofNat' (x.val * y.val)], [Felt.ofNat' n]]
      Exact (rangedDivmod (n * n) (n + 1)) inputs (division 3 p q r) ∧
      Exact (constantDivmod (n * n) n) inputs (division 3 p q r) := by
  have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  let q := x.val * y.val / n
  let r := x.val * y.val % n
  have law := (divmod_iff (x.val * y.val) n q r).mp (by simp [divmod, Nat.ne_of_gt pos, q, r])
  obtain ⟨small, value⟩ := product_split hx hy law.1 law.2
  refine ⟨mul_exact fits hx hy, q, r, small, law.2, value, ?_⟩
  have bound := Nat.mul_lt_mul_of_lt_of_lt hx hy
  have hp := read_nat bound fits
  have hd := read_nat hn (Nat.le_refl _)
  obtain ⟨positive, hq, hr⟩ := quotient_cells (q := q) (r := r)
    (x := Felt.ofNat' (x.val * y.val)) (y := Felt.ofNat' n) (by rw [hp, hd]; exact law)
  have typed : (Felt.ofNat' (x.val * y.val)).val < n * n := by rw [hp]; exact bound
  constructor
  · exact ⟨⟨p, _, _, rfl, typed, by rw [hd]; omega, positive⟩, Nat.zero_lt_one,
      ⟨rfl, p, _, _, _, _, rfl, rfl, hq, hr⟩, rangedDivmod_det _ _⟩
  · exact ⟨⟨p, _, _, rfl, typed, hd, pos⟩, Nat.zero_lt_one,
      ⟨rfl, p, _, _, _, _, rfl, rfl, hq, hr⟩, constantDivmod_det _ _⟩

theorem div128_exact {q r : Nat} (hx : x.val < 2^128) (hy : y.val < 2^128)
    (law : x.val = q * y.val + r ∧ r < y.val) :
    Exact uint128Divmod [[p], [x], [y]] (division 4 p q r) := by
  obtain ⟨pos, hq, hr⟩ := quotient_cells (x := x) (y := y) law
  exact ⟨⟨p, x, y, rfl, hx, hy, pos⟩, Nat.zero_lt_one,
    ⟨rfl, p, x, y, _, _, rfl, rfl, hq, hr⟩, uint128Divmod_det⟩

/-- Rounded down, consuming exactly four range checks. -/
def root (p x : Felt) : Answer := ⟨0, [[p + Felt.ofNat' 4], [Felt.ofNat' x.val.sqrt]]⟩

theorem sqrt_exact (hx : x.val < 2^128) : Exact uintSqrt [[p], [x]] (root p x) := by
  refine ⟨⟨p, x, rfl, hx⟩, Nat.zero_lt_one, ⟨rfl, p, x, Felt.ofNat' x.val.sqrt, rfl, rfl, ?_⟩, uintSqrt_det⟩
  have le := Nat.le_trans (Nat.le_mul_self _) (Nat.sqrt_le x.val)
  rw [read_nat (Nat.lt_of_le_of_lt le x.isLt) (Nat.le_refl _)]
  exact (sqrt_iff ..).mp rfl

/-- The canonical field embedding preserves the ordinary unsigned value. -/
theorem toField_exact : Exact passthrough [[x]] ⟨0, [[Felt.ofNat' x.val]]⟩ := by
  rw [show Felt.ofNat' x.val = x from Fin.ext (read_nat x.isLt (Nat.le_refl _))]
  exact ⟨trivial, Nat.zero_lt_one, ⟨rfl, rfl⟩, passthrough_det⟩

/-- A failed checked cast returns only the advanced range-check pointer. -/
def fromField (m : Nat) (p x : Felt) (success : Nat := 2) (failure : Nat := 3) : Answer :=
  match narrow m x.val with
  | some v => ⟨0, [[p + Felt.ofNat' success], [Felt.ofNat' v]]⟩
  | none => ⟨1, [[p + Felt.ofNat' failure]]⟩

theorem fromField_exact {uses : Nat} :
    Exact (intoInterval 0 n uses 3) [[p], [x]] (fromField n p x uses) := by
  have e : Felt.ofNat' x.val = x := Fin.ext (read_nat x.isLt (Nat.le_refl _))
  have z : x + Felt.ofInt (0 : Nat) = x := by change x + 0 = x; simp
  by_cases h : x.val < n
  · simp only [fromField, narrow, h, ite_true, e]
    exact ⟨⟨p, x, rfl⟩, (by decide : 0 < 2), ⟨p, x, rfl, .inl ⟨rfl, rfl, by rw [z]; exact h⟩⟩,
      intoInterval_det 0 n uses 3⟩
  · simp only [fromField, narrow, h, ite_false]
    exact ⟨⟨p, x, rfl⟩, (by decide : 1 < 2), ⟨p, x, rfl, .inr ⟨rfl, rfl, by rw [z]; omega⟩⟩,
      intoInterval_det 0 n uses 3⟩

theorem downcast_exact {source : Nat} (hx : x.val < source) :
    Exact (downcast source n) [[p], [x]] (fromField n p x 1 1) := by
  have e : Felt.ofNat' x.val = x := Fin.ext (read_nat x.isLt (Nat.le_refl _))
  by_cases h : x.val < n
  · simp only [fromField, narrow, h, ite_true, e]
    exact ⟨⟨p, x, rfl, hx⟩, (by decide : 0 < 2), ⟨p, x, rfl, .inl ⟨rfl, h, rfl⟩⟩, downcast_det _ _⟩
  · simp only [fromField, narrow, h, ite_false]
    exact ⟨⟨p, x, rfl, hx⟩, (by decide : 1 < 2), ⟨p, x, rfl, .inr ⟨rfl, Nat.le_of_not_lt h, rfl⟩⟩,
      downcast_det _ _⟩

/-- Full width conversion returns high then low when one limb cannot suffice. -/
def limbs (p x : Felt) : Answer :=
  if x.val < 2^128 then ⟨0, [[p + Felt.ofNat' 1], [x]]⟩ else
    ⟨1, [[p + Felt.ofNat' 3], [Felt.ofNat' (x.val / 2^128)], [Felt.ofNat' (x.val % 2^128)]]⟩

theorem limbs_exact : Exact uint128sFromFelt [[p], [x]] (limbs p x) := by
  unfold limbs
  split
  · rename_i h
    exact ⟨⟨p, x, rfl⟩, (by decide : 0 < 2), ⟨p, x, rfl, .inl ⟨rfl, rfl, h⟩⟩, uint128sFromFelt_det⟩
  · rename_i h
    have hi := Nat.lt_of_lt_of_le x.isLt (by decide : PRIME ≤ 2^128 * 2^128)
    obtain ⟨nz, hq, hr, law⟩ := split_spec (by decide : 0 < 2^128) (Nat.le_of_not_lt h) hi
    refine ⟨⟨p, x, rfl⟩, (by decide : 1 < 2), ⟨p, x, rfl, .inr ⟨rfl, _, _, rfl, ?_⟩⟩, uint128sFromFelt_det⟩
    have fits : 2^128 ≤ PRIME := by decide
    rw [read_nat hq fits, read_nat hr fits]
    exact ⟨Nat.ne_of_gt nz, hr, law⟩

end HairyCairoSpec.Refine.MathUnsigned
