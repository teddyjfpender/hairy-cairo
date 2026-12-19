/-! # Unsigned arithmetic, version 1

The laws refer only to natural numbers. A modulus m denotes the half-open
interval [0,m). The bit-width operations use m = 2^bits. No generated code,
machine arithmetic, field representation or reference answer enters here.
-/

namespace HairyCairoSpec.Math.Unsigned

/-- Version of the mathematical rules, independent of compiler release numbers. -/
def version : String := "hc-math/uint/v1"

/-- Low limb with carry, borrow or product overflow. -/
structure Result where
  /-- Magnitude after reduction to the destination width. -/
  value : Nat
  /-- True exactly when the ordinary result lies outside the unsigned width. -/
  overflow : Bool
  deriving Repr, DecidableEq

/-- Compute a residue and carry. -/
def addMod (m a b : Nat) : Result := ⟨(a + b) % m, decide (m ≤ a + b)⟩

/-- Add one modulus before subtracting so the subtraction never truncates
for inputs in [0,m). -/
def subMod (m a b : Nat) : Result := ⟨(a + m - b) % m, decide (a < b)⟩

/-- Unsigned addition at any bit width. -/
def unsignedAdd (bits : Nat) : Nat → Nat → Result := addMod (2 ^ bits)

/-- Unsigned subtraction at any bit width. -/
def unsignedSub (bits : Nat) : Nat → Nat → Result := subMod (2 ^ bits)

/-- Independent specification as an ordinary sum, with no remainder operation. -/
def Sum (m a b : Nat) (r : Result) : Prop :=
  r.value < m ∧ a + b = r.value + if r.overflow then m else 0

/-- Independent specification as an ordinary equality, with no subtraction. -/
def Difference (m a b : Nat) (r : Result) : Prop :=
  r.value < m ∧ a + (if r.overflow then m else 0) = b + r.value

theorem carry {m a b : Nat} : (addMod m a b).overflow = true ↔ m ≤ a + b :=
  decide_eq_true_iff

theorem borrow {m a b : Nat} : (subMod m a b).overflow = true ↔ a < b :=
  decide_eq_true_iff

theorem add_spec {m a b : Nat} (ha : a < m) (hb : b < m) : Sum m a b (addMod m a b) := by
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  simp only [addMod, decide_eq_true_eq]
  split
  · rename_i h
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.add_zero]

theorem sub_spec {m a b : Nat} (ha : a < m) (hb : b < m) : Difference m a b (subMod m a b) := by
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  simp only [subMod, decide_eq_true_eq]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- No second carry or value can reconstruct the same ordinary sum. -/
theorem Sum.unique {m a b : Nat} {r s : Result} (x : Sum m a b r) (y : Sum m a b s) : r = s := by
  rcases r with ⟨v, f⟩
  rcases s with ⟨w, g⟩
  cases f <;> cases g <;> simp [Sum] at * <;> omega

/-- A borrow cannot be changed by changing the residue. -/
theorem Difference.unique {m a b : Nat} {r s : Result}
    (x : Difference m a b r) (y : Difference m a b s) : r = s := by
  rcases r with ⟨v, f⟩
  rcases s with ⟨w, g⟩
  cases f <;> cases g <;> simp [Difference] at * <;> omega

/-- Existence and uniqueness over the entire input domain, including width zero. -/
theorem add_total {bits a b : Nat} (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) :
    ∃ r, Sum (2 ^ bits) a b r ∧ ∀ s, Sum (2 ^ bits) a b s → s = r :=
  ⟨unsignedAdd bits a b, add_spec ha hb, fun _ h => h.unique (add_spec ha hb)⟩

theorem sub_total {bits a b : Nat} (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) :
    ∃ r, Difference (2 ^ bits) a b r ∧ ∀ s, Difference (2 ^ bits) a b s → s = r :=
  ⟨unsignedSub bits a b, sub_spec ha hb, fun _ h => h.unique (sub_spec ha hb)⟩

/-- Zero divisors have no result in the safe unsigned division domain. -/
def divmod (a b : Nat) : Option (Nat × Nat) :=
  if b = 0 then none else some (a / b, a % b)

/-- Euclidean division characterized without quotient or remainder functions.
The bound on the remainder excludes zero divisors without a separate premise. -/
theorem divmod_iff (a b q r : Nat) :
    divmod a b = some (q, r) ↔ a = q * b + r ∧ r < b := by
  constructor
  · unfold divmod
    split
    · exact nofun
    · intro eq
      cases eq
      rw [Nat.mul_comm, Nat.div_add_mod]
      exact ⟨rfl, Nat.mod_lt _ (by omega)⟩
  · rintro ⟨eq, small⟩
    have hq : a / b = q := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    have hr : a % b = r := by rw [eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
    simp [divmod, show b ≠ 0 by omega, hq, hr]

/-- The exact product fits the double-width destination without reduction. -/
theorem mul_bound {bits a b : Nat} (ha : a < 2 ^ bits) (hb : b < 2 ^ bits) :
    a * b < 2 ^ (bits + bits) := by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

/-- A wrapped product carries one overflow flag regardless of the high limb's value. -/
def mulMod (m a b : Nat) : Result := ⟨(a * b) % m, decide (m ≤ a * b)⟩

/-- Every valid decomposition has a narrow high limb. The low limb and the
nonzero test on the high limb determine the entire wrapping and overflow answer. -/
theorem product_split {m a b hi lo : Nat} (ha : a < m) (hb : b < m)
    (reconstruct : a * b = hi * m + lo) (small : lo < m) :
    hi < m ∧ mulMod m a b = ⟨lo, decide (hi ≠ 0)⟩ := by
  have pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) small
  have eq := (divmod_iff ..).mpr ⟨reconstruct, small⟩
  simp only [divmod, Nat.ne_of_gt pos, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at eq
  rw [← eq.1, ← eq.2]
  refine ⟨(Nat.div_lt_iff_lt_mul pos).mpr (Nat.mul_lt_mul_of_lt_of_lt ha hb), ?_⟩
  by_cases over : m ≤ a * b
  · simp [mulMod, over, Nat.ne_of_gt (Nat.div_pos over pos)]
  · simp [mulMod, over, Nat.div_eq_of_lt (Nat.lt_of_not_ge over)]

/-- Characterization by adjacent ordinary squares fixes both rounding and uniqueness. -/
theorem sqrt_iff (x r : Nat) : Nat.sqrt x = r ↔ r * r ≤ x ∧ x < (r + 1) * (r + 1) := by
  constructor
  · rintro rfl
    exact ⟨Nat.sqrt_le x, Nat.lt_succ_sqrt x⟩
  · rintro ⟨lo, hi⟩
    have h₁ : ¬ r + 1 ≤ x.sqrt := fun h =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_self_le_mul_self h) (Nat.sqrt_le x)) hi
    have h₂ : ¬ x.sqrt + 1 ≤ r := fun h =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_self_le_mul_self h) lo) (Nat.lt_succ_sqrt x)
    omega

/-- A checked cast preserves the entire input or fails. It never takes a residue. -/
def narrow (m x : Nat) : Option Nat := if x < m then some x else none

theorem narrow_iff (m x y : Nat) : narrow m x = some y ↔ x < m ∧ y = x := by
  unfold narrow
  split <;> simp_all [eq_comm] <;> omega

/-- For a nontrivial high limb, Euclidean division gives both exact limbs. -/
theorem split_spec {m x : Nat} (hm : 0 < m) (hx : m ≤ x) (bound : x < m * m) :
    0 < x / m ∧ x / m < m ∧ x % m < m ∧ x = x / m * m + x % m := by
  have law := (divmod_iff x m (x / m) (x % m)).mp (by simp [divmod, Nat.ne_of_gt hm])
  exact ⟨Nat.div_pos hx hm, (Nat.div_lt_iff_lt_mul hm).mpr bound, law.2, law.1⟩

/-- Compare by the two natural order inequalities, independently of field
subtraction, branch numbering or a compiler's equality implementation. -/
def equalNat (a b : Nat) : Bool := decide (a ≤ b ∧ b ≤ a)

theorem equalNat_iff (a b : Nat) : equalNat a b = true ↔ a = b := by
  rw [equalNat, decide_eq_true_iff]
  omega

theorem equalNat_eq_beq (a b : Nat) : equalNat a b = (a == b) := by
  by_cases h : a = b
  · exact ((equalNat_iff a b).mpr h).trans (beq_iff_eq.mpr h).symm
  · have e : equalNat a b ≠ true := fun p => h ((equalNat_iff a b).mp p)
    have f : (a == b) ≠ true := fun p => h (beq_iff_eq.mp p)
    simp_all

end HairyCairoSpec.Math.Unsigned
