/-! # Immediate constants for an unsigned integer in two 128-bit limbs

The mathematical result is a single 256-bit number. Its unique two-cell
representation lists the low limb first.
-/

namespace HairyCairoSpec.Math.PairConstant

/-- The local pair check has a separate version from scalar constants. -/
def version := "hc-math/u256-constant/v1"

/-- Raw limb bounds apply before reduction in the machine field. -/
abbrev Limb (z : Int) := 0 ≤ z ∧ z < 2^128

/-- A NonZero wrapper requires at least one nonzero limb. -/
abbrev Admits (wrapped : Bool) (lo hi : Int) :=
  Limb lo ∧ Limb hi ∧ (wrapped = true → lo ≠ 0 ∨ hi ≠ 0)

/-- Mathematical value represented by two admitted limbs. -/
def value (lo hi : Int) : Nat := lo.toNat + 2^128 * hi.toNat

/-- Unique decomposition into low and high limbs. -/
def split (n : Nat) : List Nat := [n % 2^128, n / 2^128]

variable {wrapped : Bool} {lo hi : Int} {n : Nat}

theorem bounded (h : Admits wrapped lo hi) : value lo hi < 2^256 := by
  unfold value
  unfold Admits Limb at h
  omega

theorem nonzero (h : Admits true lo hi) : 0 < value lo hi := by
  unfold value
  have nz := h.2.2 rfl
  unfold Admits Limb at h
  omega

theorem decode_encode (h : Admits wrapped lo hi) :
    split (value lo hi) = [lo.toNat, hi.toNat] := by
  simp [split, value]
  unfold Admits Limb at h
  omega

theorem unique {a b : Int} (h : Admits wrapped lo hi) (h' : Admits wrapped a b)
    (same : value lo hi = value a b) : lo = a ∧ hi = b := by
  have limbs := congrArg split same
  rw [decode_encode h, decode_encode h'] at limbs
  simp only [List.cons.injEq] at limbs
  unfold Admits Limb at h h'
  omega

/-- Every value in the mathematical domain has legal source limbs. -/
theorem represents (small : n < 2^256) (nz : wrapped = true → 0 < n) :
    ∃ lo hi, Admits wrapped lo hi ∧ value lo hi = n := by
  refine ⟨((n % 2^128 : Nat) : Int), ((n / 2^128 : Nat) : Int), ?_⟩
  simp only [Admits, Limb, value, Int.toNat_natCast]
  refine ⟨⟨by omega, by omega, ?_⟩, Nat.mod_add_div _ _⟩
  intro w
  have := nz w
  omega

end HairyCairoSpec.Math.PairConstant
