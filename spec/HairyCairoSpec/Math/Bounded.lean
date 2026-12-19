/-! # Closed integer intervals and a two-cell range check

An integer in a legal interval has a unique residue modulo the supplied
modulus. Decoding uses the declared upper endpoint, so negative-only and
large positive intervals work without a fixed signed-width convention.
-/

namespace HairyCairoSpec.Math.Bounded

/-- Version of the interval and guarantee rules. -/
def version := "hc-math/bounded/v1"

/-- The bounds are signed integers and both endpoints are included. -/
inductive Op where
  /-- Test for zero and retain the original value on the second branch. -/
  | zero (lo hi : Int)
  /-- Convert to a nonzero type without changing the value. -/
  | wrap (lo hi : Int)
  /-- Discharge a single 32-bit range obligation. -/
  | verify
  deriving DecidableEq, Repr

/-- Smallest admissible integer. -/
def Op.lo : Op → Int
  | .zero l _ | .wrap l _ => l
  | .verify => 0

/-- Largest admissible integer. -/
def Op.hi : Op → Int
  | .zero _ h | .wrap _ h => h
  | .verify => 2^32 - 1

/-- The interval must be injectively representable. Zero testing needs zero
in the interval. Wrapping requires it to be absent from the entire interval. -/
def Legal (p : Int) (k : Op) : Prop :=
  -p < k.lo ∧ k.lo ≤ k.hi ∧ k.hi < p ∧ k.hi - k.lo < p ∧
  match k with
  | .zero l h => l ≤ 0 ∧ 0 ≤ h
  | .wrap l h => 0 < l ∨ h < 0
  | .verify => True

instance (p : Int) (k : Op) : Decidable (Legal p k) := by
  cases k <;> unfold Legal <;> infer_instance

/-- Raw mathematical membership, before encoding. -/
abbrev Admits (k : Op) (z : Int) : Prop := k.lo ≤ z ∧ z ≤ k.hi

/-- Signed representative chosen by the upper endpoint. -/
def read (p : Int) (k : Op) (r : Int) : Int := if r ≤ k.hi then r else r - p

/-- Canonical residue of an admitted integer. -/
def encode (p z : Int) : Int := if z < 0 then z + p else z

theorem roundtrip {p z : Int} {k : Op} (legal : Legal p k) (inside : Admits k z) :
    0 ≤ encode p z ∧ encode p z < p ∧ read p k (encode p z) = z := by
  unfold Legal at legal
  unfold Admits at inside
  unfold read encode
  split <;> split <;> omega

theorem unique {p x y : Int} {k : Op} (legal : Legal p k)
    (hx : Admits k x) (hy : Admits k y) (same : encode p x = encode p y) : x = y := by
  rw [← (roundtrip legal hx).2.2, same, (roundtrip legal hy).2.2]

theorem nonzero {p l h z : Int} (legal : Legal p (.wrap l h)) (inside : Admits (.wrap l h) z) :
    z ≠ 0 := by
  change l ≤ z ∧ z ≤ h at inside
  have : 0 < l ∨ h < 0 := legal.2.2.2.2
  omega

/-- The range checker consumes the input cell followed by this adjusted copy. -/
def adjusted (r : Nat) := r + (2^128 - 2^32)

theorem checks_iff (r : Nat) : r < 2^128 ∧ adjusted r < 2^128 ↔ r < 2^32 := by
  unfold adjusted
  omega

/-- Branch number and scalar results. Pointer addition uses canonical
residues. The other outputs are the original signed mathematical values. -/
def result (p : Nat) (k : Op) (pointer : Nat) (z : Int) : Nat × List Int := match k with
  | .zero .. => if z = 0 then (0, []) else (1, [z])
  | .wrap .. => (0, [z])
  | .verify => (0, [((pointer + 2) % p : Nat)])

end HairyCairoSpec.Math.Bounded
