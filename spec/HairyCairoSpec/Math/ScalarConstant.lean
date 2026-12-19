/-! # Immediate scalar constants

The payload is a mathematical integer. Check the raw integer in its
nominal source interval, then reduce it to a single residue. In particular
the field's own signed range is wider than a single residue system.
-/

namespace HairyCairoSpec.Math.ScalarConstant

/-- Named version for both direct and scalar nonzero constants. -/
def version := "hc-math/scalar-constant/v1"

/-- Base type of the constant, before any nonzero wrapper. -/
inductive Kind where
  /-- A field value admits signed representatives strictly between −p and p. -/
  | field
  /-- Fixed-width machine integer. -/
  | word (signed : Bool) (bits : Nat)
  /-- An explicitly declared closed interval. -/
  | bounded (lo hi : Int)
  /-- A packed 31-byte value. -/
  | bytes31
  /-- A Starknet contract address. -/
  | contract
  /-- A Starknet class hash. -/
  | classHash
  deriving DecidableEq, Repr

/-- Inclusive raw bounds. -/
def interval (p : Int) : Kind → Int × Int
  | .field => (1-p, p-1)
  | .word false bits => (0, 2^bits-1)
  | .word true bits => (-(2^(bits-1)), 2^(bits-1)-1)
  | .bounded lo hi => (lo, hi)
  | .bytes31 => (0, 2^248-1)
  | .contract | .classHash => (0, 2^251-1)

/-- Only the specified widths are legal machine operands. -/
def supported : Kind → Bool
  | .word _ bits => [8, 16, 32, 64, 128].contains bits
  | _ => true

/-- Only the numeric ranges are supported as wrapped nonzero constants. -/
def wrappable : Kind → Bool
  | .contract | .classHash => false
  | _ => true

/-- Legal source types have ordered endpoints. Except for the field, each
admitted interval has at most one representative of a given residue. -/
abbrev Legal (p : Int) (k : Kind) :=
  supported k = true ∧ -p < (interval p k).1 ∧ (interval p k).1 ≤ (interval p k).2 ∧
    (interval p k).2 < p ∧ (k ≠ .field → (interval p k).2 - (interval p k).1 < p)

/-- Membership is required on the original integer, before taking any residue. -/
abbrev Admits (p : Int) (k : Kind) (wrapped : Bool) (n : Int) :=
  Legal p k ∧ (interval p k).1 ≤ n ∧ n ≤ (interval p k).2 ∧
    (wrapped = true → wrappable k = true ∧ n ≠ 0)

/-- The expected mathematical result for an admissible source integer. -/
def residue (p n : Int) := if n < 0 then n + p else n

/-- When the interval is injective, its upper endpoint fixes the sign. -/
def decode (p : Int) (k : Kind) (r : Int) := if r ≤ (interval p k).2 then r else r - p

variable {p n : Int} {k : Kind} {wrapped : Bool}

theorem canonical (h : Admits p k wrapped n) :
    -p < n ∧ n < p ∧ 0 ≤ residue p n ∧ residue p n < p ∧ n % p = residue p n := by
  have low := h.1.2.1
  have high := h.1.2.2.2.1
  have left := h.2.1
  have right := h.2.2.1
  have bounds : 0 ≤ residue p n ∧ residue p n < p := by unfold residue; split <;> omega
  refine ⟨by omega, by omega, bounds.1, bounds.2, ?_⟩
  rw [← Int.emod_eq_of_lt bounds.1 bounds.2]
  unfold residue
  split
  · exact (Int.add_emod_right ..).symm
  · rfl

theorem nonzero (h : Admits p k true n) : residue p n ≠ 0 := by
  have low := (canonical h).1
  have nz := (h.2.2.2 rfl).2
  unfold residue
  split <;> omega

theorem recovers (h : Admits p k wrapped n) (distinct : k ≠ .field) :
    decode p k (residue p n) = n := by
  have span := h.1.2.2.2.2 distinct
  have left := h.2.1
  have right := h.2.2.1
  unfold decode residue
  split <;> omega

end HairyCairoSpec.Math.ScalarConstant
