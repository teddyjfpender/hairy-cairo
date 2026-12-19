import HairyCairoSpec.Math.Signed
import HairyCairoSpec.Felt

/-! # Signed helper semantics for the five source widths

Inputs are ordinary bounded integers, including the negative endpoint.
Overflow is centered modular reduction in the mathematical signed type.
The product, when present, is computed without a field reduction. The
source score is embedded only at each explicit conversion to felt252.
-/

namespace HairyCairoSpec.Source.SignedOps

open Math.Signed

/-- Exact source widths of the comparison and arithmetic functions. -/
inductive Width where
  /-- The small function without a wide product. -/
  | i8
  /-- A signed sixteen-bit input. -/
  | i16
  /-- A signed thirty-two-bit input. -/
  | i32
  /-- A signed sixty-four-bit input. -/
  | i64
  /-- Full width with reverse comparison and inequality. -/
  | i128
  deriving DecidableEq, Repr

/-- Mathematical bit width. -/
def Width.bits : Width → Nat
  | .i8 => 8
  | .i16 => 16
  | .i32 => 32
  | .i64 => 64
  | .i128 => 128

/-- The range is [-half, half). -/
def Width.half (w : Width) : Nat := 2^(w.bits - 1)

theorem Width.bounds (w : Width) : 0 < w.half ∧ w.half ≤ 2^127 := by
  cases w <;> decide

/-- Every ordered pair from the complete signed domain at the chosen width. -/
structure Pair (w : Width) where
  /-- Left operand before encoding. -/
  a : Int
  /-- Right operand before encoding. -/
  b : Int
  /-- Exact signed left interval. -/
  left : InRange w.half a
  /-- Exact signed right interval. -/
  right : InRange w.half b

variable {w : Width}

/-- Both directions of overflow retain the wrapped value. -/
def Pair.wrap (u : Pair w) (sub : Bool) := overflowing sub w.half u.a u.b

/-- The cost of either overflow direction is one column. Successful narrow
arithmetic uses two columns. Full-width success uses one. -/
def advance (w : Width) (side : Ordering) : Nat :=
  if w = .i128 ∨ side ≠ .eq then 1 else 2

/-- Required range-check pointer advance, accounting for both comparisons
at full width and for the single comparison at all smaller widths. -/
def Pair.used (u : Pair w) : Nat :=
  (if w = .i128 then 2 else 1) + advance w (u.wrap false).1 + advance w (u.wrap true).1

/-- Only three of the four smaller entries include the product. -/
def Width.wide (v : Width) : Bool := v != .i8 && v != .i128

theorem product_fits (u : Pair w) (wide : w.wide) :
    InRange (2^(2*w.bits - 1)) (product u.a u.b) := by
  apply product_bounds _ u.left u.right
  cases w <;> first | decide | contradiction

/-- The calculation in the original comparison and signed arithmetic entries. -/
def Pair.score (u : Pair w) : Felt :=
  let s := u.wrap false
  let d := u.wrap true
  let lt : Felt := if u.a < u.b then 1 else 0
  if w = .i128 then
    let le : Felt := if u.a ≤ u.b then 10 else 0
    let eq : Felt := if u.a = u.b then 100 else 0
    let ne : Felt := if u.a ≠ u.b then 1000 else 0
    let over : Felt := (if s.1 ≠ .eq then 10000 else 0) + (if d.1 ≠ .eq then 20000 else 0)
    lt + le + eq + ne + over + Felt.ofInt s.2 + Felt.ofInt d.2
  else
    let eq : Felt := if u.a = u.b then 1 else 0
    let over : Felt := (if s.1 ≠ .eq then 1 else 0) + (if d.1 ≠ .eq then 2 else 0)
    let subtotal := Felt.ofInt s.2 + Felt.ofInt d.2 + lt + eq
    (if w.wide then subtotal + Felt.ofInt (product u.a u.b) else subtotal) + over

end HairyCairoSpec.Source.SignedOps
