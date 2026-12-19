import HairyCairoSpec.Refine.AutomaticTrim

/-! # Exact increment and decrement intervals for loop counters -/

namespace HairyCairoSpec.Refine.Charged

open Sierra TypedFlow

/-- The proper subintervals below must be inhabited and fit a bounded carry. -/
structure Width where
  /-- Bit width of the original unsigned argument. -/
  bits : Nat
  /-- Admission bounds for both endpoint complements. -/
  limits : 3 ≤ 2^bits ∧ 2^bits ≤ 2^128

namespace Width

variable (w : Width)

/-- All values other than the unsigned maximum. -/
def low : Cell :=
  .carry (2^w.bits-2) (by have h := w.limits; omega)

/-- All positive values through the unsigned maximum. -/
def high : Cell :=
  .positive 1 (↑(2^w.bits : Nat)-1) (by
    have h := w.limits
    have p : 2^128 < PRIME := by decide
    omega) false

/-- Exclude precisely the maximum before an increment. -/
def trimMax : Rule (fun _ => boundedTrim (↑(2^w.bits : Nat)-1)) := by
  have eq : (↑(2^w.bits-1 : Nat) : Int) = ↑(2^w.bits : Nat)-1 := by
    have h := w.limits
    omega
  rw [← eq]
  refine trimEndpoint w.bits (2^w.bits-1) w.low ?_ ?_
  · have h := w.limits
    have p : 2^128 < PRIME := by decide
    omega
  · intro x ok diff
    change x.val ≤ 2^w.bits-2
    omega

/-- Exclude precisely zero before a decrement. -/
def trimMin : Rule (fun _ => boundedTrim 0) :=
  trimEndpoint w.bits 0 w.high (by decide) fun x ok diff => by
    change 1 ≤ (x.val : Int) ∧ (x.val : Int) ≤ ↑(2^w.bits : Nat)-1
    omega

theorem subtract_one {x y : Felt} (hx : w.high.ok x)
    (hy : (Cell.positive 1 1 (by decide) false).ok y) :
    (x-y).val + 1 = x.val ∧ w.low.ok (x-y) := by
  change 1 ≤ (x.val : Int) ∧ (x.val : Int) ≤ ↑(2^w.bits : Nat)-1 at hx
  change 1 ≤ (y.val : Int) ∧ (y.val : Int) ≤ 1 at hy
  change _ ∧ (x-y).val ≤ 2^w.bits-2
  have eq : PRIME - y.val + x.val = (x.val - 1) + PRIME := by omega
  rw [Felt.val_sub,eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  omega

/-- The only permitted subtraction here is a positive counter minus one. -/
def decrement : Rule (fun _ => felt252BinOp (· - ·)) :=
  single _ [scalar w.high,scalar (.positive 1 1 (by decide) false)] [scalar w.low]
    (fun vs => [[part (vs.headD []) 0 - part (vs[1]?.getD []) 0]]) (felt252BinOp_det _)
    fun _ typed => by
      obtain ⟨x,_,rfl,hx,h⟩ := takeCell typed
      obtain ⟨y,_,rfl,hy,he⟩ := takeCell h
      cases he
      exact ⟨.cons (.cons (w.subtract_one hx hy).2 .nil) .nil,⟨x,y,rfl⟩,rfl,x,y,rfl,rfl⟩

/-- Restore the same word after an exact increment. -/
def fromHigh : Rule (fun _ => passthrough) :=
  coerce w.high (.word w.bits) fun x hx => by
    change 1 ≤ (x.val : Int) ∧ (x.val : Int) ≤ ↑(2^w.bits : Nat)-1 at hx
    change x.val < 2^w.bits
    omega

/-- Restore the same word after an exact decrement. -/
def fromLow : Rule (fun _ => passthrough) :=
  coerce w.low (.word w.bits) fun x hx => by
    have h := w.limits
    change x.val ≤ 2^w.bits-2 at hx
    change x.val < 2^w.bits
    omega

end Width

end HairyCairoSpec.Refine.Charged
