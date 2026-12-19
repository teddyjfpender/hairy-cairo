/-! # Finite gas-charged loops

The external counter must have enough headroom for the largest net refund.
Inside the loop, an integer offset bounds the live counter relative to
the entry value. Only a negative offset can justify a recursive call.
-/

namespace HairyCairoSpec.Math.Charged

/-- Entry condition for a 64-bit gas counter with a funded credit. -/
abbrev Admits (room gas : Nat) := gas + room < 2^64

/-- Amount of headroom needed for a single charge and a final refund. -/
def margin (charge refund : Nat) := refund - charge

/-- Uniform sharp threshold, covering both failed and successful withdrawals. -/
theorem threshold (charge refund gas : Nat) (payable : charge ≤ gas) :
    Admits (margin charge refund) gas ↔ gas < 2^64 ∧ gas - charge + refund < 2^64 := by
  unfold Admits margin
  omega

/-- The exact first inadmissible input overflows on the funded terminal path. -/
theorem first_unsafe {charge refund : Nat} (over : charge ≤ refund) (small : refund < 2^64) :
    let gas := 2^64 - margin charge refund
    charge ≤ gas ∧ gas - charge + refund = 2^64 ∧ ¬ Admits (margin charge refund) gas := by
  unfold Admits margin
  dsimp only
  omega

/-- Prepaying the verifier's full entry wallet is sufficient whenever it
covers the maximum possible credit. -/
theorem funded {room gas reserve : Nat} (h : room ≤ reserve)
    (paid : Admits reserve gas) : Admits room gas := by unfold Admits at *; omega

/-- Current gas may be less than the bound after a nested computation. -/
def Within (start : Nat) (offset : Int) (gas : Nat) : Prop :=
  (gas : Int) ≤ start + offset

variable {room start gas k : Nat} {offset : Int}

theorem Within.debit (atStep : Within start offset gas) (ok : k ≤ gas) :
    Within start (offset - k) (gas - k) := by unfold Within at *; omega

theorem Within.credit (atStep : Within start offset gas) (paid : Admits room start)
    (budget : offset + k ≤ room) :
    gas + k < 2^64 ∧ Within start (offset + k) (gas + k) := by
  unfold Within Admits at *
  omega

theorem Within.decreases (atStep : Within start offset gas) (paid : Admits room start)
    (strict : offset < 0) : gas < start ∧ Admits room gas := by
  unfold Within Admits at *
  omega

theorem Within.returned (atStep : Within start offset gas) (bound : offset ≤ room) :
    gas ≤ start + room := by unfold Within at *; omega

end HairyCairoSpec.Math.Charged
