import HairyCairoSpec.Trust.Qualify
import HairyCairoSpec.Refine.RcSegment

/-! # The range-check segment contract (`RcSegment`, issue #44)

`Refine.RcSegment` is the premise the range-check theorems use. This file
proves that it follows from the cairo-vm-lean range-check rule
(`Accepts .standard`, 128 bits):

* `valid` is the model rule itself (`rangeRule 128`, every present cell is
  below `2^128`).
* `bound` is the model's 64-bit relocated extent (`Binding.Fits`).
* `le` is free: the stop pointer is `start + rows`. No projection of the
  contract uses `le` other than to restrict windows, so it carries no trust.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Casm
open HairyCairoSpec.Refine (RcSegment)

/-- The cairo-vm-lean range-check rule (`RangeCheck.Kind.standard`). -/
def rc128Rule : Rule := rangeRule 128

/-- **`rc_of_valid`.** A model-valid range-check segment of `n` rows from
`start`, relocated below `2^64`, is an `RcSegment` from `start` to the stop
pointer `start + n`. -/
theorem rc_of_valid {mem : Memory} {start n : Nat} (fit : start + n < 2 ^ 64)
    (seg : SegmentValid rc128Rule mem start n) : RcSegment mem start (start + n) where
  le := Nat.le_add_right start n
  bound := fit
  valid := by
    intro a lo hi v hv
    have row : RangeValid 128 mem (start + (a - start) * 1) := seg.1 (a - start) (by omega)
    rw [show start + (a - start) * 1 = a by omega] at row
    exact row v hv

/-- The contract is not vacuous: an empty memory satisfies it for any short segment. -/
theorem rcSegment_empty (start n : Nat) (fit : start + n < 2 ^ 64) :
    RcSegment (fun _ => none) start (start + n) :=
  ⟨Nat.le_add_right start n, fit, fun _ _ _ _ h => by cases h⟩

end HairyCairoSpec.Trust
