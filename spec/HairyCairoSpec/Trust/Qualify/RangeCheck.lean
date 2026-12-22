import HairyCairoSpec.Trust.Qualify
import HairyCairoSpec.Casm.Memory

/-! # Mirror: the range-check segment contract (`RcSegment`, issue #44)

The range-check segment contract lives on branch `codex/range-check-invariant`
as `HairyCairoSpec.Refine.RcSegment` (`spec/HairyCairoSpec/Refine/RcSegment.lean`,
sha256 `5a9eb8bd980148e1d8afc4f053e3b8ab423d5aa9f52ebc3e15a28e25a551c8c0`
at `8209d15a`). That branch is not merged here, so this file restates the
structure field for field (`RcSegmentMirror`) and proves that it follows
from the cairo-vm-lean range-check rule (`Accepts .standard`, 128 bits).
After the merge, `RcSegmentMirror` is replaced by `RcSegment` and
`rc_of_valid` applies unchanged (the fields and their types are identical).

* `valid` is the model rule itself (`rangeRule 128`, every present cell is
  below `2^128`).
* `bound` is the model's 64-bit relocated extent (`Binding.Fits`).
* `le` is free: the stop pointer is `start + rows`. No projection of the
  contract uses `le` other than to restrict windows, so it carries no trust.
-/

namespace HairyCairoSpec.Trust

open HairyCairoSpec.Casm

/-- Field-for-field mirror of `HairyCairoSpec.Refine.RcSegment`. -/
structure RcSegmentMirror (mem : Memory) (start stop : Nat) : Prop where
  /-- The builtin pointer never moves backwards. -/
  le : start ≤ stop
  /-- The returned pointer is a real address. -/
  bound : stop < 2 ^ 64
  /-- Every cell in the segment that holds a value holds one below `2^128`. -/
  valid : ∀ a, start ≤ a → a < stop → ∀ v, mem a = some v → v.val < 2 ^ 128

/-- The cairo-vm-lean range-check rule (`RangeCheck.Kind.standard`). -/
def rc128Rule : Rule := rangeRule 128

/-- **`rc_of_valid`.** A model-valid range-check segment of `n` rows from
`start`, relocated below `2^64`, is an `RcSegment` from `start` to the stop
pointer `start + n`. -/
theorem rc_of_valid {mem : Memory} {start n : Nat} (fit : start + n < 2 ^ 64)
    (seg : SegmentValid rc128Rule mem start n) : RcSegmentMirror mem start (start + n) where
  le := Nat.le_add_right start n
  bound := fit
  valid := by
    intro a lo hi v hv
    have row : RangeValid 128 mem (start + (a - start) * 1) := seg.1 (a - start) (by omega)
    rw [show start + (a - start) * 1 = a by omega] at row
    exact row v hv

/-- The mirror is not vacuous: an empty memory satisfies it for any short segment. -/
theorem rcSegmentMirror_empty (start n : Nat) (fit : start + n < 2 ^ 64) :
    RcSegmentMirror (fun _ => none) start (start + n) :=
  ⟨Nat.le_add_right start n, fit, fun _ _ _ _ h => by cases h⟩

end HairyCairoSpec.Trust
