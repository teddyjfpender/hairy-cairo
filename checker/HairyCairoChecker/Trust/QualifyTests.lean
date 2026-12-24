import HairyCairoChecker.Trust.Qualify
import HairyCairoSpec.Trust.Qualify.RangeCheck

/-! # Positive and negative controls for contract qualification (issue #44)

Kernel-checked evaluations of `segmentValidB` on small dense images:

* **Satisfiable.** A correct Bitwise row, a consistent Pedersen segment,
  a RangeCheck96 cell below `2^96`, and a one-gate AddMod batch are
  accepted, so `ModelValid` is not contradictory (`good_model`).
* **Refutable.** A wrong Bitwise output, a Pedersen segment with two rows
  of equal inputs and different outputs, a cell equal to `2^96`, a wrong
  AddMod result, an AddMod header that announces a second gate the segment
  does not contain, and a segment extending past the image are refused.
* **Range check.** The 128-bit rule of `rc_of_valid` refuses `2^128`.
-/

namespace HairyCairoChecker.V1.QualifyTests

open HairyCairoSpec HairyCairoSpec.Trust HairyCairoChecker.V1.Qualify

/-- One kind's segment at `base` with `rows` rows; every other kind empty. -/
def only (K : Kind) (base rows : Nat) : (Kind → Nat) × (Kind → Nat) :=
  (fun k => if k = K then base else 0, fun k => if k = K then rows else 0)

/-- `segmentValidB` on one declared segment. -/
def qualifies (image : Array Felt) (K : Kind) (base rows : Nat) : Bool :=
  segmentValidB image (only K base rows).1 (only K base rows).2

/-- Bitwise `1, 1` with outputs `1 & 1, 1 ^ 1, 1 | 1`, at address 1. -/
def goodBitwise : Array Felt := #[0, 1, 1, 1, 0, 1]

theorem bitwise_accepted : qualifies goodBitwise .bitwise 1 1 = true := by decide

theorem bitwise_wrong_output : qualifies #[0, 1, 1, 1, 1, 1] .bitwise 1 1 = false := by decide

/-- **Satisfiable.** -/
theorem good_model :
    ModelValid (fnsOf (heapOf goodBitwise) (only .bitwise 1 1).1 (only .bitwise 1 1).2)
      (heapOf goodBitwise) (only .bitwise 1 1).1 (only .bitwise 1 1).2 :=
  segmentValidB_sound bitwise_accepted

theorem pedersen_consistent : qualifies #[0, 5, 6, 9, 5, 6, 9] .pedersen 1 2 = true := by decide

theorem pedersen_inconsistent : qualifies #[0, 5, 6, 9, 5, 6, 8] .pedersen 1 2 = false := by decide

theorem rc96_below : qualifies #[0, Felt.ofNat' (2 ^ 96 - 1)] .rc96 1 1 = true := by decide

theorem rc96_at_bound : qualifies #[0, Felt.ofNat' (2 ^ 96)] .rc96 1 1 = false := by decide

/-- A one-gate AddMod batch modulo 7: header at 1, offsets at 8, values at 11
holding `3`, `5` and `z`. -/
def addMod (n z : Felt) : Array Felt :=
  #[0, 7, 0, 0, 0, 11, 8, n, 0, 4, 8, 3, 0, 0, 0, 5, 0, 0, 0, z, 0, 0, 0]

theorem addMod_accepted : qualifies (addMod 1 1) .addMod 1 1 = true := by decide

theorem addMod_wrong_result : qualifies (addMod 1 2) .addMod 1 1 = false := by decide

theorem addMod_missing_gate : qualifies (addMod 2 1) .addMod 1 1 = false := by decide

theorem segment_past_image : qualifies goodBitwise .bitwise 1 2 = false := by decide

theorem rc128_at_bound : rc128Rule.check (heapOf #[Felt.ofNat' (2 ^ 128)]) 0 = false := by decide

end HairyCairoChecker.V1.QualifyTests
