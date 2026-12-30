import HairyCairoChecker.Starknet.Jump

/-! # Control-flow tests for a stored enum selector

Run with `cd checker && lake env lean ../tools/StarknetJumpControls.lean`. -/

namespace StarknetJumpControls

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker.V1.Flow HairyCairoChecker.V1.Starknet.Tag

private def save (v : Int) : Instr := ⟨.assertEq ⟨.ap, 0⟩ (.imm v), true⟩
private def dispatch (k : Int) : Instr := ⟨.jump (.deref ⟨.ap, k⟩) true, false⟩
private def words (v k : Int) : List Int :=
  (save v).words ++ (save 42).words ++ (dispatch k).words ++ retInstr.words
private def tableFor (v k : Int) : Table :=
  #[some (save v, none), none, some (save 42, none), none,
    some (dispatch k, none), some (retInstr, none)]

private def accepts (v k : Int) (entries : List Nat) : Bool :=
  checked (words v k) (tableFor v k) (propose (tableFor v k)) (· == 5) entries

-- A tag of 1 jumps from word 4 to the RET at word 5, across a payload store.
example : accepts 1 (-2) [0] := by decide +kernel
-- Entering midway bypasses the writer or loses one of its AP increments.
example : accepts 1 (-2) [0,2] = false := by decide +kernel
example : accepts 1 (-2) [0,4] = false := by decide +kernel
-- Neither the payload nor a target outside the code is a valid tag.
example : accepts 1 (-1) [0] = false := by decide +kernel
example : accepts 2 (-2) [0] = false := by decide +kernel
-- A forged plan that uses the honest tag despite different actual code fails.
example : checked (words 2 (-2)) (tableFor 2 (-2)) (propose (tableFor 1 (-2))) (· == 5) [0] =
    false := by decide +kernel

end StarknetJumpControls
