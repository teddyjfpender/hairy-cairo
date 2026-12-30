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

-- The range-check walker sees the selector only after containment proves
-- its value on entry. Exercise each arm of a three-way dispatch including
-- the fall-through offset and an attempted jump into an immediate word.
private def code : List Instr :=
  [dispatch (-5), ⟨.jump (.imm 34) true, false⟩, ⟨.jump (.imm 17) true, false⟩]
private def paths (d v : Int) :=
  (exitsWith (some (d, v)) code none).map (List.map fun x => (x.1, x.2.1))

example : paths (-5) 1 = some [(35, 0)] := by decide +kernel
example : paths (-5) 3 = some [(20, 0)] := by decide +kernel
example : paths (-5) 5 = some [(5, 0)] := by decide +kernel
example : paths (-5) 2 = none := by decide +kernel
example : paths (-5) 0 = none := by decide +kernel
example : paths (-5) (2 ^ 32) = none := by decide +kernel
example : paths (-4) 1 = none := by decide +kernel
example : (exitsWith none code none).isNone := by decide +kernel

end StarknetJumpControls
