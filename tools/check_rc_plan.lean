import HairyCairoChecker

/-! Unit checks for the executable range-check plan (`SierraCasm/RcPlan.lean`).

The plan is measurement only: it discharges nothing. These checks pin the two structural
recognizers it relies on, so a regression shows as a failed `#guard` rather than as a silent
change in the measured stage A/B split. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker.V1.RcPlan

/-- `[fp - 3]`, a received range-check pointer. -/
def rcCell : CellRef := ⟨.fp, -3⟩

/-- `store_temp` of the buffer `[fp - 3] + 2`: `[ap + 0] = [fp - 3] + 2, ap++`. -/
def storeTemp : List Instr := [⟨.assertEq ⟨.ap, 0⟩ (.binOp .add rcCell (.imm 2)), true⟩]

-- The write is recorded in the entry frame, and its output `[ap - 1]` after `ap += 1` is the
-- input cell plus 2.
#guard exitFacts storeTemp == [(⟨.ap, 0⟩, rcCell, 2)]
#guard outOffset (exitFacts storeTemp) rcCell 1 [.deref ⟨.ap, -1⟩] == some 2

-- A copy of the copy resolves to the received cell.
#guard exitFacts (storeTemp ++ [⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.ap, -1⟩), true⟩]) ==
  [(⟨.ap, 1⟩, rcCell, 2), (⟨.ap, 0⟩, rcCell, 2)]

-- Nothing after the first control-flow instruction is a fact at every exit.
#guard exitFacts ([⟨.jnz (.imm 3) ⟨.ap, -1⟩, false⟩] ++ storeTemp) == []

-- An `ap`-relative buffer keeps its cell across the branch's `ap` change.
#guard outOffset [] ⟨.ap, -2⟩ 3 [.binOp .add ⟨.ap, -5⟩ (.imm 4)] == some 4

/-- A branch that hands the pointer on as `[fp - 3] + n`, with `ap` change 0. -/
def branchTo (n : Int) : BranchImpl :=
  ⟨.fallthrough, 0, .fixed 1, [[.deref ⟨.ap, -1⟩], [.binOp .add rcCell (.imm n)]]⟩

-- The move picks the result position that carries the pointer, and refuses a pointer that
-- moves backwards.
#guard move [] rcCell 1 (branchTo 3) == some ⟨1, 3⟩
#guard move [] rcCell 4 (branchTo 3) == none

-- Two candidate results are ambiguous and refused.
#guard move [] rcCell 0
  ⟨.fallthrough, 0, .fixed 1, [[.deref rcCell], [.binOp .add rcCell (.imm 1)]]⟩ == none
