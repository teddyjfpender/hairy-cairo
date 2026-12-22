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

/-! ### The proved walker (`Refine/RcExits.lean`) and move (`Refine/RcFlow.lean`)

`exitsOf` lists every exit of a fragment with the path's `ap` change and pointer facts;
`walk_sound` proves it from the code alone. `rcMove` reads the new carrier off those facts. -/

-- `store_temp`: one exit at the end, `ap` up by one, and the fact `[ap + 0] = [fp - 3] + 2`
-- in the entry frame.
#guard exitsOf storeTemp == some [(2, 1, [.copy ⟨.ap, 0⟩ rcCell 2])]

-- After the exit (`ap` change 1) the stored cell is `[ap - 1]`, the received pointer plus 2.
#guard rcMove [.copy ⟨.ap, 0⟩ rcCell 2] rcCell 1 (⟨.ap, -1⟩, 0) == some 2
-- An unrelated cell is not the pointer.
#guard rcMove [.copy ⟨.ap, 0⟩ rcCell 2] rcCell 1 (⟨.ap, -2⟩, 0) == none

-- A forward conditional jump yields both exits, each with its own facts and the
-- outcome of the test.
#guard exitsOf ([⟨.jnz (.imm 4) ⟨.ap, -1⟩, false⟩] ++ storeTemp) ==
  some [(4, 1, [.copy ⟨.ap, 0⟩ rcCell 2, .test ⟨.ap, -1⟩ true]), (4, 0, [.test ⟨.ap, -1⟩ false])]
-- A jump into the middle of a two-word instruction is refused.
#guard exitsOf ([⟨.jnz (.imm 3) ⟨.ap, -1⟩, false⟩] ++ storeTemp) == none

-- A backward jump, a computed jump, a call and a return are refused.
#guard exitsOf [⟨.jump (.imm (-1)) true, false⟩] == none
#guard exitsOf [⟨.jump (.deref ⟨.ap, -1⟩) true, false⟩] == none
#guard exitsOf [⟨.call (.imm 4) true, false⟩] == none
#guard exitsOf [⟨.ret, false⟩] == none

/-! ### Mutation controls for the proved per-exit check (`rcCarOk`)

A path that relies on `n` range-checked cells must hand on a pointer advanced by at least `n`.
A path that under-advances fails the check, so `rcValidB`, `Report.rcSegment` and the release
gate keep that program's range_check obligations. -/

/-- A one-instruction site with range-check count `uses` through `[fp - 3]`. -/
def rcSite (uses : RcUses) : Compiled :=
  { code := storeTemp, branches := [], rcUses := uses, rcBase := some (rcCell, 0) }

-- `store_temp` hands on `[fp - 3] + 2`: enough for two cells, not for three.
#guard rcCarOk (rcSite 2) [.copy ⟨.ap, 0⟩ rcCell 2] 1 (some (rcCell, 0)) (some (⟨.ap, -1⟩, 0))
#guard !rcCarOk (rcSite 3) [.copy ⟨.ap, 0⟩ rcCell 2] 1 (some (rcCell, 0)) (some (⟨.ap, -1⟩, 0))
-- An exit that hands the pointer on unchanged under-advances any site that reads a cell.
#guard !rcCarOk (rcSite 1) [] 0 (some (rcCell, 0)) (some (rcCell, 0))
#guard rcCarOk (rcSite 0) [] 0 (some (rcCell, 0)) (some (rcCell, 0))
-- A pointer that moves backwards, or is dropped, is refused.
#guard !rcCarOk (rcSite 0) [] 0 (some (rcCell, 2)) (some (rcCell, 1))
#guard !rcCarOk (rcSite 0) [] 0 (some (rcCell, 0)) none
-- An advance beyond one invocation's step bound is refused.
#guard !rcCarOk (rcSite 0) [] 0 (some (rcCell, 0)) (some (rcCell, rcStep + 1))

/-! ### Path-dependent counts

`u128s_from_felt252` tests `[ap + 0]`: zero leads to the arm that relies on three cells,
nonzero to the arm that relies on one. -/

/-- The cell that selects the arm. -/
def flag : CellRef := ⟨.ap, 0⟩

/-- Three cells when the flag is zero, one otherwise. -/
def uneven : Compiled := rcSite (.test flag 3 1)

/-- An exit that hands the pointer on advanced by `n`, with the given path facts. -/
def handsOn (c : Compiled) (fs : List ExitFact) (n : Nat) : Bool :=
  rcCarOk c fs 0 (some (rcCell, 0)) (some (rcCell, n))

-- The short arm may hand on one cell, the long arm needs all three.
#guard handsOn uneven [.test flag false] 1
#guard handsOn uneven [.test flag true] 3
-- Reliance on an uncovered cell is refused: the long arm with the short arm's advance, or
-- with two of its three cells covered.
#guard !handsOn uneven [.test flag true] 1
#guard !handsOn uneven [.test flag true] 2
-- Even the short arm must cover the one cell it relies on.
#guard !handsOn uneven [.test flag false] 0
-- An exit that never settled the flag, or settled another cell, counts the larger arm.
#guard !handsOn uneven [] 1
#guard !handsOn uneven [.test ⟨.ap, 1⟩ false] 1
#guard handsOn uneven [] 3
-- A path cannot claim the short count when it also found the flag zero.
#guard !handsOn uneven [.test flag false, .test flag true] 1

-- The compiler's trap `[fp - 1] = [fp - 1] + 1` ends a path. Adding zero is satisfiable, and
-- so is adding to another cell, so neither ends one.
#guard exitsOf [unsafePanicInstr] == some []
#guard (exitsOf [⟨.assertEq ⟨.fp, -1⟩ (.binOp .add ⟨.fp, -1⟩ (.imm 0)), false⟩]).any (·.length == 1)
#guard (exitsOf [⟨.assertEq ⟨.fp, -1⟩ (.binOp .add ⟨.fp, -2⟩ (.imm 1)), false⟩]).any (·.length == 1)

/-- Each walked exit of the real `u128s_from_felt252` code, with the cells its path relies on. -/
def splitExits : Option (List (Nat × Nat)) := do
  let c ← uint128sFromFeltImpl 1000 [[.deref rcCell], [.deref ⟨.fp, -4⟩]]
  let exits ← exitsOf c.code
  return exits.map fun x => (x.1, usesOn x.2.2 c.rcUses)

-- Both internal arms of the split leave by the jump with three cells. The accepted input falls
-- through with one.
#guard splitExits == some [(1000, 3), (1000, 3), (23, 1)]

/-! ### A dictionary squash (`Refine/RcLoop.lean`)

Its access loop and recursion make the pointer advance depend on the data. The exit walk refuses
the code; `squashOf` recognizes it as a whole and `squash_pointer` gives the pointer law. -/

/-- The squash of the pointer `[fp - 3] + 2` and three other inputs. -/
def squash : Option Compiled :=
  dictSquashImpl [[.binOp .add rcCell (.imm 2)], [.deref ⟨.fp, -4⟩], [.deref ⟨.fp, -5⟩],
    [.deref ⟨.ap, -1⟩]]

/-- The code of `squash`. -/
def squashCode : List Instr := (squash.map (·.code)).getD []

-- The walk refuses the code. The recognizer accepts it and reads the pointer buffer off it.
#guard exitsOf squashCode == none
#guard (squashOf squashCode).map (·.rc) == some (rcCell, 2)
-- One instruction dropped, added or changed anywhere, and it is not the squash.
#guard (List.range squashCode.length).all fun i => (squashOf (squashCode.eraseIdx i)).isNone
#guard (squashOf (squashCode ++ storeTemp)).isNone
#guard (List.range (squashCode.length - 4)).all fun i =>
  (squashOf (squashCode.set (i + 4) ⟨.jump (.imm 2) true, true⟩)).isNone
#guard (squashOf storeTemp).isNone

/-- The squash as statement 0 of a two-statement program. -/
def squashAnnot (c : Compiled) : Annot :=
  { n := 2, stmt := fun _ => none, pcOf := fun i => if i = 0 then 0 else c.size, words := [],
    env := fun _ => none, comp := fun _ => some c }

/-- The check of the squash with the pointer entering in `b₀` and leaving in `b₁`, the successor
owned by `own` and claiming the `ap - fp` offset `off`. -/
def squashFlow (b₀ b₁ : Option (CellRef × Nat)) (own : Nat := 0) (off : Option Nat := none)
    (change : Compiled → Compiled := id) : Bool :=
  squash.any fun c => rcSquashOk (squashAnnot (change c))
    { car := fun i => if i = 0 then b₀ else b₁, owner := fun i => if i = 0 then 0 else own
      slot := fun _ => none, off := fun i => if i = 0 then some 0 else off, ret := fun _ => none }
    0 (change c) [(1, [])]

#guard squashFlow (some (rcCell, 2)) (some (⟨.ap, -5⟩, 0))
-- The carrier must be the squash's own range-check input, offset included.
#guard !squashFlow (some (rcCell, 0)) (some (⟨.ap, -5⟩, 0))
#guard !squashFlow (some (⟨.fp, -4⟩, 0)) (some (⟨.ap, -5⟩, 0))
#guard !squashFlow none (some (⟨.ap, -5⟩, 0))
-- It must leave in the squash's pointer cell, not the gas cell, not advanced, not dropped.
#guard !squashFlow (some (rcCell, 2)) (some (⟨.ap, -4⟩, 0))
#guard !squashFlow (some (rcCell, 2)) (some (⟨.ap, -5⟩, 1))
#guard !squashFlow (some (rcCell, 2)) (some (rcCell, 2))
#guard !squashFlow (some (rcCell, 2)) none
-- No `ap` offset survives a data-dependent `ap` change, and the function stays the same.
#guard !squashFlow (some (rcCell, 2)) (some (⟨.ap, -5⟩, 0)) (off := some 37)
#guard !squashFlow (some (rcCell, 2)) (some (⟨.ap, -5⟩, 0)) (own := 1)
-- A squash that claimed range-check cells of its own as a site is refused.
#guard !squashFlow (some (rcCell, 2)) (some (⟨.ap, -5⟩, 0))
  (change := fun c => { c with rcUses := 1, rcBase := some (rcCell, 2) })
