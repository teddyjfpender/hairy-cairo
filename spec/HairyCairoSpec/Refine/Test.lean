import HairyCairoSpec.Refine.Follow

/-! # A block ending in one external conditional jump

The smallest branching shape: assertions, then a jump out of the code if a cell is not zero, and a fallthrough
if it is zero. Neither arm has code of its own.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A block, then a direct jump when the specified cell is nonzero. -/
structure Test where
  /-- Equations before the test. -/
  start : Checks
  /-- Condition in the original frame. -/
  flag : CellRef
  /-- Results for zero. -/
  zero : List RefExpr
  /-- Results for nonzero. -/
  nonzero : List RefExpr

namespace Test

/-- Instructions before the jump. -/
def pre (a : Test) : List Instr := a.start.emit 0

/-- The external jump. -/
def jump (a : Test) (T : Int) : Instr :=
  ⟨.jnz (.imm (T - codeSize a.pre)) (a.flag.shift (apIncs a.pre)), false⟩

/-- The nonzero exit. -/
def target (a : Test) (T : Int) : Exit := .jump (codeSize a.pre) (T - codeSize a.pre)

/-- Steps, allocation and shifted results on each path. -/
def branch (a : Test) (e : Exit) (outs : List RefExpr) : BranchImpl :=
  ⟨e, apIncs a.pre, .fixed (a.pre.length + 1), outs.map (RefExpr.shift (apIncs a.pre))⟩

/-- Assemble the test with an external branch target. -/
def build (a : Test) (T : Int) : Option Compiled :=
  if (a.pre ++ [a.jump T]).all Instr.valid then
    some ⟨a.pre ++ [a.jump T], [a.branch .fallthrough a.zero, a.branch (a.target T) a.nonzero],
      0, none⟩
  else none

/-- Prove the relation for each possible outcome of the test. -/
def Sound (a : Test) (sem : HeapSem) (ins : List RefExpr) : Prop :=
  ∀ mem s vs, Entry mem s (sem mem) ins vs none 0 → a.start.Holds mem s →
    ∀ x, a.flag.read mem s = some x →
      (x = 0 → Result mem s (sem mem) 0 vs a.zero) ∧
      (x ≠ 0 → Result mem s (sem mem) 1 vs a.nonzero)

theorem sound {a : Test} {T : Int} {sem : HeapSem} {ins : List RefExpr} {c : Compiled}
    (h : a.build T = some c) (proof : a.Sound sem ins) : c.ImplementsH sem ins := by
  unfold build at h
  split at h
  case isFalse => cases h
  rename_i valid
  cases h
  refine Follow.implements valid fun mem s vs e => .start a.start fun start => ?_
  exact .forkLeave (fun z => .fall (Compiled.leaves 0 rfl rfl ((proof mem s vs e start 0 z).1 rfl)))
    fun x hx nz => Compiled.leaves 1 rfl rfl ((proof mem s vs e start x hx).2 nz)

end Test

end HairyCairoSpec.Refine
