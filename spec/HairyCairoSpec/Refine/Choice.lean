import HairyCairoSpec.Refine.Follow

/-! # Two-way libfuncs

The shared control flow is a block of assertions, a conditional jump to the
success arm, a failure arm ending with an external jump, then the success
arm falling through. Empty blocks are allowed. The arithmetic proof receives
the asserted equations and the condition actually taken. In particular a
hint at the conditional jump has no semantics here.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The operands and output references on an arm of a branch. -/
structure Arm where
  /-- The assertions to execute. -/
  checks : Checks
  /-- Output references, relative to the original ap. -/
  outs : List RefExpr

/-- A conditional fragment, with a fallthrough success and an external failure. -/
structure Choice where
  /-- Assertions before the conditional jump. -/
  start : Checks
  /-- Cell tested by the conditional jump. -/
  flag : CellRef
  /-- Whether the conditional jump advances ap. -/
  inc : Bool
  /-- Executed if the condition is nonzero. -/
  ok : Arm
  /-- Executed if the condition is zero. -/
  fail : Arm

namespace Choice

/-- Opening instructions. -/
def pre (a : Choice) : List Instr := a.start.emit 0

/-- Allocation offset at the start of either arm. -/
def d (a : Choice) : Nat := apIncs a.pre + incApBy a.inc

/-- Failure path before its jump. -/
def bad (a : Choice) : List Instr := a.fail.checks.emit a.d

/-- Success path. -/
def good (a : Choice) : List Instr := a.ok.checks.emit a.d

/-- Word offset of the external jump. -/
def j (a : Choice) : Nat := codeSize a.pre + 2 + codeSize a.bad

/-- Skip the entire failure arm and the two words of the conditional jump. -/
def test (a : Choice) : Instr :=
  ⟨.jnz (.imm (4 + codeSize a.bad : Int)) (a.flag.shift (apIncs a.pre)), a.inc⟩

/-- External relative jump at the end of the failure arm. -/
def go (a : Choice) (T : Int) : Instr := ⟨.jump (.imm (T - a.j)) true, false⟩

/-- Complete emitted instructions in upstream order. -/
def code (a : Choice) (T : Int) : List Instr :=
  a.pre ++ (a.test :: (a.bad ++ (a.go T :: a.good)))

/-- Branch zero, reached by a successful test. -/
def success (a : Choice) : BranchImpl :=
  let ap := a.d + apIncs a.good
  ⟨.fallthrough, ap, .fixed (a.pre.length + 1 + a.good.length), a.ok.outs.map (RefExpr.shift ap)⟩

/-- Branch one, reached after executing the external jump. -/
def failure (a : Choice) (T : Int) : BranchImpl :=
  let ap := a.d + apIncs a.bad
  ⟨.jump a.j (T - a.j), ap, .fixed (a.pre.length + 1 + a.bad.length + 1),
    a.fail.outs.map (RefExpr.shift ap)⟩

/-- Refuse an invalid encoding or a fragment that exceeds the local jump bound. -/
def build (a : Choice) (T : Int) (rc : Option (CellRef × Nat) := none) (uses : Nat := 0) :
    Option Compiled :=
  if (a.code T).all Instr.valid && codeSize (a.code T) < 2 ^ 32 then
    some ⟨a.code T, [a.success, a.failure T], uses, rc⟩
  else none

theorem size (a : Choice) (T : Int) :
    codeSize (a.code T) = codeSize a.pre + (2 + (codeSize a.bad + (2 + codeSize a.good))) := by
  simp only [code, size_append, codeSize_cons]
  rfl

/-- Prove each branch from its assertions. The tested value may be arbitrary. -/
def Sound (a : Choice) (sem : HeapSem) (ins : List RefExpr)
    (rc : Option (CellRef × Nat)) (uses : Nat) : Prop :=
  ∀ mem s vs, Entry mem s (sem mem) ins vs rc uses → a.start.Holds mem s →
    ∀ x, a.flag.read mem s = some x →
      (x ≠ 0 → a.ok.checks.Holds mem s → Result mem s (sem mem) 0 vs a.ok.outs) ∧
      (x = 0 → a.fail.checks.Holds mem s → Result mem s (sem mem) 1 vs a.fail.outs)

theorem sound {a : Choice} {T : Int} {sem : HeapSem} {ins : List RefExpr} {c : Compiled}
    {rc : Option (CellRef × Nat)} {uses : Nat} (h : a.build T rc uses = some c)
    (proof : a.Sound sem ins rc uses) : c.ImplementsH sem ins := by
  unfold build at h
  split at h
  case isFalse => cases h
  rename_i ready
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, size, pre] at ready
  obtain ⟨valid, small⟩ := ready
  have over : codeSize (a.bad ++ [a.go T]) = codeSize a.bad + 2 := size_append _ _
  refine Follow.implements valid fun mem s vs e => .start a.start fun start => ?_
  refine .fork (a.bad ++ [a.go T]) (dest := a.good) (by simp) (by omega) (by omega)
    (fun z => ?_) (fun x hx nz => ?_)
  · exact .block a.fail.checks fun held =>
      .leave (Compiled.leaves 1 rfl rfl ((proof mem s vs e start 0 z).2 rfl held))
  · exact .last a.ok.checks fun held =>
      Compiled.leaves 0 rfl rfl ((proof mem s vs e start x hx).1 nz held)

end Choice

end HairyCairoSpec.Refine
