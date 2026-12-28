import HairyCairoSpec.Refine.Join
import HairyCairoSpec.Refine.Libfuncs.Boolean

/-! # Conditional exits protected by an impossible assertion

A failed conversion checks the complement of the accepted interval. Its
last condition is necessary to exclude one more value. Jumping over the
dead instruction therefore provides a genuine inequality, independently
of the hint used to select the conversion path.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A possibly empty internal conditional, at the given allocation. -/
inductive Middle where
  /-- No internal branch. -/
  | empty
  /-- Both paths rejoin at the same ap. -/
  | fork (a : Fork)

namespace Middle

/-- Emitted instructions. -/
def code (d : Nat) : Middle → List Instr
  | .empty => []
  | .fork a => a.code d

/-- Final allocation. -/
def finish (d : Nat) : Middle → Nat
  | .empty => d
  | .fork a => a.finish d

/-- Number of steps, including surrounding straight-line instructions. -/
def steps (d e : Nat) : Middle → StepCount
  | .empty => .fixed e
  | .fork a => a.steps d e

/-- Equal ap changes on both paths of a fork. -/
def joins (d : Nat) : Middle → Bool
  | .empty => true
  | .fork a => apIncs (a.left d) == apIncs (a.right d)

/-- Equations established by the conditional. -/
def Holds (mem : Memory) (s : Registers) : Middle → Prop
  | .empty => True
  | .fork a => a.Holds mem s

theorem run {a : Middle} {mem : Memory} {s t u : Registers} {inside : Nat → Prop} {n d : Nat}
    (hap : t.ap = s.ap + d) (hfp : t.fp = s.fp)
    (pc : t.pc + codeSize (a.code d) < 2 ^ 65)
    (small : codeSize (a.code d) < 2 ^ 32)
    (join : a.joins d = true)
    (valid : (a.code d).all Instr.valid = true)
    (loaded : Loaded mem t.pc (wordsOf (a.code d)))
    (hin : ∀ j, j < codeSize (a.code d) → inside (t.pc + j))
    (hr : RunIn mem inside n t u) (hout : ¬ inside u.pc) :
    a.Holds mem s ∧ ∃ v m, v.pc = t.pc + codeSize (a.code d) ∧ v.ap = s.ap + a.finish d ∧
      v.fp = s.fp ∧ n = (a.steps d 0).eval mem s + m ∧ RunIn mem inside m v u := by
  cases a with
  | empty => exact ⟨trivial, t, n, rfl, hap, hfp, (Nat.zero_add n).symm, hr⟩
  | fork a =>
    exact Fork.run hap hfp pc small (eq_of_beq join) valid loaded hin hr hout

/-- `Fork.follow`, or nothing at all. -/
theorem follow {a : Middle} {mem : Memory} {s : Registers} {post : Exit → Nat → Nat → Prop}
    {pc d n : Nat} {rest : List Instr} (join : a.joins d = true) (small : pc + codeSize (a.code d) < 2 ^ 32)
    (next : a.Holds mem s → Follow mem s post (pc + codeSize (a.code d)) (a.finish d)
      (n + (a.steps d 0).eval mem s) rest) : Follow mem s post pc d n (a.code d ++ rest) := by
  cases a with
  | empty => exact next trivial
  | fork a => exact Fork.follow (eq_of_beq join) small next

theorem eval_steps (a : Middle) (d e : Nat) (mem : Memory) (s : Registers) :
    (a.steps d e).eval mem s = (a.steps d 0).eval mem s + e := by
  cases a with
  | empty => exact (Nat.zero_add e).symm
  | fork a =>
    simp only [steps, Fork.steps, StepCount.eval]
    split <;> omega

end Middle

/-- A conversion with a guarded exit at the end of its failure path. -/
structure Guarded where
  /-- Cell whose nonzero branch falls through to success. -/
  flag : CellRef
  /-- Checks for the successful conversion. -/
  ok : Arm
  /-- Opening checks on the failure path. -/
  pre : Checks
  /-- Additional internal test, if present. -/
  middle : Middle
  /-- Closing checks on the failure path. -/
  fail : Arm
  /-- Last condition on the failure path, which must be nonzero. -/
  guard : CellRef

namespace Guarded

/-- Opening failure block. -/
def first (a : Guarded) := a.pre.emit 1

/-- Allocation at the internal conditional. -/
def d (a : Guarded) := 1 + apIncs a.first

/-- Closing failure block. -/
def last (a : Guarded) := a.fail.checks.emit (a.middle.finish a.d)

/-- Successful path. -/
def good (a : Guarded) := a.ok.checks.emit 1

/-- Word offset of the external jump. -/
def j (a : Guarded) :=
  2 + codeSize a.first + codeSize (a.middle.code a.d) + codeSize a.last

/-- The successful branch jumps over the entire failure arm. -/
def test (a : Guarded) : Instr := ⟨.jnz (.imm (a.j + 4 : Int)) a.flag, true⟩

/-- Offset on the failure path at the guard. -/
def ap (a : Guarded) := a.middle.finish a.d + apIncs a.last

/-- Guarded external jump. -/
def go (a : Guarded) (T : Int) : Instr :=
  ⟨.jnz (.imm (T - a.j)) (a.guard.shift a.ap), false⟩

/-- Complete fragment. -/
def code (a : Guarded) (T : Int) : List Instr :=
  a.test :: (a.first ++ (a.middle.code a.d ++ (a.last ++ (a.go T :: unsafePanicInstr :: a.good))))

/-- Fallthrough branch after the successful conversion. -/
def success (a : Guarded) : BranchImpl :=
  let ap := 1 + apIncs a.good
  ⟨.fallthrough, ap, .fixed (1 + a.good.length), a.ok.outs.map (RefExpr.shift ap)⟩

/-- External branch taken on a failure. -/
def failure (a : Guarded) (T : Int) : BranchImpl :=
  ⟨.jump a.j (T - a.j), a.ap, a.middle.steps a.d (2 + a.first.length + a.last.length),
    a.fail.outs.map (RefExpr.shift a.ap)⟩

/-- Require valid encodings, short local offsets and equal ap changes at any join. -/
def build (a : Guarded) (T : Int) (rc : Option (CellRef × Nat)) (uses : RcUses) : Option Compiled :=
  if (a.code T).all Instr.valid && codeSize (a.code T) < 2 ^ 32 && a.middle.joins a.d then
    some ⟨a.code T, [a.success, a.failure T], uses, rc⟩
  else none

theorem size (a : Guarded) (T : Int) :
    codeSize (a.code T) = 2 + (codeSize a.first + (codeSize (a.middle.code a.d) +
      (codeSize a.last + (2 + (2 + codeSize a.good))))) := by
  simp only [code, size_append, codeSize_cons]
  rfl

/-- Goals for each branch of a conversion. Each branch may use only the range checks its own path
relies on, selected by the flag it was reached with. -/
def Sound (a : Guarded) (sem : HeapSem) (ins : List RefExpr)
    (rc : Option (CellRef × Nat)) (uses : RcUses) : Prop :=
  ∀ mem s vs, Entry mem s (sem mem) ins vs rc (uses.eval mem s) →
    (a.flag.read mem s ≠ some 0 → a.ok.checks.Holds mem s → Result mem s (sem mem) 0 vs a.ok.outs) ∧
    (a.flag.read mem s = some 0 → a.pre.Holds mem s → a.middle.Holds mem s → a.fail.checks.Holds mem s →
      a.guard.read mem s ≠ some 0 → Result mem s (sem mem) 1 vs a.fail.outs)

theorem sound {a : Guarded} {T : Int} {sem : HeapSem} {ins : List RefExpr} {c : Compiled}
    {rc : Option (CellRef × Nat)} {uses : RcUses} (h : a.build T rc uses = some c)
    (proof : a.Sound sem ins rc uses) : c.ImplementsH sem ins := by
  unfold build at h
  split at h
  case isFalse => cases h
  rename_i valid
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, size] at valid
  obtain ⟨⟨valid, small⟩, join⟩ := valid
  have over : codeSize (a.first ++ (a.middle.code a.d ++ (a.last ++ [a.go T, unsafePanicInstr]))) =
      a.j + 2 := by
    simp only [size_append, j, show codeSize [a.go T, unsafePanicInstr] = 4 from rfl]
    omega
  have place : a.j = 2 + codeSize a.first + codeSize (a.middle.code a.d) + codeSize a.last := rfl
  refine Follow.implements valid fun mem s vs e => ?_
  obtain ⟨ok, fail⟩ := proof mem s vs e
  refine .test (a.first ++ (a.middle.code a.d ++ (a.last ++ [a.go T, unsafePanicInstr])))
    (dest := a.good) (by simp) (by omega) (by omega) ?_ ?_ <;> rw [CellRef.back_zero]
  · refine fun z => .at_ (d := 1) (.block a.pre fun pre => ?_) rfl rfl rfl
    refine .at_ (pc := 2 + codeSize a.first) (d := a.d) (n := 1 + a.first.length) ?_ rfl rfl rfl
    refine Middle.follow join (by omega) fun middle =>
      .block a.fail.checks fun last => ?_
    refine .at_ (pc := a.j) (d := a.ap) (.forkLeave (fun _ => .assert fun dead => (panic_false dead).elim)
      fun y hy nz => ?_) rfl rfl rfl
    refine Compiled.leaves 1 rfl ?_ (fail z pre middle last fun zero =>
      nz (Option.some.inj (hy.symm.trans zero)))
    rw [Middle.eval_steps]
    simp only [Guarded.last]
    omega
  · refine fun x hx nz => .at_ (d := 1) (.last a.ok.checks fun held => ?_) rfl rfl rfl
    exact Compiled.leaves 0 rfl rfl (ok (fun zero => nz (Option.some.inj (hx.symm.trans zero))) held)

end Guarded

end HairyCairoSpec.Refine
