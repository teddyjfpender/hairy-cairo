import HairyCairoSpec.Refine.Choice

/-! # Internal conditionals that rejoin

A branch of Sierra can have several paths within its CASM implementation.
The AP change at a join must be the same on either path. The number of VM
steps may differ. The step expression names the condition cell itself,
so the refinement still gives the exact length for every run.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A conditional jump over the first arm and its jump to the common continuation. -/
structure Fork where
  /-- Branch condition, relative to the entry of the entire implementation. -/
  flag : CellRef
  /-- Whether the conditional jump increments ap. -/
  inc : Bool
  /-- First arm. -/
  z : Checks
  /-- Second arm. -/
  nz : Checks

namespace Fork

/-- Starting allocation of each arm. -/
def start (a : Fork) (d : Nat) := d + incApBy a.inc

/-- Emitted instructions of the zero arm preceding its jump. -/
def left (a : Fork) (d : Nat) := a.z.emit (a.start d)

/-- Emitted instructions of the nonzero arm. -/
def right (a : Fork) (d : Nat) := a.nz.emit (a.start d)

/-- Condition at the fork. -/
def test (a : Fork) (d : Nat) : Instr :=
  ⟨.jnz (.imm (4 + codeSize (a.left d) : Int)) (a.flag.shift d), a.inc⟩

/-- Short forward jump to the common continuation. -/
def skip (a : Fork) (d : Nat) : Instr :=
  ⟨.jump (.imm (2 + codeSize (a.right d) : Int)) true, false⟩

/-- Code up to the join. -/
def code (a : Fork) (d : Nat) : List Instr :=
  a.test d :: (a.left d ++ (a.skip d :: a.right d))

/-- The ap change of the zero arm defines the shared offset. -/
def finish (a : Fork) (d : Nat) : Nat := a.start d + apIncs (a.left d)

/-- Exact steps, plus a fixed number of additional instructions outside this fork. -/
def steps (a : Fork) (d extra : Nat) : StepCount :=
  .test a.flag ((a.left d).length + 2 + extra) ((a.right d).length + 1 + extra)

/-- Equations established on the arm actually executed. -/
def Holds (a : Fork) (mem : Memory) (s : Registers) : Prop :=
  (a.flag.read mem s = some 0 ∧ a.z.Holds mem s) ∨
    (∃ x, a.flag.read mem s = some x ∧ x ≠ 0 ∧ a.nz.Holds mem s)

theorem size (a : Fork) (d : Nat) :
    codeSize (a.code d) = 2 + (codeSize (a.left d) + (2 + codeSize (a.right d))) := by
  simp only [code, codeSize_cons, size_append]
  rfl

theorem run {a : Fork} {mem : Memory} {s t u : Registers} {inside : Nat → Prop} {n d : Nat}
    (hap : t.ap = s.ap + d) (hfp : t.fp = s.fp)
    (pc : t.pc + codeSize (a.code d) < 2 ^ 65)
    (small : codeSize (a.code d) < 2 ^ 32)
    (join : apIncs (a.left d) = apIncs (a.right d))
    (valid : (a.code d).all Instr.valid = true)
    (loaded : Loaded mem t.pc (wordsOf (a.code d)))
    (hin : ∀ j, j < codeSize (a.code d) → inside (t.pc + j))
    (hr : RunIn mem inside n t u) (hout : ¬ inside u.pc) :
    a.Holds mem s ∧ ∃ v m, v.pc = t.pc + codeSize (a.code d) ∧ v.ap = s.ap + a.finish d ∧
      v.fp = s.fp ∧ n = (a.steps d 0).eval mem s + m ∧ RunIn mem inside m v u := by
  simp only [size] at pc small hin ⊢
  simp only [code, List.all_append, List.all_cons, Bool.and_eq_true] at valid
  obtain ⟨vt, vl, vs, vr⟩ := valid
  simp only [code, loaded_appendCode, loaded_cons] at loaded
  obtain ⟨lt, ll, ls, lr⟩ := loaded
  have st : (a.test d).size = 2 := rfl
  have sj : (a.skip d).size = 2 := rfl
  rw [st] at ll ls lr
  rw [sj] at lr
  have inside₀ : inside t.pc := hin 0 (by omega)
  obtain ⟨w, k, rfl, ⟨flag, hf, hz, hn, wa, wf⟩, rest⟩ :=
    hr.stepAt (ins := a.test d) inside₀ hout vt lt
  rw [CellRef.read_shift hap hfp] at hf
  have wap : w.ap = s.ap + a.start d := by rw [wa, hap, Nat.add_assoc]; rfl
  have wfp := wf.trans hfp
  by_cases zeroFlag : flag = 0
  · subst flag
    have wp := hz rfl
    rw [st] at wp
    rw [← wp] at ll ls
    have il : ∀ j, j < codeSize (a.left d) → inside (w.pc + j) := by
      intro j hj
      rw [wp, Nat.add_assoc]
      exact hin _ (by omega)
    obtain ⟨h, k', rfl, after⟩ := RunIn.asserts (code := a.left d) (a.z.isAssert _) vl ll il rest hout
    have atJump := w.afterAsserts_pc (a.left d)
    have ij : inside (w.afterAsserts (a.left d)).pc := by
      rw [atJump, wp, Nat.add_assoc]
      exact hin _ (by omega)
    obtain ⟨v, m, rfl, ⟨off, ho, vp, va, vf⟩, tail⟩ :=
      after.stepAt (ins := a.skip d) ij hout vs (by rw [atJump]; exact ls)
    cases ho
    refine ⟨Or.inl ⟨hf, Checks.of_run wap wfp h⟩, v, m, ?_, ?_, ?_, ?_, tail⟩
    · simp only [jumpTarget, ite_true] at vp
      rw [relJump_small (by omega) (by omega) (by omega)] at vp
      omega
    · rw [va, show incApBy (a.skip d).incAp = 0 from rfl, Nat.add_zero,
        Registers.afterAsserts_ap, wap, Nat.add_assoc]
      rfl
    · rw [vf, Registers.afterAsserts_fp, wfp]
    · simp only [steps, StepCount.eval, hf, ↓reduceIte]
      omega
  · obtain ⟨off, ho, wp⟩ := hn zeroFlag
    cases ho
    rw [relJump_small (by omega) (by omega) (by omega)] at wp
    have wp' : w.pc = t.pc + 2 + codeSize (a.left d) + 2 := by omega
    rw [← wp'] at lr
    have ir : ∀ j, j < codeSize (a.right d) → inside (w.pc + j) := by
      intro j hj
      rw [wp', Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
      exact hin _ (by omega)
    obtain ⟨h, m, rfl, after⟩ := RunIn.asserts (code := a.right d) (a.nz.isAssert _) vr lr ir rest hout
    refine ⟨Or.inr ⟨flag, hf, zeroFlag, Checks.of_run wap wfp h⟩,
      w.afterAsserts (a.right d), m, ?_, ?_, ?_, ?_, after⟩
    · rw [Registers.afterAsserts_pc]; omega
    · rw [Registers.afterAsserts_ap, wap, Nat.add_assoc, finish, join]
    · rw [Registers.afterAsserts_fp, wfp]
    · simp only [steps, StepCount.eval, hf, Option.some.injEq, zeroFlag, ↓reduceIte]
      omega

/-- Following a fork gives the equations of the arm that was executed, and goes on behind the join. -/
theorem follow {a : Fork} {mem : Memory} {s : Registers} {post : Exit → Nat → Nat → Prop}
    {pc d n : Nat} {rest : List Instr} (join : apIncs (a.left d) = apIncs (a.right d))
    (small : pc + codeSize (a.code d) < 2 ^ 32)
    (next : a.Holds mem s → Follow mem s post (pc + codeSize (a.code d)) (a.finish d)
      (n + (a.steps d 0).eval mem s) rest) : Follow mem s post pc d n (a.code d ++ rest) := by
  have over : codeSize (a.left d ++ [a.skip d]) = codeSize (a.left d) + 2 := size_append _ _
  have jump : Instr.size ⟨.jump (.imm (2 + codeSize (a.right d) : Int)) true, false⟩ = 2 := rfl
  rw [size] at small next
  rw [show a.code d ++ rest = a.test d :: (a.left d ++ a.skip d :: (a.right d ++ rest)) by simp [code]]
  refine .fork (a.left d ++ [a.skip d]) (dest := a.right d ++ rest) (by simp) (by omega) (by omega)
    (fun z => ?_) (fun x hx nz => ?_)
  · refine .block a.z fun held => .jump (a.right d) rfl rfl rfl ?_
      ((next (.inl ⟨z, held⟩)).at_ ?_ rfl ?_) <;>
      simp only [steps, StepCount.eval, z, ↓reduceIte, left, start, jump] at small ⊢ <;> omega
  · refine .block a.nz fun held => (next (.inr ⟨x, hx, nz, held⟩)).at_ ?_ (congrArg _ join) ?_ <;>
      simp only [steps, StepCount.eval, hx, Option.some.injEq, nz, ↓reduceIte, right, start] at over ⊢ <;> omega

end Fork

/-- A straight-line prefix, one internal fork, and a straight-line suffix. -/
structure Joined where
  /-- Equations before the fork. -/
  pre : Checks
  /-- The internal conditional. -/
  fork : Fork
  /-- Common continuation. -/
  post : Checks
  /-- One Sierra exit. -/
  outs : List RefExpr

namespace Joined

/-- Prefix instructions. -/
def first (a : Joined) := a.pre.emit 0

/-- Allocation at the internal conditional. -/
def d (a : Joined) := apIncs a.first

/-- Suffix instructions. -/
def last (a : Joined) := a.post.emit (a.fork.finish a.d)

/-- Whole fragment. -/
def code (a : Joined) := a.first ++ (a.fork.code a.d ++ a.last)

/-- Branch with equal ap changes and exact path-dependent step counts. -/
def branch (a : Joined) : BranchImpl :=
  let ap := a.fork.finish a.d + apIncs a.last
  ⟨.fallthrough, ap, a.fork.steps a.d (a.first.length + a.last.length),
    a.outs.map (RefExpr.shift ap)⟩

/-- Check encoding, local jump bounds, and agreement on the allocation offset. -/
def build (a : Joined) (rc : Option (CellRef × Nat)) (uses : Nat) : Option Compiled :=
  if a.code.all Instr.valid = true ∧ codeSize a.code < 2 ^ 32 ∧
      apIncs (a.fork.left a.d) = apIncs (a.fork.right a.d) then
    some ⟨a.code, [a.branch], uses, rc⟩
  else none

theorem sound {a : Joined} {sem : HeapSem} {ins : List RefExpr} {c : Compiled}
    {rc : Option (CellRef × Nat)} {uses : Nat} (h : a.build rc uses = some c)
    (proof : ∀ mem s vs, Entry mem s (sem mem) ins vs rc uses → a.pre.Holds mem s →
      a.fork.Holds mem s → a.post.Holds mem s → Result mem s (sem mem) 0 vs a.outs) :
    c.ImplementsH sem ins := by
  unfold build at h
  split at h
  case isFalse => cases h
  rename_i valid
  cases h
  obtain ⟨valid, small, join⟩ := valid
  simp only [code, size_append] at small
  refine Follow.implements valid fun mem s vs e => .start a.pre fun pre => ?_
  refine .at_ (pc := codeSize a.first) (d := a.d) (n := a.first.length) ?_ rfl rfl rfl
  refine Fork.follow join (by omega) fun fork => .last a.post fun post => ?_
  refine Compiled.leaves 0 rfl ?_ (proof mem s vs e pre fork post)
  simp only [Fork.steps, StepCount.eval, last]
  split <;> omega

end Joined

end HairyCairoSpec.Refine
