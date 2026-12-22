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
  intro mem s t n vs hs run exit
  have bound := hs.pcBound
  have load := hs.loaded
  simp only [Compiled.size, size, InRange] at run exit
  simp only [Bool.and_eq_true, decide_eq_true_eq, size] at valid
  obtain ⟨⟨valid, small⟩, join⟩ := valid
  simp only [code, List.all_append, List.all_cons, Bool.and_eq_true] at valid
  obtain ⟨vt, vl, vm, vr, vj, -, vg⟩ := valid
  simp only [code, loaded_appendCode, loaded_cons] at load
  obtain ⟨lt, ll, lm, lr, lj, lp, lg⟩ := load
  have st : a.test.size = 2 := rfl
  have sj : (a.go T).size = 2 := rfl
  have sp : unsafePanicInstr.size = 2 := rfl
  rw [st] at ll lm lr lj lp lg
  rw [sj] at lp lg
  rw [sp] at lg
  obtain ⟨u, m, rfl, ⟨x, hx, hz, hn, ha, hf⟩, rest⟩ := run.stepAt (ins := a.test)
    ⟨by omega, by omega⟩ exit vt lt
  obtain ⟨ok, fail⟩ := proof mem s vs hs.entry
  have ap : u.ap = s.ap + 1 := ha
  by_cases z : x = 0
  · have pc := hz z
    rw [st] at pc
    rw [← pc] at ll lm lr lj lp
    obtain ⟨h₁, k, rfl, rest₁⟩ := RunIn.asserts (code := a.first) (a.pre.isAssert 1) vl ll
      (fun _ _ => ⟨by omega, by omega⟩) rest exit
    have p₁ := u.afterAsserts_pc a.first
    have a₁ : (u.afterAsserts a.first).ap = s.ap + a.d := by
      rw [Registers.afterAsserts_ap, ap, Nat.add_assoc]
      rfl
    obtain ⟨h₂, v, k, pf, af, ff, rfl, rest₂⟩ := Middle.run (a := a.middle) (d := a.d)
      a₁ ((u.afterAsserts_fp a.first).trans hf) (by omega) (by omega)
      join vm (by rw [p₁]; exact lm) (fun _ _ => ⟨by omega, by omega⟩) rest₁ exit
    obtain ⟨h₃, k, rfl, rest₃⟩ := RunIn.asserts (code := a.last) (a.fail.checks.isAssert _) vr
      (by rw [pf, p₁]; exact lr) (fun _ _ => ⟨by omega, by omega⟩) rest₂ exit
    have p₂ := v.afterAsserts_pc a.last
    have a₂ : (v.afterAsserts a.last).ap = s.ap + a.ap := by
      rw [Registers.afterAsserts_ap, af, Nat.add_assoc]
      rfl
    have f₂ := (v.afterAsserts_fp a.last).trans ff
    obtain ⟨w, m, rfl, ⟨y, hy, hzero, hnz, wa, wf⟩, rest₄⟩ := rest₃.stepAt (ins := a.go T)
      ⟨by omega, by omega⟩ exit vj (by rw [p₂, pf, p₁]; exact lj)
    rw [CellRef.read_shift a₂ f₂] at hy
    have nz : y ≠ 0 := by
      intro isZero
      have pw := hzero isZero
      rw [sj] at pw
      exact panic_absurd ⟨by omega, by omega⟩ (by rw [pw, p₂, pf, p₁]; exact lp) rest₄ exit
    obtain ⟨ws, hws, rel⟩ := fail (hx.trans (congrArg some z)) (Checks.of_run ap hf h₁) h₂ (Checks.of_run af ff h₃)
      (by rw [hy]; exact fun he => nz (Option.some.inj he))
    obtain ⟨off, ho, hw⟩ := hnz nz
    cases ho
    have hw' : w.pc = Exit.pc s.pc (codeSize (a.code T)) (a.failure T).exit := by
      rw [hw, p₂, pf, p₁, pc]
      simp only [failure, Exit.pc, j, Nat.add_assoc]
    have outside := hs.exitsOutside (a.failure T) (by simp)
    change ¬ InRange s.pc (codeSize (a.code T)) (Exit.pc s.pc (codeSize (a.code T)) (a.failure T).exit) at outside
    rw [← hw', size] at outside
    obtain ⟨rfl, rfl⟩ := rest₄.stop outside
    have hap : t.ap = s.ap + a.ap := by
      rw [wa, show incApBy (a.go T).incAp = 0 from rfl, Nat.add_zero, a₂]
    have hfp : t.fp = s.fp := wf.trans f₂
    refine ⟨1, ws, _, rfl, hw', hap, hfp, ?_, ?_, rel⟩
    · simp only [failure, Middle.eval_steps a.middle _ (2 + _ + _)]; omega
    · exact (evalRefs_shift hap hfp a.fail.outs).trans hws
  · obtain ⟨off, ho, pc⟩ := hn z
    cases ho
    unfold j at pc
    rw [relJump_small (by omega) (by omega) (by omega)] at pc
    have pc' : u.pc = s.pc + 2 + codeSize a.first + codeSize (a.middle.code a.d)
        + codeSize a.last + 2 + 2 := by omega
    rw [← pc'] at lg
    obtain ⟨hg, k, rfl, rest₄⟩ := RunIn.asserts (code := a.good) (a.ok.checks.isAssert 1) vg lg
      (fun _ _ => ⟨by omega, by omega⟩) rest exit
    obtain ⟨ws, hws, rel⟩ := ok (fun e => z (Option.some.inj (hx.symm.trans e)))
      (Checks.of_run ap hf hg)
    have pc₂ := u.afterAsserts_pc a.good
    obtain ⟨rfl, he⟩ := rest₄.stop (by unfold InRange; omega)
    subst t
    have hap : (u.afterAsserts a.good).ap = s.ap + (1 + apIncs a.good) := by
      rw [Registers.afterAsserts_ap, ap, Nat.add_assoc]
    have hfp := (u.afterAsserts_fp a.good).trans hf
    refine ⟨0, ws, _, rfl, ?_, hap, hfp, ?_, ?_, rel⟩
    · simp only [success, Exit.pc, Compiled.size, size]; omega
    · simp only [success, StepCount.eval_fixed]; omega
    · exact (evalRefs_shift hap hfp a.ok.outs).trans hws

end Guarded

end HairyCairoSpec.Refine
