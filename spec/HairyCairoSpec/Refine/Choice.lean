import HairyCairoSpec.Refine.Paths

/-! # Two-way libfuncs

The shared control flow is a block of assertions, a conditional jump to the
success arm, a failure arm ending with an external jump, then the success
arm falling through. Empty blocks are allowed. The arithmetic proof receives
the asserted equations and the condition actually taken. In particular a
hint at the conditional jump has no semantics here.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

theorem size_append (a b : List Instr) : codeSize (a ++ b) = codeSize a + codeSize b := by
  induction a with
  | nil => simp [codeSize_nil]
  | cons i a ih => simp [codeSize_cons, ih, Nat.add_assoc]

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
  rename_i valid
  cases h
  intro mem s t n vs hs run exit
  have bound := hs.pcBound
  have load := hs.loaded
  simp only [Compiled.size, size, InRange] at run exit
  simp only [Bool.and_eq_true, decide_eq_true_eq, size] at valid
  obtain ⟨valid, small⟩ := valid
  simp only [code, List.all_append, List.all_cons, Bool.and_eq_true] at valid
  obtain ⟨vp, vt, vb, vj, vg⟩ := valid
  simp only [code, loaded_appendCode, loaded_cons] at load
  obtain ⟨lp, lt, lb, lj, lg⟩ := load
  have st : a.test.size = 2 := rfl
  have sj : (a.go T).size = 2 := rfl
  rw [st] at lb lj lg
  rw [sj] at lg
  obtain ⟨hpre, k, rfl, rest₁⟩ := RunIn.asserts (code := a.pre) (a.start.isAssert 0) vp lp
    (fun _ _ => ⟨by omega, by omega⟩) run exit
  have first := proof mem s vs hs.entry (Checks.of_run (qs := a.start) rfl rfl hpre)
  have pc₁ := s.afterAsserts_pc a.pre
  obtain ⟨u, m, rfl, ⟨x, hx, hz, hn, ha, hf⟩, rest⟩ := rest₁.stepAt (ins := a.test)
    ⟨by omega, by omega⟩ exit vt (by rw [pc₁]; exact lt)
  rw [CellRef.read_shift (s.afterAsserts_ap a.pre) (s.afterAsserts_fp a.pre)] at hx
  obtain ⟨ok, fail⟩ := first x hx
  have ap : u.ap = s.ap + a.d := by
    rw [ha, Registers.afterAsserts_ap, Nat.add_assoc]
    rfl
  have fp : u.fp = s.fp := hf.trans (s.afterAsserts_fp a.pre)
  by_cases z : x = 0
  · have pc := hz z
    rw [pc₁, st] at pc
    rw [← pc] at lb lj
    obtain ⟨hb, k, rfl, rest₂⟩ := RunIn.asserts (code := a.bad) (a.fail.checks.isAssert a.d) vb lb
      (fun _ _ => ⟨by omega, by omega⟩) rest exit
    obtain ⟨ws, hws, rel⟩ := fail z (Checks.of_run ap fp hb)
    have pc₂ := u.afterAsserts_pc a.bad
    obtain ⟨v, m, rfl, ⟨off, ho, hv, hA, hF⟩, rest₃⟩ := rest₂.stepAt (ins := a.go T)
      ⟨by omega, by omega⟩ exit vj (by rw [pc₂]; exact lj)
    cases ho
    have hv' : v.pc = Exit.pc s.pc (codeSize (a.code T)) (a.failure T).exit := by
      rw [hv, pc₂, pc]
      simp only [failure, Exit.pc, jumpTarget, j, ite_true, Nat.add_assoc]
    have outside := hs.exitsOutside (a.failure T) (by simp)
    change ¬ InRange s.pc (codeSize (a.code T)) (Exit.pc s.pc (codeSize (a.code T)) (a.failure T).exit) at outside
    rw [← hv', size] at outside
    obtain ⟨rfl, rfl⟩ := rest₃.stop outside
    have hap : t.ap = s.ap + (a.d + apIncs a.bad) := by
      rw [hA, show incApBy (a.go T).incAp = 0 from rfl, Nat.add_zero,
        Registers.afterAsserts_ap, ap, Nat.add_assoc]
    have hfp : t.fp = s.fp := hF.trans ((u.afterAsserts_fp a.bad).trans fp)
    refine ⟨1, ws, _, rfl, hv', hap, hfp, ?_, ?_, rel⟩
    · simp only [failure, StepCount.eval_fixed]; omega
    · exact (evalRefs_shift hap hfp a.fail.outs).trans hws
  · obtain ⟨off, ho, pc⟩ := hn z
    cases ho
    rw [relJump_small (by omega) (by omega) (by omega), pc₁] at pc
    have pc' : u.pc = s.pc + codeSize a.pre + 2 + codeSize a.bad + 2 := by omega
    rw [← pc'] at lg
    obtain ⟨hg, k, rfl, rest₄⟩ := RunIn.asserts (code := a.good) (a.ok.checks.isAssert a.d) vg lg
      (fun _ _ => ⟨by omega, by omega⟩) rest exit
    obtain ⟨ws, hws, rel⟩ := ok z (Checks.of_run ap fp hg)
    have pc₂ := u.afterAsserts_pc a.good
    obtain ⟨rfl, he⟩ := rest₄.stop (by unfold InRange; omega)
    subst t
    have hap : (u.afterAsserts a.good).ap = s.ap + (a.d + apIncs a.good) := by
      rw [Registers.afterAsserts_ap, ap, Nat.add_assoc]
    have hfp := (u.afterAsserts_fp a.good).trans fp
    refine ⟨0, ws, _, rfl, ?_, hap, hfp, ?_, ?_, rel⟩
    · simp only [success, Exit.pc, Compiled.size, size]; omega
    · simp only [success, StepCount.eval_fixed]; omega
    · exact (evalRefs_shift hap hfp a.ok.outs).trans hws

end Choice

end HairyCairoSpec.Refine
