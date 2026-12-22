import HairyCairoSpec.Refine.Flow

/-! # A zero test with two external exits

A zero flag continues with the first arm and jumps past the nonzero
arm. The nonzero arm jumps to an external statement. Each arm may
contain nested tests. The zero arm may also have a final block after
the jump. All three bodies use the original allocation frame.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The two paths can have different allocation and step counts. -/
structure Decision where
  /-- Equations before the conditional. -/
  pre : Checks
  /-- Entry-relative flag. -/
  flag : CellRef
  /-- Whether the test advances ap. -/
  inc : Bool
  /-- First part of the success path. -/
  yes : Flow
  /-- Rejection path before the external jump. -/
  no : Flow
  /-- Final part of the success path. -/
  last : Flow
  /-- Successful output references in the original frame. -/
  ok : List RefExpr
  /-- Rejection output references in the original frame. -/
  fail : List RefExpr

namespace Decision

/-- Leading equations. -/
def start (a : Decision) := a.pre.emit 0

/-- Allocation at the start of both branches. -/
def d (a : Decision) := apIncs a.start + incApBy a.inc

/-- The success path jumps over the rejection body and the external jump. -/
def head (a : Decision) := Flow.seq a.yes (Flow.jump a.yes.finish (codeSize a.no.code + 2))

/-- Skip the first arm on nonzero. -/
def test (a : Decision) := Flow.test a.flag (apIncs a.start) a.inc a.head

/-- Offset of the external jump. -/
def j (a : Decision) := codeSize a.start + 2 + codeSize a.head.code + codeSize a.no.code

/-- External jump taken on rejection. -/
def go (a : Decision) (T : Int) : Instr := ⟨.jump (.imm (T - a.j)) true, false⟩

/-- All instructions in execution layout. -/
def code (a : Decision) (T : Int) :=
  a.start ++ (a.test :: (a.head.code ++ (a.no.code ++ (a.go T :: a.last.code))))

/-- Count the prefix and test, both success blocks and the bypass jump. -/
def success (a : Decision) : BranchImpl :=
  ⟨.fallthrough, a.last.finish, .thenDo (.fixed (a.start.length+1)) (.thenDo a.head.steps a.last.steps),
    a.ok.map (RefExpr.shift a.last.finish)⟩

/-- Count the prefix, test, rejection body and external jump. -/
def failure (a : Decision) (T : Int) : BranchImpl :=
  ⟨.jump a.j (T - a.j), a.no.finish, .thenDo (.fixed (a.start.length+2)) a.no.steps,
    a.fail.map (RefExpr.shift a.no.finish)⟩

/-- All fragments meet at the advertised allocations and land at their intended exits. -/
def ready (a : Decision) : Bool :=
  a.head.ready && a.no.ready && a.last.ready &&
    a.head.start == a.d && a.no.start == a.d && a.last.start == a.head.finish &&
    a.no.skip == 0 && a.last.skip == 0

/-- Check the valid instruction forms and bound every internal relative jump. -/
def build (a : Decision) (T : Int) (rc : Option (CellRef × Nat)) (uses : RcUses) :
    Option Compiled :=
  if a.ready && (a.code T).all Instr.valid && codeSize (a.code T) < 2 ^ 32 then
    some ⟨a.code T, [a.success, a.failure T], uses, rc⟩
  else none

/-- The two paths require only the equations of executed instructions. -/
def Sound (a : Decision) (sem : HeapSem) (ins : List RefExpr)
    (rc : Option (CellRef × Nat)) (uses : RcUses) : Prop :=
  ∀ mem s vs, Entry mem s (sem mem) ins vs rc (uses.eval mem s) → a.pre.Holds mem s →
    ∀ z, a.flag.read mem s = some z →
      (z = 0 → a.yes.Holds mem s → a.last.Holds mem s → Result mem s (sem mem) 0 vs a.ok) ∧
      (z ≠ 0 → a.no.Holds mem s → Result mem s (sem mem) 1 vs a.fail)

theorem size (a : Decision) (T : Int) :
    codeSize (a.code T) = codeSize a.start +
      (2 + (codeSize a.head.code + (codeSize a.no.code + (2 + codeSize a.last.code)))) := by
  simp only [code, size_append, codeSize_cons]
  rfl

theorem sound {a : Decision} {T : Int} {sem : HeapSem} {ins : List RefExpr} {c : Compiled}
    {rc : Option (CellRef × Nat)} {uses : RcUses} (h : a.build T rc uses = some c)
    (proof : a.Sound sem ins rc uses) : c.ImplementsH sem ins := by
  unfold build at h
  split at h
  case isFalse => cases h
  rename_i checked
  cases h
  intro mem s t n vs hs run exit
  have bound := hs.pcBound
  have load := hs.loaded
  simp only [Compiled.size, size, InRange] at run exit
  simp only [Bool.and_eq_true, decide_eq_true_eq, size] at checked
  obtain ⟨⟨ready, valid⟩, small⟩ := checked
  simp only [Decision.ready, Bool.and_eq_true, beq_iff_eq] at ready
  obtain ⟨⟨⟨⟨⟨⟨⟨okH, okN⟩, okL⟩, headD⟩, noD⟩, lastD⟩, noS⟩, lastS⟩ := ready
  simp only [code, List.all_append, List.all_cons, Bool.and_eq_true] at valid
  obtain ⟨vp, vt, vh, vn, vj, vl⟩ := valid
  simp only [code, loaded_appendCode, loaded_cons] at load
  obtain ⟨lp, lt, lh, ln, lj, ll⟩ := load
  have st : a.test.size = 2 := rfl
  have sj : (a.go T).size = 2 := rfl
  rw [st] at lh ln lj ll
  rw [sj] at ll
  obtain ⟨hpre, k, rfl, rest₁⟩ := RunIn.asserts (code := a.start) (a.pre.isAssert 0) vp lp
    (fun _ _ => ⟨by omega, by omega⟩) run exit
  have pc₁ := s.afterAsserts_pc a.start
  obtain ⟨u, m, rfl, ⟨x, hx, hz, hn, ha, hf⟩, rest⟩ := rest₁.stepAt (ins := a.test)
    ⟨by omega, by omega⟩ exit vt (by rw [pc₁]; exact lt)
  rw [CellRef.read_shift (s.afterAsserts_ap a.start) (s.afterAsserts_fp a.start)] at hx
  obtain ⟨success, fail⟩ :=
    proof mem s vs hs.entry (Checks.of_run (qs := a.pre) rfl rfl hpre) x hx
  have ap : u.ap = s.ap + a.d := by
    rw [ha, Registers.afterAsserts_ap, Nat.add_assoc]
    rfl
  have fp : u.fp = s.fp := hf.trans (s.afterAsserts_fp a.start)
  by_cases z : x = 0
  · have pc := hz z
    rw [pc₁, st] at pc
    have skip : a.head.skip = codeSize a.no.code + 2 := rfl
    rw [← pc] at lh
    obtain ⟨held, v, m', pos, va, vf, len, next⟩ :=
      a.head.run hs.apBound (by rw [headD, ap]) fp (by omega) (by omega) okH vh lh
        (fun _ _ => ⟨by omega, by omega⟩) rest exit
    have vp : v.pc = s.pc + codeSize a.start + 2 + codeSize a.head.code + codeSize a.no.code + 2 :=
      by omega
    rw [← vp] at ll
    obtain ⟨last, w, k, endPc, endAp, endFp, steps, tail⟩ :=
      a.last.run hs.apBound (by rw [lastD, va]) vf (by omega) (by omega) okL vl ll
        (fun _ _ => ⟨by omega, by omega⟩) next exit
    obtain ⟨rfl, rfl⟩ := tail.stop (by unfold InRange; omega)
    obtain ⟨ws, hws, rel⟩ := success z held.1 last
    refine ⟨0, ws, _, rfl, ?_, endAp, endFp, ?_, (evalRefs_shift endAp endFp a.ok).trans hws, rel⟩
    · simp only [Decision.success, Exit.pc, Compiled.size, size]; omega
    · simp only [Decision.success, StepCount.eval]; omega
  · obtain ⟨off, ho, pc⟩ := hn z
    cases ho
    rw [relJump_small (by omega) (by omega) (by omega), pc₁] at pc
    have pos : u.pc = s.pc + codeSize a.start + 2 + codeSize a.head.code := by omega
    rw [← pos] at ln lj
    obtain ⟨held, v, m', vp, va, vf, len, next⟩ :=
      a.no.run hs.apBound (by rw [noD, ap]) fp (by omega) (by omega) okN vn ln
        (fun _ _ => ⟨by omega, by omega⟩) rest exit
    rw [noS, Nat.add_zero] at vp
    obtain ⟨w, k, rfl, ⟨_, imm, out, wa, wf⟩, tail⟩ := next.stepAt (ins := a.go T)
      ⟨by omega, by omega⟩ exit vj (by rw [vp]; exact lj)
    cases imm
    have wp : w.pc = Exit.pc s.pc (codeSize (a.code T)) (a.failure T).exit := by
      rw [out, vp, pos]
      simp only [failure, Exit.pc, jumpTarget, j, ite_true, Nat.add_assoc]
    have outside := hs.exitsOutside (a.failure T) (by simp)
    change ¬ InRange s.pc (codeSize (a.code T)) (Exit.pc s.pc (codeSize (a.code T)) (a.failure T).exit) at outside
    rw [← wp, size] at outside
    obtain ⟨rfl, rfl⟩ := tail.stop outside
    obtain ⟨ws, hws, rel⟩ := fail z held
    have endAp : t.ap = s.ap + a.no.finish := wa.trans va
    have endFp := wf.trans vf
    refine ⟨1, ws, _, rfl, wp, endAp, endFp, ?_, (evalRefs_shift endAp endFp a.fail).trans hws, rel⟩
    simp only [failure, StepCount.eval]
    omega

end Decision

end HairyCairoSpec.Refine
