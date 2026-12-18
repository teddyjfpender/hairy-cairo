import HairyCairoSpec.Refine.Choice
import HairyCairoSpec.Refine.Reserved

/-! # Composing forward-only CASM paths

The compiler emits nested conditionals whose several leaves jump to the
same continuation. Keep each fragment's equations relative to the original
entry, together with the exact allocation offsets, the distance skipped
after the fragment and an expression for the executed instruction count.
The composition rules require alignment of both allocation and targets.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- A code fragment, its equations, and a proof for an arbitrary surrounding
run. Arithmetic side conditions are checked by the builder. -/
structure Flow where
  /-- Allocation offset upon entry. -/
  start : Nat
  /-- Allocation offset at the common exit. -/
  finish : Nat
  /-- Words skipped beyond this fragment. -/
  skip : Nat
  /-- Expression for the exact executed step count. -/
  steps : StepCount
  /-- Fragment instructions. -/
  code : List Instr
  /-- Static alignment and bounds checks. -/
  ready : Bool
  /-- Equations of the executed path. -/
  Holds : Memory → Registers → Prop
  /-- Every run through this fragment establishes the equations and reaches the common exit. -/
  run : ∀ {mem : Memory} {s t u : Registers} {inside : Nat → Prop} {n : Nat},
    s.ap < 2 ^ 64 → t.ap = s.ap + start → t.fp = s.fp →
    t.pc + codeSize code + skip < 2 ^ 65 → codeSize code + skip < 2 ^ 32 →
    ready = true → code.all Instr.valid = true → Loaded mem t.pc (wordsOf code) →
    (∀ j, j < codeSize code → inside (t.pc + j)) →
    RunIn mem inside n t u → ¬ inside u.pc →
    Holds mem s ∧ ∃ v m, v.pc = t.pc + codeSize code + skip ∧ v.ap = s.ap + finish ∧
      v.fp = s.fp ∧ n = steps.eval mem s + m ∧ RunIn mem inside m v u

namespace Flow

/-- Assertions with ordinary optional ap increments. -/
def checks (d : Nat) (xs : Checks) : Flow where
  start := d
  finish := d + apIncs (xs.emit d)
  skip := 0
  steps := .fixed (xs.emit d).length
  code := xs.emit d
  ready := true
  Holds := xs.Holds
  run := by
    intro mem s t u inside n _ ap fp _ _ _ valid loaded hin run out
    obtain ⟨h, m, rfl, tail⟩ := RunIn.asserts (code := xs.emit d) (xs.isAssert d)
      valid loaded hin run out
    refine ⟨Checks.of_run ap fp h, _, _, ?_, ?_, ?_, ?_, tail⟩
    · exact t.afterAsserts_pc _
    · rw [Registers.afterAsserts_ap, ap, Nat.add_assoc]
    · exact (t.afterAsserts_fp _).trans fp
    · rfl

/-- A constant allocation, including the alignment on a shorter arm. -/
def reserve (d k : Nat) : Flow where
  start := d
  finish := d + k
  skip := 0
  steps := .fixed 1
  code := [reserveInstr k]
  ready := d < 2 ^ 32 && k < 2 ^ 32
  Holds := fun _ _ => True
  run := by
    intro mem s t u inside n bound ap fp _ _ ready valid loaded hin run out
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ready valid
    have size : (reserveInstr k).size = 2 := rfl
    have entry := hin 0 (by simp [codeSize_cons, size, codeSize_nil])
    obtain ⟨v, m, rfl, ⟨_, imm, pc, inc, same⟩, tail⟩ :=
      run.stepAt entry out valid.1 (loaded_cons.mp loaded).1
    cases imm
    rw [apAdd_small (by omega) (by omega) (by omega)] at inc
    refine ⟨trivial, v, m, ?_, ?_, same.trans fp, ?_, tail⟩
    · simp only [codeSize_cons, codeSize_nil, Nat.add_zero, pc]
    · omega
    · rw [StepCount.eval_fixed, Nat.add_comm]

/-- A short jump over k further words. -/
def jump (d k : Nat) (b : Bool := false) : Flow where
  start := d
  finish := d + incApBy b
  skip := k
  steps := .fixed 1
  code := [⟨.jump (.imm (k+2 : Nat)) true, b⟩]
  ready := true
  Holds := fun _ _ => True
  run := by
    intro mem s t u inside n _ ap fp pcBound small _ valid loaded hin run out
    simp only [List.all_cons, Bool.and_eq_true] at valid
    change t.pc + 2 + k < 2 ^ 65 at pcBound
    change 2 + k < 2 ^ 32 at small
    have entry := hin 0 (show 0 < 2 from by decide)
    obtain ⟨v, m, rfl, ⟨_, imm, pc, inc, same⟩, tail⟩ :=
      run.stepAt entry out valid.1 (loaded_cons.mp loaded).1
    cases imm
    simp only [jumpTarget, ite_true] at pc
    rw [relJump_small (by omega) (by omega) (by omega)] at pc
    refine ⟨trivial, v, m, ?_, ?_, same.trans fp, ?_, tail⟩
    · change v.pc = t.pc + 2 + k
      omega
    · rw [inc, ap, Nat.add_assoc]
    · rw [StepCount.eval_fixed, Nat.add_comm]

/-- Sequence at a common allocation boundary. -/
def seq (a b : Flow) : Flow where
  start := a.start
  finish := b.finish
  skip := b.skip
  steps := .thenDo a.steps b.steps
  code := a.code ++ b.code
  ready := a.ready && b.ready && a.skip == 0 && a.finish == b.start
  Holds := fun mem s => a.Holds mem s ∧ b.Holds mem s
  run := by
    intro mem s t u inside n bound ap fp limit small ready valid loaded hin run out
    simp only [Bool.and_eq_true, beq_iff_eq] at ready
    obtain ⟨⟨⟨ok₁, ok₂⟩, skip⟩, agree⟩ := ready
    simp only [List.all_append, Bool.and_eq_true] at valid
    simp only [size_append] at limit small hin ⊢
    obtain ⟨l, r⟩ := loaded_appendCode.mp loaded
    obtain ⟨h, v, m, pc, va, vf, n₁, tail⟩ :=
      a.run bound ap fp (by omega) (by omega) ok₁ valid.1 l
        (fun j hj => hin j (by omega)) run out
    rw [skip, Nat.add_zero] at pc
    rw [← pc] at r
    have ib : ∀ j, j < codeSize b.code → inside (v.pc + j) := by
      intro j hj
      rw [pc, Nat.add_assoc]
      exact hin _ (by omega)
    obtain ⟨g, w, k, wp, wa, wf, n₂, rest⟩ :=
      b.run bound (s := s) (by omega) vf (by omega) (by omega) ok₂ valid.2 r ib tail out
    exact ⟨⟨h, g⟩, w, k, by omega, wa, wf, by rw [StepCount.eval]; omega, rest⟩

/-- A conditional test, with a jump over the fallthrough arm. -/
def test (flag : CellRef) (d : Nat) (inc : Bool) (z : Flow) : Instr :=
  ⟨.jnz (.imm (2 + codeSize z.code : Nat)) (flag.shift d), inc⟩

/-- A forward test can jump into one of the blocks already present
inside the fallthrough code. Verify both views of the bytes and the
join address. An arm that ends early must skip the intervening words. -/
def branch (flag : CellRef) (d : Nat) (inc : Bool) (z nz : Flow)
    (entry pad finishCode : List Instr) (skip : Nat) : Flow where
  start := d
  finish := z.finish
  skip := skip
  steps := .fork flag z.steps nz.steps
  code := ⟨.jnz (.imm (2 + codeSize entry : Nat)) (flag.shift d), inc⟩ :: (z.code ++ pad)
  ready := z.ready && nz.ready && z.start == d + incApBy inc && nz.start == z.start &&
    nz.finish == z.finish && z.skip == codeSize pad + skip &&
    nz.skip == codeSize finishCode + skip &&
    decide (z.code ++ pad = entry ++ (nz.code ++ finishCode))
  Holds := fun mem s => (flag.read mem s = some 0 ∧ z.Holds mem s) ∨
    (∃ x, flag.read mem s = some x ∧ x ≠ 0 ∧ nz.Holds mem s)
  run := by
    intro mem s t u inside n bound ap fp limit small ready valid loaded hin run out
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ready
    obtain ⟨⟨⟨⟨⟨⟨⟨ok₁, ok₂⟩, start⟩, same⟩, finish⟩, skip₁⟩, skip₂⟩, bytes⟩ := ready
    have size : Instr.size ⟨.jnz (.imm (2 + codeSize entry : Nat)) (flag.shift d), inc⟩ = 2 := rfl
    simp only [List.all_cons, Bool.and_eq_true] at valid
    simp only [codeSize_cons, size] at limit small hin ⊢
    simp only [loaded_cons, size] at loaded
    obtain ⟨lt, body⟩ := loaded
    obtain ⟨v, m, rfl, ⟨x, hx, clear, set, va, vf⟩, tail⟩ :=
      run.stepAt (hin 0 (by omega)) out valid.1 lt
    rw [CellRef.read_shift ap fp] at hx
    have va' : v.ap = s.ap + z.start := by rw [va, ap, Nat.add_assoc, start]
    have vf' := vf.trans fp
    by_cases zero : x = 0
    · subst x
      have pc := clear rfl
      rw [size] at pc
      simp only [size_append] at limit small hin ⊢
      have l := (loaded_appendCode.mp body).1
      rw [← pc] at l
      have left : ∀ j, j < codeSize z.code → inside (v.pc + j) := by
        intro j hj
        rw [pc, Nat.add_assoc]
        exact hin _ (by omega)
      simp only [List.all_append, Bool.and_eq_true] at valid
      obtain ⟨h, w, k, wp, wa, wf, n₁, rest⟩ :=
        z.run bound va' vf' (by omega) (by omega) ok₁ valid.2.1 l left tail out
      refine ⟨Or.inl ⟨hx, h⟩, w, k, by omega, wa, wf, ?_, rest⟩
      simp only [StepCount.eval, hx, ↓reduceIte]
      omega
    · simp only [bytes, size_append, loaded_appendCode, List.all_append, Bool.and_eq_true]
        at limit small hin body valid ⊢
      obtain ⟨_, imm, pc⟩ := set zero
      cases imm
      rw [relJump_small (by omega) (by omega) (by omega)] at pc
      have pc' : v.pc = t.pc + 2 + codeSize entry := by omega
      have r := body.2.1
      rw [← pc'] at r
      have right : ∀ j, j < codeSize nz.code → inside (v.pc + j) := by
        intro j hj
        rw [pc', Nat.add_assoc, Nat.add_assoc]
        exact hin _ (by omega)
      obtain ⟨h, w, k, wp, wa, wf, n₂, rest⟩ :=
        nz.run bound (s := s) (by omega) vf' (by omega) (by omega) ok₂ valid.2.2.1 r right tail out
      refine ⟨Or.inr ⟨_, hx, zero, h⟩, w, k, by omega, by omega, wf, ?_, rest⟩
      simp only [StepCount.eval, hx, Option.some.injEq, zero, ↓reduceIte]
      omega

/-- Compose adjacent forward arms at a shared join. -/
def fork (flag : CellRef) (d : Nat) (inc : Bool) (z nz : Flow) : Flow :=
  branch flag d inc z nz z.code nz.code [] nz.skip

/-- The nonzero arm starts k instructions inside the zero arm. -/
def shared (flag : CellRef) (d : Nat) (inc : Bool) (z nz : Flow) (k : Nat) : Flow :=
  branch flag d inc z nz (z.code.take k) [] (z.code.drop (k+nz.code.length)) z.skip

/-- A checked flow starts at zero and has a single, immediate fallthrough. -/
def build (a : Flow) (outs : List RefExpr) (rc : Option (CellRef × Nat)) (uses : Nat) :
    Option Compiled :=
  if a.ready && a.start == 0 && a.skip == 0 && a.code.all Instr.valid && codeSize a.code < 2 ^ 32 then
    some ⟨a.code, [⟨.fallthrough, a.finish, a.steps, outs.map (RefExpr.shift a.finish)⟩], uses, rc⟩
  else none

theorem sound {a : Flow} {outs ins : List RefExpr} {sem : HeapSem}
    {c : Compiled} {rc : Option (CellRef × Nat)} {uses : Nat}
    (h : a.build outs rc uses = some c)
    (proof : ∀ mem s vs, Entry mem s (sem mem) ins vs rc uses →
      a.Holds mem s → Result mem s (sem mem) 0 vs outs) :
    c.ImplementsH sem ins := by
  unfold build at h
  split at h
  case isFalse => cases h
  rename_i ready
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ready
  obtain ⟨⟨⟨⟨ok, start⟩, skip⟩, valid⟩, small⟩ := ready
  cases h
  intro mem s t n vs hs run exit
  have pc := hs.pcBound
  simp only [Compiled.size] at run exit
  obtain ⟨holds, v, m, vp, va, vf, len, rest⟩ :=
    a.run hs.apBound (t := s) (by omega) rfl (by omega) (by omega) ok valid hs.loaded
      (fun j hj => ⟨by omega, by omega⟩) run exit
  obtain ⟨rfl, rfl⟩ := rest.stop (by unfold InRange; omega)
  obtain ⟨ws, hws, rel⟩ := proof mem s vs hs.entry holds
  exact ⟨0, ws, _, rfl, show t.pc = s.pc + codeSize a.code by omega, va, vf,
    len, (evalRefs_shift va vf outs).trans hws, rel⟩

end Flow

end HairyCairoSpec.Refine
