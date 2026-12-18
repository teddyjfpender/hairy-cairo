import HairyCairoSpec.Refine.Paths

/-! # A fixed allocation followed by assertions -/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Reserve a constant number of cells before executing the body. -/
def reserveInstr (d : Nat) : Instr := ⟨.addAp (.imm d), false⟩

/-- A short positive ap advance and an assertion block. The references and
the equations of the body are all relative to the original frame. -/
def reserved (d : Nat) (body : Checks) (outs : List RefExpr)
    (rc : Option (CellRef × Nat) := none) (uses : Nat := 0) : Option Compiled :=
  let code := reserveInstr d :: body.emit d
  let ap := d + apIncs (body.emit d)
  if code.all Instr.valid && d < 2 ^ 32 then
    some ⟨code, [⟨.fallthrough, ap, code.length, outs.map (RefExpr.shift ap)⟩], uses, rc⟩
  else none

theorem reserved_sound {d : Nat} {body : Checks} {outs ins : List RefExpr} {sem : HeapSem}
    {c : Compiled} {rc : Option (CellRef × Nat)} {uses : Nat}
    (h : reserved d body outs rc uses = some c)
    (proof : ∀ mem s vs, Entry mem s (sem mem) ins vs rc uses →
      body.Holds mem s → Result mem s (sem mem) 0 vs outs) :
    c.ImplementsH sem ins := by
  simp only [reserved] at h
  split at h
  case isFalse => cases h
  rename_i valid
  simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨v, vb⟩, small⟩ := valid
  cases h
  intro mem s t n vs hs run exit
  obtain ⟨li, lb⟩ := loaded_cons.mp hs.loaded
  have sz : (reserveInstr d).size = 2 := rfl
  simp only [Compiled.size, codeSize_cons, sz] at run exit
  obtain ⟨u, m, rfl, ⟨a, ha, pc, ap, fp⟩, next⟩ := run.stepAt (ins := reserveInstr d)
    ⟨by omega, by omega⟩ exit v li
  cases ha
  rw [apAdd_small (by have := hs.apBound; omega) (by omega) (by omega)] at ap
  have stepAp : u.ap = s.ap + d := by omega
  rw [sz] at pc
  obtain ⟨holds, k, rfl, rest⟩ := RunIn.asserts (code := body.emit d) (body.isAssert d) vb
    (by rw [pc, ← sz]; exact lb) (fun _ _ => ⟨by omega, by omega⟩) next exit
  have final := u.afterAsserts_pc (body.emit d)
  obtain ⟨rfl, rfl⟩ := rest.stop (by unfold InRange; omega)
  obtain ⟨ws, hws, rel⟩ := proof mem s vs hs.entry (Checks.of_run stepAp fp holds)
  have ap' : (u.afterAsserts (body.emit d)).ap = s.ap + (d + apIncs (body.emit d)) := by
    rw [Registers.afterAsserts_ap, stepAp, Nat.add_assoc]
  have fp' := (u.afterAsserts_fp (body.emit d)).trans fp
  refine ⟨0, ws, _, rfl, ?_, ap', fp', ?_, (evalRefs_shift ap' fp' outs).trans hws, rel⟩
  · simp only [Exit.pc, Compiled.size, codeSize_cons, sz]
    omega
  · simp only [List.length_cons, StepCount.eval_fixed]

end HairyCairoSpec.Refine
