import HairyCairoSpec.Refine.Paths

/-! # A block ending in one external conditional jump -/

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
  intro mem s t n vs hs run exit
  have load := hs.loaded
  have size : codeSize (a.pre ++ [a.jump T]) = codeSize a.pre + 2 := by
    simp only [codeSize, List.map_append, List.sum_append]
    rfl
  simp only [Compiled.size, size] at run exit
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at valid
  obtain ⟨lp, lj, -⟩ := (loaded_appendCode.mp load).imp_right loaded_cons.mp
  obtain ⟨holds, m, rfl, after⟩ := RunIn.asserts (code := a.pre) (a.start.isAssert 0) valid.1 lp
    (fun j hj => ⟨by omega, by omega⟩) run exit
  have pc := s.afterAsserts_pc a.pre
  obtain ⟨u, k, rfl, ⟨x, hx, hz, hn, ha, hf⟩, rest⟩ := after.stepAt (ins := a.jump T)
    ⟨by omega, by omega⟩ exit valid.2 (by rw [pc]; exact lj)
  rw [CellRef.read_shift (s.afterAsserts_ap a.pre) (s.afterAsserts_fp a.pre)] at hx
  have ap : u.ap = s.ap + apIncs a.pre := ha.trans (s.afterAsserts_ap a.pre)
  have fp : u.fp = s.fp := hf.trans (s.afterAsserts_fp a.pre)
  obtain ⟨zero, nonzero⟩ := proof mem s vs hs.entry (Checks.of_run rfl rfl holds) x hx
  by_cases z : x = 0
  · have hpc := hz z
    rw [pc, show (a.jump T).size = 2 from rfl] at hpc
    obtain ⟨rfl, he⟩ := rest.stop (by unfold InRange; omega)
    subst t
    obtain ⟨ws, hws, rel⟩ := zero z
    refine ⟨0, ws, _, rfl, ?_, ap, fp, rfl, (evalRefs_shift ap fp a.zero).trans hws, rel⟩
    simp only [branch, Exit.pc, Compiled.size, size]; omega
  · obtain ⟨v, hv, hpc⟩ := hn z
    cases hv
    rw [pc] at hpc
    have outside := hs.exitsOutside (a.branch (a.target T) a.nonzero) (by simp)
    simp only [Compiled.size, size, branch, target, Exit.pc] at outside
    rw [← hpc] at outside
    obtain ⟨rfl, he⟩ := rest.stop outside
    subst t
    obtain ⟨ws, hws, rel⟩ := nonzero z
    exact ⟨1, ws, _, rfl, hpc, ap, fp, rfl, (evalRefs_shift ap fp a.nonzero).trans hws, rel⟩

end Test

end HairyCairoSpec.Refine
