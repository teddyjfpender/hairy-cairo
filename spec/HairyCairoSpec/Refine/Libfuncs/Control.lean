import HairyCairoSpec.Refine.Exec
import HairyCairoSpec.Sierra.Libfuncs.Felt252
import HairyCairoSpec.Sierra.Libfuncs.Mem

/-! # Single-instruction control flow: `jump`, `branch_align`, `felt252_is_zero`

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/misc.rs` (`build_jump`,
`build_branch_align`, `build_is_zero`). `target` is the offset, in words, from the start of the
statement to the start of the target statement; the checker computes it from the layout.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- `jmp rel target`. -/
def jumpImpl (target : Int) (ins : List RefExpr) : Option Compiled :=
  if ins = [] then some ⟨[⟨.jump (.imm target) true, false⟩], [⟨.jump 0 target, 0, 1, []⟩], 0, none⟩
  else none

/-- `ap += k` when `k > 0`, nothing otherwise (`k` is the ap-change fix from the metadata). -/
def branchAlignImpl (k : Nat) (ins : List RefExpr) : Option Compiled :=
  if ins = [] then
    if k = 0 then some ⟨[], [⟨.fallthrough, 0, 0, []⟩], 0, none⟩
    else if k < 2 ^ 32 then some ⟨[⟨.addAp (.imm k), false⟩], [⟨.fallthrough, k, 1, []⟩], 0, none⟩
    else none
  else none

/-- `jmp rel target if [c] != 0`; the value must be a cell. -/
def felt252IsZeroImpl (target : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let c ← r.asDeref
    let i : Instr := ⟨.jnz (.imm target) c, false⟩
    if i.valid then
      some ⟨[i], [⟨.fallthrough, 0, 1, []⟩, ⟨.jump 0 target, 0, 1, [[.deref c]]⟩], 0, none⟩
    else none
  | _ => none

theorem jumpImpl_sound {target : Int} {ins : List RefExpr} {c : Compiled}
    (h : jumpImpl target ins = some c) : c.Implements nothing ins := by
  unfold jumpImpl at h
  split at h
  · rename_i hins; cases h; subst hins
    intro mem s u n vals hs hrun hout
    have hin : InRange s.pc (Compiled.size ⟨[⟨.jump (.imm target) true, false⟩],
        [⟨.jump 0 target, 0, 1, []⟩], 0, none⟩) s.pc := by
      simp [InRange, Compiled.size, codeSize, Instr.size, Instr.repr, ResOperand.desc,
        DerefOrImm.toRes]
    have hl := (loaded_cons.mp hs.loaded).1
    obtain ⟨t, m, rfl, hsem, hrest⟩ := hrun.stepAt hin hout
      (by simp [Instr.valid, Instr.rawOffsets, ResOperand.desc, DerefOrImm.toRes, offsetOk]) hl
    obtain ⟨v, hv, hpc, hap, hfp⟩ := hsem
    simp only [DerefOrImm.eval, Option.some.injEq] at hv; subst hv
    have hex := hs.exitsOutside _ (List.mem_singleton_self _)
    have htpc : t.pc = Exit.pc s.pc
        (Compiled.size ⟨[⟨.jump (.imm target) true, false⟩], [⟨.jump 0 target, 0, 1, []⟩], 0, none⟩)
        (.jump 0 target) := by
      rw [hpc]; simp [jumpTarget, Exit.pc]
    obtain ⟨rfl, rfl⟩ := hrest.stop (htpc ▸ hex)
    cases hs.typed
    refine ⟨0, [], _, rfl, htpc, by simp [hap, incApBy], hfp, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

theorem branchAlignImpl_sound {k : Nat} {ins : List RefExpr} {c : Compiled}
    (h : branchAlignImpl k ins = some c) : c.Implements nothing ins := by
  unfold branchAlignImpl at h
  split at h
  · rename_i hins; subst hins
    split at h
    · cases h
      apply implements_of_noCode
      intro mem s vals _ hpre; cases hpre
      exact ⟨[], rfl, rfl, rfl, rfl⟩
    · rename_i hk0
      split at h
      · rename_i hk
        cases h
        intro mem s u n vals hs hrun hout
        have hsz : Instr.size ⟨.addAp (.imm k), false⟩ = 2 := rfl
        have hin : InRange s.pc (Compiled.size ⟨[⟨.addAp (.imm k), false⟩],
            [⟨.fallthrough, k, 1, []⟩], 0, none⟩) s.pc := by
          simp [InRange, Compiled.size, codeSize, hsz]
        have hl := (loaded_cons.mp hs.loaded).1
        have hv : Instr.valid ⟨.addAp (.imm k), false⟩ = true := by
          simp [Instr.valid, Instr.rawOffsets, ResOperand.desc, offsetOk]
        obtain ⟨t, m, rfl, hsem, hrest⟩ := hrun.stepAt hin hout hv hl
        obtain ⟨v, hv, hpc, hap, hfp⟩ := hsem
        simp only [ResOperand.eval, Option.some.injEq] at hv; subst hv
        rw [apAdd_small (by have := hs.apBound; omega) (by omega) (by omega)] at hap
        have hex : ¬ InRange s.pc 2 t.pc := by simp [InRange, hpc, hsz]
        obtain ⟨rfl, rfl⟩ := hrest.stop (by simpa [Compiled.size, codeSize, hsz] using hex)
        cases hs.typed
        refine ⟨0, [], _, rfl, ?_, by simp [hap], hfp, rfl, rfl, rfl, rfl, rfl⟩
        simp [Exit.pc, Compiled.size, codeSize, hpc, hsz]
      · cases h
  · cases h

theorem felt252IsZeroImpl_sound {target : Int} {ins : List RefExpr} {c : Compiled}
    (h : felt252IsZeroImpl target ins = some c) : c.Implements felt252IsZero ins := by
  unfold felt252IsZeroImpl at h
  split at h
  · rename_i r
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨cell, hcell, h⟩ := h
    split at h
    · rename_i hvalid
      cases h
      intro mem s u n vals hs hrun hout
      have hsz : Instr.size ⟨.jnz (.imm target) cell, false⟩ = 2 := rfl
      have hin : InRange s.pc (Compiled.size ⟨[⟨.jnz (.imm target) cell, false⟩],
          [⟨.fallthrough, 0, 1, []⟩, ⟨.jump 0 target, 0, 1, [[.deref cell]]⟩], 0, none⟩) s.pc := by
        simp [InRange, Compiled.size, codeSize, hsz]
      have hl := (loaded_cons.mp hs.loaded).1
      obtain ⟨t, m, rfl, hsem, hrest⟩ := hrun.stepAt hin hout hvalid hl
      obtain ⟨x, hx, hz, hnz, hap, hfp⟩ := hsem
      have hap' : t.ap = s.ap := by simpa [incApBy] using hap
      obtain ⟨v, vs', hv, hvs', rfl⟩ := evalRefs_cons.mp hs.inputs
      cases hvs'
      rw [RefExpr.eval_asDeref hcell, hx] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      subst hv
      by_cases hx0 : x = 0
      · have hpc := hz hx0
        have hex : ¬ InRange s.pc 2 t.pc := by simp [InRange, hpc, hsz]
        obtain ⟨rfl, rfl⟩ := hrest.stop (by simpa [Compiled.size, codeSize, hsz] using hex)
        refine ⟨0, [], _, rfl, ?_, by simp [hap'], hfp, rfl, rfl, x, rfl, Or.inl ⟨rfl, hx0, rfl⟩⟩
        simp [Exit.pc, Compiled.size, codeSize, hpc, hsz]
      · obtain ⟨v, hv, hpc⟩ := hnz hx0
        simp only [DerefOrImm.eval, Option.some.injEq] at hv; subst hv
        have hex := hs.exitsOutside ⟨.jump 0 target, 0, 1, [[.deref cell]]⟩ (by simp)
        have htpc : t.pc = Exit.pc s.pc (Compiled.size ⟨[⟨.jnz (.imm target) cell, false⟩],
            [⟨.fallthrough, 0, 1, []⟩, ⟨.jump 0 target, 0, 1, [[.deref cell]]⟩], 0, none⟩)
            (.jump 0 target) := by
          rw [hpc]; simp [Exit.pc]
        obtain ⟨rfl, rfl⟩ := hrest.stop (htpc ▸ hex)
        refine ⟨1, [[x]], _, rfl, htpc, by simp [hap'], hfp, rfl, ?_, x, rfl,
          Or.inr ⟨rfl, hx0, rfl⟩⟩
        rw [evalRefs_congr hap' hfp]
        exact evalRefs_single_deref.mpr ⟨x, hx, rfl⟩
    · cases h
  · cases h

end HairyCairoSpec.Refine
