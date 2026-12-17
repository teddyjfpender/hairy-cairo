import HairyCairoSpec.Refine.Exec
import HairyCairoSpec.Sierra.Libfuncs.Array

/-! # `array_new`

Upstream: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/array.rs`, `build_array_new`:

```
%{ memory[ap + 0] = segments.add() %}
ap += 1
```

with the output reference `[ap - 1], [ap - 1]`. The hint writes the new segment's start into the
cell the code reserves; the proof treats it as an arbitrary value (every memory is quantified),
and the relation allows any pointer, so nothing about the hint is trusted.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- `ap += 1`. -/
def arrayNewInstr : Instr := ⟨.addAp (.imm 1), false⟩

/-- `array_new<T>`: no inputs; the empty array at the reserved cell. -/
def arrayNewImpl (ins : List RefExpr) : Option Compiled :=
  if ins = [] then
    some ⟨[arrayNewInstr], [⟨.fallthrough, 1, 1, [[.deref ⟨.ap, -1⟩, .deref ⟨.ap, -1⟩]]⟩], 0, none⟩
  else none

theorem arrayNewImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : arrayNewImpl ins = some c) : c.Implements arrayNew ins := by
  unfold arrayNewImpl at h
  split at h
  · rename_i hins; subst hins; cases h
    intro mem s u n vals hs hrun hout
    have hsz : Instr.size arrayNewInstr = 2 := rfl
    have hin : InRange s.pc (Compiled.size ⟨[arrayNewInstr],
        [⟨.fallthrough, 1, 1, [[.deref ⟨.ap, -1⟩, .deref ⟨.ap, -1⟩]]⟩], 0, none⟩) s.pc := by
      simp [InRange, Compiled.size, codeSize, hsz]
    have hl := (loaded_cons.mp hs.loaded).1
    have hv : Instr.valid arrayNewInstr = true := by
      simp [arrayNewInstr, Instr.valid, Instr.rawOffsets, ResOperand.desc, offsetOk]
    obtain ⟨t, m, rfl, hsem, hrest⟩ := hrun.stepAt hin hout hv hl
    obtain ⟨v, hv, hpc, hap, hfp⟩ := hsem
    simp only [ResOperand.eval, Option.some.injEq] at hv; subst hv
    rw [apAdd_small (by have := hs.apBound; omega) (by omega) (by omega)] at hap
    have hex : ¬ InRange s.pc 2 t.pc := by simp [InRange, hpc, hsz]
    obtain ⟨rfl, rfl⟩ := hrest.stop (by simpa [Compiled.size, codeSize, hsz] using hex)
    have hvals : vals = [] := by have := hs.inputs; cases this; rfl
    subst hvals
    -- The reserved cell holds some value (memory is total).
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hs.total s.ap)
    have hread : CellRef.read mem u ⟨.ap, -1⟩ = some x := by
      simp only [CellRef.read, CellRef.addr, Registers.base]
      rw [addr_eq (by omega)]
      have e : ((u.ap : Int) + -1).toNat = s.ap := by simp at hap; omega
      rw [e]; simpa using hx
    refine ⟨0, [[x, x]], _, rfl, ?_, by simp [hap], hfp, rfl, ?_, ⟨rfl, rfl, x, rfl⟩⟩
    · simp [Exit.pc, Compiled.size, codeSize, hpc, hsz]
    · simp [evalRefs, RefExpr.eval, CellExpr.eval, hread]
  · cases h

end HairyCairoSpec.Refine
