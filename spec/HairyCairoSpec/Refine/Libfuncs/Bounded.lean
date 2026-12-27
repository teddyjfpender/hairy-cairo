import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Sierra.Libfuncs.Bounded

/-! # `bounded_int_trim_min`, `bounded_int_trim_max`

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/int/bounded.rs`, `build_trim`. For the
trimmed value `t` and the value `[v]`:

```
v = [ap + 0] + t, ap++                // maybe_tempvar diff = v - t (only when t ≠ 0)
jmp rel Target if [ap - 1] != 0       // or `if v != 0` when t = 0
```

Branch 0 (fall through, `diff = 0`) has no output; branch 1 (`Target`) returns the value. The
`ap` change is 1 when `t ≠ 0` and 0 otherwise. No hint: `[ap + 0]` is pinned by the assertion.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The code of `bounded_int_trim_*`; `T` is the target statement's offset. -/
def trimCode (t : Int) (v : CellRef) (T : Int) : List Instr :=
  if t = 0 then [⟨.jnz (.imm T) v, false⟩]
  else [⟨.assertEq v (.binOp .add ⟨.ap, 0⟩ (.imm t)), true⟩, ⟨.jnz (.imm (T - 2)) ⟨.ap, -1⟩, false⟩]

/-- `bounded_int_trim_*` with trimmed value `t`, specialised. -/
def trimImpl (t : Int) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rv] => do
    let v ← rv.asDeref
    let code := trimCode t v T
    if code.all Instr.valid then
      if t = 0 then
        some ⟨code, [⟨.fallthrough, 0, 1, []⟩, ⟨.jump 0 T, 0, 1, [[.deref v]]⟩], 0, none⟩
      else
        some ⟨code, [⟨.fallthrough, 1, 2, []⟩, ⟨.jump 2 (T - 2), 1, 2, [[.deref (v.shift 1)]]⟩],
          0, none⟩
    else none
  | _ => none

theorem trimImpl_sound {t T : Int} {ins : List RefExpr} {c : Compiled}
    (h : trimImpl t T ins = some c) : c.Implements (boundedTrim t) ins := by
  unfold_impl trimImpl at h with ⟨v, hv, valid, h⟩
  split at h <;> cases h <;> rename_i ht
  all_goals
    refine Follow.implements (sem := fun _ => _) valid fun mem s vs e => ?_
    obtain ⟨x, _, hx, done, rfl⟩ := inputCell hv e.inputs
    cases done
  · subst ht
    refine .firstLeave (fun zero => .fall ?_) (fun y read nz => ?_)
    · exact Compiled.leaves 0 (outs := []) rfl rfl
        ⟨_, rfl, x, rfl, Or.inl ⟨rfl, Option.some.inj (hx.symm.trans zero), rfl⟩⟩
    · cases hx.symm.trans read
      exact Compiled.leaves_unmoved 1 (outs := [[.deref v]]) rfl rfl
        ⟨_, evalRefs_single_deref.mpr ⟨x, hx, rfl⟩, x, rfl, Or.inr ⟨rfl, nz, rfl⟩⟩
  · simp only [trimCode, ht, ite_false]
    refine .first (diff (tmp 0) v (.imm t)) fun sub => ?_
    have hd := read_diff sub hx rfl
    refine .forkLeave (a := tmp 0) (fun zero => .fall ?_) (fun y read nz => ?_)
    · exact Compiled.leaves 0 (outs := []) rfl rfl
        ⟨_, rfl, x, rfl, Or.inl ⟨rfl, by have := hd.symm.trans zero; grind, rfl⟩⟩
    · exact Compiled.leaves 1 (outs := [[.deref v]]) rfl rfl
        ⟨_, evalRefs_single_deref.mpr ⟨x, hx, rfl⟩, x, rfl,
          Or.inr ⟨rfl, by have := hd.symm.trans read; grind, rfl⟩⟩

end HairyCairoSpec.Refine
