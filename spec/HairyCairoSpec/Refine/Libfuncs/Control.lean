import HairyCairoSpec.Refine.Equations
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
  split at h <;> cases h
  rename_i none; subst none
  refine Follow.implements (sem := fun _ => _) rfl fun mem s vs e => .leave ?_
  cases e.inputs
  exact Compiled.leaves 0 (outs := []) rfl rfl ⟨[], rfl, rfl, rfl, rfl⟩

theorem branchAlignImpl_sound {k : Nat} {ins : List RefExpr} {c : Compiled}
    (h : branchAlignImpl k ins = some c) : c.Implements nothing ins := by
  unfold branchAlignImpl at h
  split at h
  case isFalse => cases h
  rename_i none; subst none
  repeat' split at h
  all_goals cases h
  · apply implements_of_noCode
    intro mem s vals _ hpre; cases hpre
    exact ⟨[], rfl, rfl, rfl, rfl⟩
  · refine Follow.implements (sem := fun _ => _) rfl fun mem s vs e => .reserve (by omega) (.fall ?_)
    cases e.inputs
    exact Compiled.leaves 0 (outs := []) (by rw [Nat.zero_add]; rfl) rfl ⟨[], rfl, rfl, rfl, rfl⟩

theorem felt252IsZeroImpl_sound {target : Int} {ins : List RefExpr} {c : Compiled}
    (h : felt252IsZeroImpl target ins = some c) : c.Implements felt252IsZero ins := by
  unfold_impl felt252IsZeroImpl at h with ⟨a, ha, valid, rfl⟩
  refine Follow.implements (sem := fun _ => _) (by simpa using valid) fun mem s vs e => ?_
  obtain ⟨x, _, hx, done, rfl⟩ := inputCell ha e.inputs
  cases done
  refine .firstLeave (fun zero => .fall ?_) (fun y read nz => ?_)
  · cases hx.symm.trans zero
    exact Compiled.leaves 0 (outs := []) rfl rfl ⟨_, rfl, _, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · cases hx.symm.trans read
    exact Compiled.leaves_unmoved 1 (outs := [[.deref a]]) rfl rfl
      ⟨_, evalRefs_single_deref.mpr ⟨x, hx, rfl⟩, x, rfl, Or.inr ⟨rfl, nz, rfl⟩⟩

end HairyCairoSpec.Refine
