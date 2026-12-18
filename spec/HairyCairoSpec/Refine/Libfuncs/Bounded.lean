import HairyCairoSpec.Refine.Block
import HairyCairoSpec.Sierra.Libfuncs.Bounded

/-! # `bounded_int_trim_min`, `bounded_int_trim_max`

Upstream: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/int/bounded.rs`, `build_trim`. For the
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

theorem Felt.eq_of_add_eq_add {d t : Felt} (h : d + t = t) : d = 0 := by
  apply Fin.ext
  have h' := congrArg Fin.val h
  rw [Felt.val_add] at h'
  have h1 := d.isLt; have h2 := t.isLt
  show d.val = 0
  generalize d.val = a at *
  generalize t.val = b at *
  rw [PRIME_eq] at h' h1 h2
  omega

theorem trimImpl_sound {t T : Int} {ins : List RefExpr} {c : Compiled}
    (h : trimImpl t T ins = some c) : c.Implements (boundedTrim t) ins := by
  unfold trimImpl at h
  split at h
  case h_2 => cases h
  rename_i rv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hvalid
  intro mem s u n vals hs hrun hout
  have hpc := hs.pcBound
  split at h
  · -- t = 0: a single `jnz`.
    rename_i ht
    cases h
    subst ht
    obtain ⟨vv, vs, hvv, hvs, rfl⟩ := evalRefs_cons.mp hs.inputs
    cases hvs
    rw [RefExpr.eval_asDeref hv] at hvv
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hvv
    have hcode : trimCode 0 v T = [⟨.jnz (.imm T) v, false⟩] := by simp [trimCode]
    have hsz : ∀ brs w r, Compiled.size ⟨trimCode 0 v T, brs, w, r⟩ = 2 := by
      intro _ _ _; rw [Compiled.size, hcode]; rfl
    simp only [hsz] at hrun hout ⊢
    have hl := hs.loaded
    rw [hcode] at hl hvalid
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hvalid
    obtain ⟨l₀, -⟩ := loaded_cons.mp hl
    obtain ⟨t₁, n₁, rfl, ⟨f, hf, hf0, hf1, ap₁, fp₁⟩, hrun⟩ :=
      hrun.stepAt ⟨Nat.le_refl _, by omega⟩ hout hvalid l₀
    rw [hx] at hf; cases hf
    simp only [incApBy, Bool.false_eq_true, ite_false, Nat.add_zero] at ap₁
    have szJ : Instr.size ⟨.jnz (.imm T) v, false⟩ = 2 := rfl
    rw [szJ] at hf0
    by_cases hx0 : x = 0
    · have pc₁ := hf0 hx0
      have hex : ¬ InRange s.pc 2 t₁.pc := by rw [pc₁]; simp only [InRange]; omega
      obtain ⟨rfl, rfl⟩ := hrun.stop hex
      refine ⟨0, [], _, rfl, by rw [pc₁]; rfl, by rw [ap₁]; rfl, fp₁, rfl, rfl, x, rfl,
        Or.inl ⟨rfl, ?_, rfl⟩⟩
      rw [hx0]; decide
    · obtain ⟨jv, hjv, pc₁⟩ := hf1 hx0
      simp only [DerefOrImm.eval, Option.some.injEq] at hjv
      subst hjv
      have htpc : t₁.pc = Exit.pc s.pc 2 (.jump 0 T) := by
        rw [pc₁]; simp [Exit.pc]
      have hex := hs.exitsOutside ⟨.jump 0 T, 0, 1, [[.deref v]]⟩ (by simp)
      simp only [hsz] at hex
      obtain ⟨rfl, rfl⟩ := hrun.stop (htpc ▸ hex)
      refine ⟨1, [[x]], _, rfl, htpc, by rw [ap₁]; rfl, fp₁, rfl, ?_, x, rfl,
        Or.inr ⟨rfl, ?_, rfl⟩⟩
      · simp [evalRefs, RefExpr.eval, CellExpr.eval, CellRef.read_congr ap₁ fp₁, hx]
      · intro h0; apply hx0; rw [h0]; decide
  · -- t ≠ 0: the difference, then `jnz`.
    rename_i ht
    cases h
    obtain ⟨vv, vs, hvv, hvs, rfl⟩ := evalRefs_cons.mp hs.inputs
    cases hvs
    rw [RefExpr.eval_asDeref hv] at hvv
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hvv
    have hcode : trimCode t v T = [⟨.assertEq v (.binOp .add ⟨.ap, 0⟩ (.imm t)), true⟩,
        ⟨.jnz (.imm (T - 2)) ⟨.ap, -1⟩, false⟩] := by simp [trimCode, ht]
    have hsz : ∀ brs w r, Compiled.size ⟨trimCode t v T, brs, w, r⟩ = 4 := by
      intro _ _ _; rw [Compiled.size, hcode]; rfl
    simp only [hsz] at hrun hout ⊢
    have hl := hs.loaded
    rw [hcode] at hl hvalid
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hvalid
    obtain ⟨v₀, v₁⟩ := hvalid
    obtain ⟨l₀, hl⟩ := loaded_cons.mp hl
    obtain ⟨l₁, -⟩ := loaded_cons.mp hl
    have sz₀ : Instr.size ⟨.assertEq v (.binOp .add ⟨.ap, 0⟩ (.imm t)), true⟩ = 2 := rfl
    rw [sz₀] at l₁
    obtain ⟨hh, m, rfl, hrunA⟩ := hrun.asserts
      (code := [⟨.assertEq v (.binOp .add ⟨.ap, 0⟩ (.imm t)), true⟩]) (by rfl) (by simpa using v₀)
      (by simpa [wordsOf] using l₀) (fun j hj => by
        have : codeSize [(⟨.assertEq v (.binOp .add ⟨.ap, 0⟩ (.imm t)), true⟩ : Instr)] = 2 := rfl
        rw [this] at hj; exact ⟨by omega, by omega⟩) hout
    simp only [AssertsHold, AssertHolds, and_true] at hh
    obtain ⟨x', hx', hxd⟩ := hh
    rw [hx] at hx'; cases hx'
    simp only [ResOperand.eval, DerefOrImm.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Operation.apply, Option.some.injEq] at hxd
    obtain ⟨d, hd0, _, rfl, hxd⟩ := hxd
    rw [CellRef.read_ap0] at hd0
    have eA : s.afterAsserts [⟨.assertEq v (.binOp .add ⟨.ap, 0⟩ (.imm t)), true⟩] =
        ⟨s.pc + 2, s.ap + 1, s.fp⟩ := by
      simp only [Registers.afterAsserts, Registers.afterAssert, incApBy]; rfl
    rw [eA] at hrunA
    obtain ⟨t₂, n₂, rfl, ⟨f, hf, hf0, hf1, ap₂, fp₂⟩, hrunJ⟩ :=
      hrunA.stepAt ⟨by dsimp only; omega, by dsimp only; omega⟩ hout v₁ l₁
    rw [rdAp mem _ _ _ (-1) s.ap (by omega), hd0] at hf
    cases hf
    simp only [incApBy, Bool.false_eq_true, ite_false, Nat.add_zero] at ap₂ fp₂
    have szJ : Instr.size ⟨.jnz (.imm (T - 2)) ⟨.ap, -1⟩, false⟩ = 2 := rfl
    rw [szJ] at hf0
    have hv1 : (v.shift 1).read mem t₂ = some x := by
      rw [CellRef.read_shift (s := s) (by rw [ap₂]) (by rw [fp₂]), hx]
    by_cases hd : d = 0
    · have pc₂ := hf0 hd
      simp only at pc₂
      have hex : ¬ InRange s.pc 4 t₂.pc := by rw [pc₂]; simp only [InRange]; omega
      obtain ⟨rfl, rfl⟩ := hrunJ.stop hex
      refine ⟨0, [], _, rfl, by rw [pc₂, Exit.pc, hsz], by rw [ap₂], fp₂, rfl, rfl, x, rfl,
        Or.inl ⟨rfl, ?_, rfl⟩⟩
      rw [← hxd, hd]; apply Fin.ext; simp
    · obtain ⟨jv, hjv, pc₂⟩ := hf1 hd
      simp only [DerefOrImm.eval, Option.some.injEq] at hjv
      subst hjv
      have htpc : t₂.pc = Exit.pc s.pc 4 (.jump 2 (T - 2)) := by
        rw [pc₂]; simp [Exit.pc]
      have hex := hs.exitsOutside ⟨.jump 2 (T - 2), 1, 2, [[.deref (v.shift 1)]]⟩ (by simp)
      simp only [hsz] at hex
      obtain ⟨rfl, rfl⟩ := hrunJ.stop (htpc ▸ hex)
      refine ⟨1, [[x]], _, rfl, htpc, by rw [ap₂], fp₂, rfl, ?_, x, rfl, Or.inr ⟨rfl, ?_, rfl⟩⟩
      · simp [evalRefs, RefExpr.eval, CellExpr.eval, hv1]
      · intro h0; apply hd; rw [← hxd] at h0; exact Felt.eq_of_add_eq_add h0

end HairyCairoSpec.Refine
