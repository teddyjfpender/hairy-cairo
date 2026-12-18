import HairyCairoSpec.Refine.Libfuncs.Uint
import HairyCairoSpec.Refine.Libfuncs.Box
import HairyCairoSpec.Sierra.Libfuncs.Array

/-! # Reading arrays: `array_pop_front`, `array_snapshot_pop_front`, `array_len`

Upstream: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/array.rs`.

`build_pop_front` (both forms), with the array `[start], [end]` as cells and `T` of `n` cells:

```
tempvar is_non_empty = arr_end - arr_start;      // [end] = [ap + 0] + [start], ap++
jump NonEmpty if is_non_empty != 0;              // jmp rel 4 if [ap - 1] != 0
jump Failure;                                    // jmp rel (T - j)
NonEmpty:
```

with outputs `[start] + n, [end]` and `[start]` (the box) on `NonEmpty`, and `[start], [end]` (the
snapshot form) or nothing (the consuming form) on `Failure`. It is `build_cell_eq`'s code
(`eqCode`) with `end` and `start` as the operands.

`build_array_len` for `T` of one cell: no code, the output `[end] - [start]`.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The two cells of an array reference `[start], [end]`. -/
def RefExpr.asArray : RefExpr → Option (CellRef × CellRef)
  | [.deref a, .deref b] => some (a, b)
  | _ => none

theorem RefExpr.eval_asArray {mem : Memory} {s : Registers} {r : RefExpr} {ca cb : CellRef}
    {v : Value} (h : r.asArray = some (ca, cb)) (hv : r.eval mem s = some v) :
    ∃ x y, ca.read mem s = some x ∧ cb.read mem s = some y ∧ v = [x, y] := by
  unfold RefExpr.asArray at h
  split at h <;> cases h
  simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval] at hv
  cases hx : ca.read mem s <;> cases hy : cb.read mem s <;> simp [hx, hy] at hv
  exact ⟨_, _, rfl, rfl, hv.symm⟩

/-- `array_pop_front<T>`, `array_snapshot_pop_front<T>`, `array_pop_front_consume<T>` (`consume`) for
`T` of `n` cells, specialised. -/
def arrayPopFrontImpl (n : Nat) (consume : Bool) (T : Int) (ins : List RefExpr) :
    Option Compiled :=
  match ins with
  | [r] => do
    let (sc, ec) ← r.asArray
    let j := Instr.size ⟨.assertEq ec (.binOp .add ⟨.ap, 0⟩ (.deref sc)), true⟩ + 2
    let code := eqCode ec (.deref sc) T
    if code.all Instr.valid then
      some ⟨code,
        [⟨.fallthrough, 1, 2, [[.binOp .add (sc.shift 1) (.imm n), .deref (ec.shift 1)],
          [.deref (sc.shift 1)]]⟩,
         ⟨.jump j (T - j), 1, 3,
          if consume then [] else [[.deref (sc.shift 1), .deref (ec.shift 1)]]⟩], 0, none⟩
    else none
  | _ => none

theorem arrayPopFrontImpl_sound {n : Nat} {consume : Bool} {T : Int} {ins : List RefExpr}
    {c : Compiled} (h : arrayPopFrontImpl n consume T ins = some c) :
    c.Implements (arrayPopFront n consume) ins := by
  unfold arrayPopFrontImpl at h
  split at h
  case h_2 => cases h
  rename_i r
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨sc, ec⟩, hr, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hvalid
  cases h
  intro mem s u n' vals hs hrun hout
  obtain ⟨varr, vs₁, hvarr, hvs₁, rfl⟩ := evalRefs_cons.mp hs.inputs
  cases hvs₁
  obtain ⟨y, x, hy, hx, rfl⟩ := RefExpr.eval_asArray hr hvarr
  generalize hi₀ : (⟨.assertEq ec (.binOp .add ⟨.ap, 0⟩ (.deref sc)), true⟩ : Instr) = i₀ at *
  have hm₁ := Instr.size_pos i₀
  have hm₂ := Instr.size_le i₀
  have hsz : ∀ brs r, Compiled.size ⟨eqCode ec (.deref sc) T, brs, 0, r⟩ = i₀.size + 4 := by
    intro _ _; simp [Compiled.size, eqCode, codeSize, hi₀]; rfl
  simp only [hsz] at hrun hout ⊢
  have hl := hs.loaded
  simp only [eqCode, hi₀] at hvalid hl
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hvalid
  obtain ⟨v₀, v₁, v₂⟩ := hvalid
  obtain ⟨l₀, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₁, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₂, -⟩ := loaded_cons.mp hl
  have sz₁ : Instr.size ⟨.jnz (.imm 4) ⟨.ap, -1⟩, false⟩ = 2 := rfl
  rw [sz₁] at l₂
  have hpc := hs.pcBound
  have hap := hs.apBound
  -- Step 0: [end] = [ap + 0] + [start], ap++.
  obtain ⟨t₁, n₁, rfl, hsem, hrun⟩ := hrun.stepAt ⟨Nat.le_refl _, by omega⟩ hout v₀ l₀
  subst hi₀
  obtain ⟨⟨x', hx', hd⟩, pc₁, ap₁, fp₁⟩ := hsem
  rw [hx] at hx'
  cases hx'
  simp only [ResOperand.eval, CellRef.read_ap0, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, DerefOrImm.eval] at hd
  obtain ⟨d, hdm, y', hy', hd⟩ := hd
  rw [hy] at hy'
  cases hy'
  simp only [Operation.apply] at hd
  simp [incApBy] at ap₁
  -- Step 1: jmp rel 4 if [ap - 1] != 0.
  obtain ⟨t₂, n₂, rfl, ⟨f, hf, hf0, hf1, ap₂, fp₂⟩, hrun⟩ :=
    hrun.stepAt ⟨by omega, by omega⟩ hout v₁ (pc₁ ▸ l₁)
  rw [read_ap mem t₁ (-1) (by omega)] at hf
  have e₁ : ((t₁.ap : Int) + -1).toNat = s.ap := by omega
  rw [e₁, hdm] at hf
  cases hf
  simp [incApBy] at ap₂
  by_cases hf₀ : d = 0
  · -- Empty.
    have pc₂ := hf0 hf₀
    rw [sz₁] at pc₂
    obtain ⟨t₃, n₃, rfl, ⟨jv, hjv, pc₃, ap₃, fp₃⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₂ (by rw [pc₂, pc₁]; exact l₂)
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv
    subst hjv
    simp [incApBy] at ap₃
    generalize hm : Instr.size ⟨.assertEq ec (.binOp .add ⟨.ap, 0⟩ (.deref sc)), true⟩ = m at *
    have htpc : t₃.pc = Exit.pc s.pc (m + 4) (.jump (m + 2) (T - (m + 2))) := by
      rw [pc₃, pc₂, pc₁]; simp only [jumpTarget, Exit.pc, ite_true, Nat.add_assoc]
    have hex := hs.exitsOutside ⟨.jump (m + 2) (T - (m + 2)), 1, 3,
      if consume then [] else [[.deref (sc.shift 1), .deref (ec.shift 1)]]⟩ (by simp)
    rw [hsz] at hex
    obtain ⟨rfl, rfl⟩ := hrun.stop (htpc ▸ hex)
    have hA : u.ap = s.ap + 1 := by omega
    have hF : u.fp = s.fp := by rw [fp₃, fp₂, fp₁]
    have hxy : x = y := (diff_zero_iff hd).mp hf₀
    refine ⟨1, if consume then [] else [[y, x]], _, rfl, htpc, by dsimp only; omega, hF, rfl,
      ?_, y, x, rfl, Or.inr ⟨rfl, hxy.symm, rfl⟩⟩
    cases consume
    · simp [evalRefs, RefExpr.eval, CellExpr.eval, CellRef.read_shift hA hF, hx, hy]
    · rfl
  · -- Not empty.
    obtain ⟨jv, hjv, pc₂⟩ := hf1 hf₀
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv
    subst hjv
    rw [relJump_small (by omega) (by decide) (by decide)] at pc₂
    have htpc : t₂.pc = Exit.pc s.pc
        (Instr.size ⟨.assertEq ec (.binOp .add ⟨.ap, 0⟩ (.deref sc)), true⟩ + 4) .fallthrough := by
      simp only [Exit.pc]; rw [pc₂, pc₁]; simp; omega
    have hex : ¬ InRange s.pc
        (Instr.size ⟨.assertEq ec (.binOp .add ⟨.ap, 0⟩ (.deref sc)), true⟩ + 4) t₂.pc := by
      rw [htpc]; simp only [InRange, Exit.pc]; omega
    obtain ⟨rfl, rfl⟩ := hrun.stop hex
    have hA : u.ap = s.ap + 1 := by omega
    have hF : u.fp = s.fp := by rw [fp₂, fp₁]
    have hxy : y ≠ x := fun he => hf₀ ((diff_zero_iff hd).mpr he.symm)
    refine ⟨0, [[y + Felt.ofNat' n, x], [y]], _, rfl, htpc, by dsimp only; omega, hF, rfl, ?_,
      y, x, rfl, Or.inl ⟨rfl, hxy, rfl⟩⟩
    simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, CellRef.read_shift hA hF, hx,
      hy, Felt.ofInt_natCast]

/-- `array_len<T>` for `T` of one cell, specialised: no code, the output `[end] - [start]`. -/
def arrayLenImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let (sc, ec) ← r.asArray
    some ⟨[], [⟨.fallthrough, 0, 0, [[.binOp .sub ec (.deref sc)]]⟩], 0, none⟩
  | _ => none

theorem arrayLenImpl_sound {ins : List RefExpr} {c : Compiled} (h : arrayLenImpl ins = some c) :
    c.Implements arrayLen ins := by
  unfold arrayLenImpl at h
  split at h
  case h_2 => cases h
  rename_i r
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨⟨sc, ec⟩, hr, rfl⟩ := h
  apply implements_of_noCode
  intro mem s vals hins _
  obtain ⟨v, vs, hv, hvs, rfl⟩ := evalRefs_cons.mp hins
  cases hvs
  obtain ⟨y, x, hy, hx, rfl⟩ := RefExpr.eval_asArray hr hv
  exact ⟨[[x - y]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hx, hy],
    rfl, y, x, rfl, rfl⟩

end HairyCairoSpec.Refine
