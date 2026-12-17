import HairyCairoSpec.Refine.Exec
import HairyCairoSpec.Sierra.Libfuncs.Uint

/-! # Unsigned integer arithmetic and comparison

Upstream: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/int/unsigned128.rs`
(`build_u128_overflowing_add`), `int/unsigned.rs` (`build_small_uint_overflowing_add`),
`int/mod.rs` (`SmallDiffHelper`, `build_small_diff`) and `misc.rs` (`build_cell_eq`).
Each template reproduces upstream's `CasmBuilder` output instruction for instruction; the
offsets of `ap`-based arguments are shifted by the `ap` change at each instruction.
`T` is the offset from the statement start to the target statement start.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-! ## `u128_overflowing_add` -/

/-- Upstream `build_u128_overflowing_add`:
```
[ap + 1] = a + b, ap++
%{ memory[ap - 1] = memory[ap + 0] < 2**128 %}
jmp rel 7 if [ap - 1] != 0, ap++          // NoOverflow
[ap - 1] = [ap + 0] + 2**128, ap++        // wrapping = a + b - 2**128
[ap - 1] = [[rc] + k]                     // range-check wrapping
jmp rel (T - 6)                           // Target
[ap - 1] = [[rc] + k]                     // NoOverflow: range-check a + b
``` -/
def u128AddCode (rc : CellRef) (k : Nat) (a b : CellRef) (T : Int) : List Instr :=
  [⟨.assertEq ⟨.ap, 1⟩ (.binOp .add a (.deref b)), true⟩,
   ⟨.jnz (.imm 7) ⟨.ap, -1⟩, true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 0⟩ (.imm (2 ^ 128))), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 3) k), false⟩,
   ⟨.jump (.imm (T - 6)) true, false⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 2) k), false⟩]

/-- `u128_overflowing_add`, specialised. -/
def u128OverflowingAddImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rrc, ra, rb] => do
    let (rc, k) ← rrc.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let code := u128AddCode rc k a b T
    if code.all Instr.valid then
      some ⟨code,
        [⟨.fallthrough, 2, 3, [[.binOp .add (rc.shift 2) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩,
         ⟨.jump 6 (T - 6), 3, 5, [[.binOp .add (rc.shift 3) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩],
        1, some (rc, k)⟩
    else none
  | _ => none

theorem relJump_seven {pc : Nat} (h : pc < 2 ^ 65) : (pc + (Felt.ofInt 7).val) % PRIME = pc + 7 :=
  relJump_small h (by decide) (by decide)

theorem val_two128 : (Felt.ofInt (2 ^ 128)).val = 2 ^ 128 := by decide

theorem u128OverflowingAddImpl_sound {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : u128OverflowingAddImpl T ins = some c) :
    c.Implements (uintOverflowingAdd (2 ^ 128)) ins := by
  unfold u128OverflowingAddImpl at h
  split at h
  case h_2 => cases h
  rename_i rrc ra rb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, a, ha, b, hb, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hvalid
  cases h
  dsimp only at hvalid ⊢
  intro mem s u n vals hs hrun hout
  -- The inputs.
  obtain ⟨vrc, vs₁, hvrc, hvs₁, rfl⟩ := evalRefs_cons.mp hs.inputs
  obtain ⟨va, vs₂, hva, hvs₂, rfl⟩ := evalRefs_cons.mp hvs₁
  obtain ⟨vb, vs₃, hvb, hvs₃, rfl⟩ := evalRefs_cons.mp hvs₂
  cases hvs₃
  simp only [List.reverse_nil] at hs
  rw [RefExpr.eval_asDeref ha] at hva
  rw [RefExpr.eval_asDeref hb] at hvb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hva
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hvb
  obtain ⟨p, hp, rfl⟩ := RefExpr.eval_asBuffer hrc hvrc
  obtain ⟨_, _, _, hpre, hxlt, hylt⟩ := hs.typed
  simp only [List.cons.injEq, and_true] at hpre
  obtain ⟨-, rfl, rfl⟩ := hpre
  have hrcv := hs.rc rc k rfl p hp
  -- The code.
  have hsz : ∀ brs r, Compiled.size ⟨u128AddCode rc k a b T, brs, 1, r⟩ = 9 := fun _ _ => rfl
  simp only [hsz] at hrun hout ⊢
  have hl := hs.loaded
  simp only [u128AddCode] at hvalid hl
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hvalid
  obtain ⟨v₀, v₁, v₂, v₃, v₄, v₅⟩ := hvalid
  have sz₀ : Instr.size ⟨.assertEq ⟨.ap, 1⟩ (.binOp .add a (.deref b)), true⟩ = 1 := rfl
  have sz₁ : Instr.size ⟨.jnz (.imm 7) ⟨.ap, -1⟩, true⟩ = 2 := rfl
  have sz₂ : Instr.size ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 0⟩ (.imm (2 ^ 128))), true⟩ = 2 :=
    rfl
  have sz₃ : Instr.size ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 3) k), false⟩ = 1 := rfl
  have sz₄ : Instr.size ⟨.jump (.imm (T - 6)) true, false⟩ = 2 := rfl
  have sz₅ : Instr.size ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 2) k), false⟩ = 1 := rfl
  obtain ⟨l₀, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₁, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₂, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₃, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₄, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₅, -⟩ := loaded_cons.mp hl
  rw [sz₀] at l₁ l₂ l₃ l₄ l₅
  rw [sz₁] at l₂ l₃ l₄ l₅
  rw [sz₂] at l₃ l₄ l₅
  rw [sz₃] at l₄ l₅
  rw [sz₄] at l₅
  have hpc := hs.pcBound
  have hap := hs.apBound
  -- Step 0: [ap + 1] = a + b, ap++.
  obtain ⟨t₁, n₁, rfl, ⟨⟨z, hz, hzab⟩, pc₁, ap₁, fp₁⟩, hrun⟩ :=
    hrun.stepAt ⟨Nat.le_refl _, by omega⟩ hout v₀ l₀
  simp only [ResOperand.eval, DerefOrImm.eval, hx, hy, Option.bind_some, Option.map_some,
    Option.some.injEq, Operation.apply] at hzab
  subst hzab
  rw [read_ap mem s 1 (by omega)] at hz
  have e₀ : ((s.ap : Int) + 1).toNat = s.ap + 1 := by omega
  rw [e₀] at hz
  rw [sz₀] at pc₁
  simp [incApBy] at ap₁
  -- Step 1: jmp rel 7 if [ap - 1] != 0, ap++.
  obtain ⟨t₂, n₂, rfl, ⟨f, -, hf0, hf1, ap₂, fp₂⟩, hrun⟩ :=
    hrun.stepAt ⟨by omega, by omega⟩ hout v₁ (pc₁ ▸ l₁)
  simp [incApBy] at ap₂
  rw [sz₁] at hf0
  by_cases hf₀ : f = 0
  · -- Overflow.
    have pc₂ := hf0 hf₀
    -- Step 2: [ap - 1] = [ap + 0] + 2**128, ap++.
    obtain ⟨t₃, n₃, rfl, ⟨⟨z', hz', hw⟩, pc₃, ap₃, fp₃⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₂ (by rw [pc₂, pc₁]; exact l₂)
    rw [read_ap mem t₂ (-1) (by omega)] at hz'
    have e₁ : ((t₂.ap : Int) + -1).toNat = s.ap + 1 := by omega
    rw [e₁, hz] at hz'
    cases hz'
    simp only [ResOperand.eval, DerefOrImm.eval, CellRef.read_ap0, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Option.some.injEq] at hw
    obtain ⟨w, hwm, _, rfl, hw⟩ := hw
    simp only [Operation.apply] at hw
    rw [sz₂] at pc₃
    simp [incApBy] at ap₃
    -- Step 3: [ap - 1] = [[rc] + k].
    obtain ⟨t₄, n₄, rfl, ⟨⟨w', hw', hrw⟩, pc₄, ap₄, fp₄⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₃ (by rw [pc₃, pc₂, pc₁]; exact l₃)
    rw [read_ap mem t₃ (-1) (by omega)] at hw'
    have e₂ : ((t₃.ap : Int) + -1).toNat = t₂.ap := by omega
    rw [e₂, hwm] at hw'
    cases hw'
    simp only [ResOperand.eval] at hrw
    rw [CellRef.read_shift (s := s) (by omega) (by omega), hp] at hrw
    simp only [Option.bind_some] at hrw
    rw [addr_eq (by omega)] at hrw
    have e₃ : ((p.val : Int) + (k : Int)).toNat = p.val + k := by omega
    rw [e₃] at hrw
    have hwlt : w.val < 2 ^ 128 := hrcv k (by dsimp only; omega) w (by simpa using hrw)
    rw [sz₃] at pc₄
    simp [incApBy] at ap₄
    -- Step 4: jmp rel (T - 6).
    obtain ⟨t₅, n₅, rfl, ⟨jv, hjv, pc₅, ap₅, fp₅⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₄ (by rw [pc₄, pc₃, pc₂, pc₁]; exact l₄)
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv
    subst hjv
    simp [incApBy] at ap₅
    have htpc : t₅.pc = Exit.pc s.pc 9 (.jump 6 (T - 6)) := by
      rw [pc₅, pc₄, pc₃, pc₂, pc₁]; simp only [jumpTarget, Exit.pc, ite_true]
    have hex := hs.exitsOutside ⟨.jump 6 (T - 6), 3, 5,
      [[.binOp .add (rc.shift 3) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩ (by simp)
    simp only [hsz] at hex
    obtain ⟨rfl, rfl⟩ := hrun.stop (htpc ▸ hex)
    -- Arithmetic: a + b = w + 2**128 with w < 2**128.
    have hsum : (x + y).val = x.val + y.val := Felt.val_add_of_lt (by have := two_pow_251_lt_PRIME; omega)
    have hw2 : (w + Felt.ofInt (2 ^ 128)).val = w.val + 2 ^ 128 := by
      rw [Felt.val_add_of_lt (by rw [val_two128]; have := two_pow_251_lt_PRIME; omega), val_two128]
    rw [hw, hsum] at hw2
    refine ⟨1, [[p + Felt.ofInt k + 1], [w]], _, rfl, htpc, ?_, ?_, rfl, ?_,
      p + Felt.ofInt k, x, y, w, rfl, rfl, Or.inr ⟨rfl, by omega, by omega⟩⟩
    · dsimp only; omega
    · rw [fp₅, fp₄, fp₃, fp₂, fp₁]
    · have hread : (rc.shift 3).read mem u = some p := by
        rw [CellRef.read_shift (s := s) (by omega) (by rw [fp₅, fp₄, fp₃, fp₂, fp₁]), hp]
      have e₄ : ((u.ap : Int) + -1).toNat = t₂.ap := by omega
      have hreadw : CellRef.read mem u ⟨.ap, -1⟩ = some w := by
        rw [read_ap mem u (-1) (by omega), e₄, hwm]
      simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hread, hreadw,
        Felt.ofInt_succ, Felt.add_assoc']
  · -- No overflow.
    obtain ⟨jv, hjv, pc₂⟩ := hf1 hf₀
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv
    subst hjv
    have hpc₁ : t₁.pc < 2 ^ 65 := by omega
    rw [relJump_seven hpc₁] at pc₂
    -- Step 5: [ap - 1] = [[rc] + k].
    obtain ⟨t₃, n₃, rfl, ⟨⟨z', hz', hrz⟩, pc₃, ap₃, fp₃⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₅
        (by rw [pc₂, pc₁, show s.pc + 1 + 7 = s.pc + 1 + 2 + 2 + 1 + 2 by omega]; exact l₅)
    rw [read_ap mem t₂ (-1) (by omega)] at hz'
    have e₁ : ((t₂.ap : Int) + -1).toNat = s.ap + 1 := by omega
    rw [e₁, hz] at hz'
    cases hz'
    simp only [ResOperand.eval] at hrz
    rw [CellRef.read_shift (s := s) (by omega) (by omega), hp] at hrz
    simp only [Option.bind_some] at hrz
    rw [addr_eq (by omega)] at hrz
    have e₃ : ((p.val : Int) + (k : Int)).toNat = p.val + k := by omega
    rw [e₃] at hrz
    have hzlt : (x + y).val < 2 ^ 128 := hrcv k (by dsimp only; omega) _ (by simpa using hrz)
    rw [sz₅] at pc₃
    simp [incApBy] at ap₃
    have htpc : t₃.pc = Exit.pc s.pc 9 .fallthrough := by simp only [Exit.pc]; omega
    have hex : ¬ InRange s.pc 9 t₃.pc := by simp only [InRange]; omega
    obtain ⟨rfl, rfl⟩ := hrun.stop hex
    have hsum : (x + y).val = x.val + y.val := Felt.val_add_of_lt (by have := two_pow_251_lt_PRIME; omega)
    refine ⟨0, [[p + Felt.ofInt k + 1], [x + y]], _, rfl, htpc, ?_, ?_, rfl, ?_,
      p + Felt.ofInt k, x, y, x + y, rfl, rfl, Or.inl ⟨rfl, by omega, hsum⟩⟩
    · dsimp only; omega
    · rw [fp₃, fp₂, fp₁]
    · have hread : (rc.shift 2).read mem u = some p := by
        rw [CellRef.read_shift (s := s) (by omega) (by rw [fp₃, fp₂, fp₁]), hp]
      have e₄ : ((u.ap : Int) + -1).toNat = s.ap + 1 := by omega
      have hreadz : CellRef.read mem u ⟨.ap, -1⟩ = some (x + y) := by
        rw [read_ap mem u (-1) (by omega), e₄, hz]
      simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hread, hreadz,
        Felt.ofInt_succ, Felt.add_assoc']

end HairyCairoSpec.Refine
