import HairyCairoSpec.Refine.Libfuncs.Uint
import HairyCairoSpec.Sierra.Libfuncs.Gas

/-! # `withdraw_gas`

Upstream: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/gas.rs` (`build_withdraw_gas`, the
branch without a cost-table fetch). With `k` the statement's constant cost:
```
%{ memory[ap + 0] = k <= memory[gas] %}
jmp rel 7 if [ap + 0] != 0, ap++          // HasEnoughGas
[ap + 0] = [gas] + (2**128 - k), ap++     // gas_diff = gas - k + 2**128
[ap - 1] = [[rc] + off]                   // range-check gas_diff
jmp rel (T - 5)                           // Failure
[gas] = [ap + 0] + k, ap++                // HasEnoughGas: updated = gas - k
[ap - 1] = [[rc] + off]                   // range-check updated
```
(`gas` is shifted by the `ap` change at each instruction.) Branch 0 returns `(rc + 1, updated)`,
branch 1 `(rc + 1, gas)`; both move `ap` by 2. The hint's guess is pinned down by the range
checks: `gas_diff < 2^128` forces `gas < k`, `updated < 2^128` forces `gas ≥ k`. What this proves
about gas is stated in `Sierra/Libfuncs/Gas.lean`.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The code of `withdraw_gas` charging `k`. -/
def withdrawGasCode (k : Nat) (rc : CellRef) (off : Nat) (g : CellRef) (T : Int) : List Instr :=
  [⟨.jnz (.imm 7) ⟨.ap, 0⟩, true⟩,
   ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add (g.shift 1) (.imm (2 ^ 128 - k))), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 2) off), false⟩,
   ⟨.jump (.imm (T - 5)) true, false⟩,
   ⟨.assertEq (g.shift 1) (.binOp .add ⟨.ap, 0⟩ (.imm k)), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 2) off), false⟩]

/-- `withdraw_gas` charging `k < 2^128`, specialised. -/
def withdrawGasImpl (k : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rrc, rg] => do
    let (rc, off) ← rrc.asBuffer
    let g ← rg.asDeref
    let code := withdrawGasCode k rc off g T
    if code.all Instr.valid && k < 2 ^ 128 then
      some ⟨code,
        [⟨.fallthrough, 2, 3, [[.binOp .add (rc.shift 2) (.imm (off + 1))], [.deref ⟨.ap, -1⟩]]⟩,
         ⟨.jump 5 (T - 5), 2, 4, [[.binOp .add (rc.shift 2) (.imm (off + 1))], [.deref (g.shift 2)]]⟩],
        1, some (rc, off)⟩
    else none
  | _ => none

/-- The failure branch: `gas + 2^128 - k < 2^128` means `gas < k`. -/
theorem withdraw_fail {x : Felt} {k : Nat} (hx : x.val < 2 ^ 128) (hk : k < 2 ^ 128)
    (hw : (x + Felt.ofInt (2 ^ 128 - (k : Int))).val < 2 ^ 128) : x.val < k := by
  rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at hw
  have hP := two_pow_251_lt_PRIME
  have e : (2 ^ 128 - (k : Int)).toNat = 2 ^ 128 - k := by omega
  rw [e, Nat.mod_eq_of_lt (by omega)] at hw
  omega

/-- The success branch: `d + k = gas` with `d < 2^128` means `k ≤ gas` and `d = gas - k`. -/
theorem withdraw_ok {x d : Felt} {k : Nat} (hk : k < 2 ^ 128) (hd : d.val < 2 ^ 128)
    (h : x = d + Felt.ofInt (k : Int)) : k ≤ x.val ∧ d.val = x.val - k := by
  have := congrArg Fin.val h
  rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at this
  simp only [Int.toNat_natCast] at this
  have hP := two_pow_251_lt_PRIME
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem withdrawGasImpl_sound {k : Nat} {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : withdrawGasImpl k T ins = some c) : c.Implements (withdrawGas k) ins := by
  unfold withdrawGasImpl at h
  split at h
  case h_2 => cases h
  rename_i rrc rg
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, off⟩, hrc, g, hg, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hvalid, hk⟩ := hvalid
  cases h
  dsimp only at hvalid ⊢
  intro mem s u n vals hs hrun hout
  -- The inputs.
  obtain ⟨vrc, vs₁, hvrc, hvs₁, rfl⟩ := evalRefs_cons.mp hs.inputs
  obtain ⟨vg, vs₂, hvg, hvs₂, rfl⟩ := evalRefs_cons.mp hvs₁
  cases hvs₂
  rw [RefExpr.eval_asDeref hg] at hvg
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hvg
  obtain ⟨p, hp, rfl⟩ := RefExpr.eval_asBuffer hrc hvrc
  obtain ⟨_, _, hpre, hxlt⟩ := hs.typed
  simp only [List.cons.injEq, and_true, List.reverse_nil] at hpre
  obtain ⟨-, rfl⟩ := hpre
  have hrcv : RcValid mem p (off + 1) := hs.rc rc off rfl p hp
  -- The code.
  have hsz : ∀ brs r, Compiled.size ⟨withdrawGasCode k rc off g T, brs, 1, r⟩ = 10 := fun _ _ => rfl
  simp only [hsz] at hrun hout ⊢
  have hl := hs.loaded
  simp only [withdrawGasCode] at hvalid hl
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hvalid
  obtain ⟨v₀, v₁, v₂, v₃, v₄, v₅⟩ := hvalid
  have sz₀ : Instr.size ⟨.jnz (.imm 7) ⟨.ap, 0⟩, true⟩ = 2 := rfl
  have sz₁ : Instr.size ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add (g.shift 1) (.imm (2 ^ 128 - k))), true⟩
    = 2 := rfl
  have sz₂ : Instr.size ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 2) off), false⟩ = 1 := rfl
  have sz₃ : Instr.size ⟨.jump (.imm (T - 5)) true, false⟩ = 2 := rfl
  have sz₄ : Instr.size ⟨.assertEq (g.shift 1) (.binOp .add ⟨.ap, 0⟩ (.imm k)), true⟩ = 2 := rfl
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
  -- Step 0: jmp rel 7 if [ap + 0] != 0, ap++.
  obtain ⟨t₁, n₁, rfl, ⟨f, hf, hf0, hf1, ap₁, fp₁⟩, hrun⟩ :=
    hrun.stepAt ⟨Nat.le_refl _, by omega⟩ hout v₀ l₀
  simp [incApBy] at ap₁
  rw [sz₀] at hf0
  rw [CellRef.read_ap0] at hf
  by_cases hf₀ : f = 0
  · -- Not enough gas.
    have pc₁ := hf0 hf₀
    -- Step 1: [ap + 0] = [gas] + (2**128 - k), ap++.
    obtain ⟨t₂, n₂, rfl, ⟨⟨w, hw0, hw⟩, pc₂, ap₂, fp₂⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₁ (by rw [pc₁]; exact l₁)
    rw [CellRef.read_ap0] at hw0
    simp only [ResOperand.eval, DerefOrImm.eval, Option.bind_eq_some_iff, Option.map_some,
      Option.some.injEq, Operation.apply] at hw
    obtain ⟨x', hx', hw⟩ := hw
    rw [CellRef.read_shift (s := s) (by omega) (by omega), hx] at hx'
    cases hx'
    rw [sz₁] at pc₂
    simp [incApBy] at ap₂
    -- Step 2: [ap - 1] = [[rc] + off].
    obtain ⟨t₃, n₃, rfl, ⟨⟨w', hw', hrw⟩, pc₃, ap₃, fp₃⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₂ (by rw [pc₂, pc₁]; exact l₂)
    rw [read_ap mem t₂ (-1) (by omega)] at hw'
    have e₁ : ((t₂.ap : Int) + -1).toNat = t₁.ap := by omega
    rw [e₁, hw0] at hw'
    cases hw'
    simp only [ResOperand.eval] at hrw
    rw [CellRef.read_shift (s := s) (by omega) (by omega), hp] at hrw
    simp only [Option.bind_some] at hrw
    rw [addr_eq (by omega)] at hrw
    have e₂ : ((p.val : Int) + (off : Int)).toNat = p.val + off := by omega
    rw [e₂] at hrw
    have hwlt : w.val < 2 ^ 128 := hrcv off (by omega) w (by simpa using hrw)
    rw [sz₂] at pc₃
    simp [incApBy] at ap₃
    -- Step 3: jmp rel (T - 5).
    obtain ⟨t₄, n₄, rfl, ⟨jv, hjv, pc₄, ap₄, fp₄⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₃ (by rw [pc₃, pc₂, pc₁]; exact l₃)
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv
    subst hjv
    simp [incApBy] at ap₄
    have htpc : t₄.pc = Exit.pc s.pc 10 (.jump 5 (T - 5)) := by
      rw [pc₄, pc₃, pc₂, pc₁]; simp only [jumpTarget, Exit.pc, ite_true]
    have hex := hs.exitsOutside ⟨.jump 5 (T - 5), 2, 4,
      [[.binOp .add (rc.shift 2) (.imm (off + 1))], [.deref (g.shift 2)]]⟩ (by simp)
    simp only [hsz] at hex
    obtain ⟨rfl, rfl⟩ := hrun.stop (htpc ▸ hex)
    have hlt : x.val < k := withdraw_fail hxlt hk (by rw [hw]; exact hwlt)
    refine ⟨1, [[p + Felt.ofInt off + 1], [x]], _, rfl, htpc, ?_, ?_, rfl, ?_,
      p + Felt.ofInt off, x, x, rfl, rfl, Or.inr ⟨rfl, hlt, rfl⟩⟩
    · dsimp only; omega
    · rw [fp₄, fp₃, fp₂, fp₁]
    · have hread : (rc.shift 2).read mem u = some p := by
        rw [CellRef.read_shift (s := s) (by omega) (by rw [fp₄, fp₃, fp₂, fp₁]), hp]
      have hreadg : (g.shift 2).read mem u = some x := by
        rw [CellRef.read_shift (s := s) (by omega) (by rw [fp₄, fp₃, fp₂, fp₁]), hx]
      simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hread, hreadg,
        Felt.ofInt_succ, Felt.add_assoc']
  · -- Enough gas.
    obtain ⟨jv, hjv, pc₁⟩ := hf1 hf₀
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv
    subst hjv
    rw [relJump_seven (by omega)] at pc₁
    -- Step 4: [gas] = [ap + 0] + k, ap++.
    obtain ⟨t₂, n₂, rfl, ⟨⟨x', hx', hd⟩, pc₂, ap₂, fp₂⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₄
        (by rw [pc₁, show s.pc + 7 = s.pc + 2 + 2 + 1 + 2 by omega]; exact l₄)
    rw [CellRef.read_shift (s := s) (by omega) (by omega), hx] at hx'
    cases hx'
    simp only [ResOperand.eval, DerefOrImm.eval, Option.bind_eq_some_iff, Option.map_some,
      Option.some.injEq, Operation.apply, CellRef.read_ap0] at hd
    obtain ⟨d, hd0, hd⟩ := hd
    rw [sz₄] at pc₂
    simp [incApBy] at ap₂
    -- Step 5: [ap - 1] = [[rc] + off].
    obtain ⟨t₃, n₃, rfl, ⟨⟨z, hz, hrz⟩, pc₃, ap₃, fp₃⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₅
        (by rw [pc₂, pc₁, show s.pc + 7 + 2 = s.pc + 2 + 2 + 1 + 2 + 2 by omega]; exact l₅)
    rw [read_ap mem t₂ (-1) (by omega)] at hz
    have e₁ : ((t₂.ap : Int) + -1).toNat = t₁.ap := by omega
    rw [e₁, hd0] at hz
    cases hz
    simp only [ResOperand.eval] at hrz
    rw [CellRef.read_shift (s := s) (by omega) (by omega), hp] at hrz
    simp only [Option.bind_some] at hrz
    rw [addr_eq (by omega)] at hrz
    have e₂ : ((p.val : Int) + (off : Int)).toNat = p.val + off := by omega
    rw [e₂] at hrz
    have hdlt : d.val < 2 ^ 128 := hrcv off (by omega) _ (by simpa using hrz)
    rw [show Instr.size ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 2) off), false⟩ = 1 from rfl]
      at pc₃
    simp [incApBy] at ap₃
    have htpc : t₃.pc = Exit.pc s.pc 10 .fallthrough := by simp only [Exit.pc]; omega
    have hex : ¬ InRange s.pc 10 t₃.pc := by simp only [InRange]; omega
    obtain ⟨rfl, rfl⟩ := hrun.stop hex
    obtain ⟨hle, hr⟩ := withdraw_ok hk hdlt hd.symm
    refine ⟨0, [[p + Felt.ofInt off + 1], [d]], _, rfl, htpc, ?_, ?_, rfl, ?_,
      p + Felt.ofInt off, x, d, rfl, rfl, Or.inl ⟨rfl, hle, hr⟩⟩
    · dsimp only; omega
    · rw [fp₃, fp₂, fp₁]
    · have hread : (rc.shift 2).read mem u = some p := by
        rw [CellRef.read_shift (s := s) (by omega) (by rw [fp₃, fp₂, fp₁]), hp]
      have e₄ : ((u.ap : Int) + -1).toNat = t₁.ap := by omega
      have hreadd : CellRef.read mem u ⟨.ap, -1⟩ = some d := by
        rw [read_ap mem u (-1) (by omega), e₄, hd0]
      simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hread, hreadd,
        Felt.ofInt_succ, Felt.add_assoc']

end HairyCairoSpec.Refine
