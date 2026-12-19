import HairyCairoSpec.Refine.Exec
import HairyCairoSpec.Refine.LocalWitness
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


/-- Arithmetic of the no-overflow branch of a subtraction. -/
theorem sub_noOverflow {x y d : Felt} (h : d + y = x) (hy : y.val < 2 ^ 128)
    (hd : d.val < 2 ^ 128) : y.val ≤ x.val ∧ d.val = x.val - y.val := by
  have := congrArg Fin.val h
  rw [Felt.val_add] at this
  have := two_pow_251_lt_PRIME
  rw [Nat.mod_eq_of_lt (by omega)] at *
  omega

/-- Arithmetic of the overflow branch of a subtraction. -/
theorem sub_overflow {x y d : Felt} (h : d + y = x) (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128)
    (hw : (d + Felt.ofInt (2 ^ 128)).val < 2 ^ 128) {L : Nat} (hL : y.val ≤ L) (hL' : L ≤ 2 ^ 128) :
    x.val < y.val ∧ (d + Felt.ofInt L).val = x.val + L - y.val := by
  have h1 := congrArg Fin.val h
  rw [Felt.val_add] at h1 hw
  rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)]
  rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at hw
  have := d.isLt
  simp only [Int.toNat_natCast, PRIME_eq] at *
  omega

/-! ## `uN_overflowing_sub` -/

/-- Upstream `build_small_diff` / `build_u128_overflowing_sub` (`int/mod.rs`, `unsigned128.rs`):
```
a = [ap + 1] + b, ap++                    // d = a - b
%{ memory[ap - 1] = memory[ap + 0] < L %}
jmp rel 7 if [ap - 1] != 0, ap++          // NoOverflow
[ap + 0] = [ap - 1] + 2**128, ap++        // w = d + 2**128
[ap - 1] = [[rc] + k]                     // range-check w
jmp rel (T - 6)                           // Overflow
[ap - 1] = [[rc] + k]                     // NoOverflow: range-check d
```
The overflow output is `w` itself for `u128` and `d + L` (the reference `[ap - 2] + L`) for
smaller widths. -/
def subCode (rc : CellRef) (k : Nat) (a b : CellRef) (T : Int) : List Instr :=
  [⟨.assertEq a (.binOp .add ⟨.ap, 1⟩ (.deref b)), true⟩,
   ⟨.jnz (.imm 7) ⟨.ap, -1⟩, true⟩,
   ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.ap, -1⟩ (.imm (2 ^ 128))), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 3) k), false⟩,
   ⟨.jump (.imm (T - 6)) true, false⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 2) k), false⟩]

/-- The reference upstream gives the wrapped difference on overflow. -/
def subOverflowOut (L : Nat) : RefExpr :=
  if L = 2 ^ 128 then [.deref ⟨.ap, -1⟩] else [.binOp .add ⟨.ap, -2⟩ (.imm L)]

/-- `uN_overflowing_sub` with `limit = L`, specialised. -/
def uintOverflowingSubImpl (L : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rrc, ra, rb] => do
    let (rc, k) ← rrc.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let code := subCode rc k a b T
    if code.all Instr.valid then
      some ⟨code,
        [⟨.fallthrough, 2, 3, [[.binOp .add (rc.shift 2) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩,
         ⟨.jump 6 (T - 6), 3, 5, [[.binOp .add (rc.shift 3) (.imm (k + 1))], subOverflowOut L]⟩],
        1, some (rc, k)⟩
    else none
  | _ => none

theorem uintOverflowingSubImpl_sound {L : Nat} (hL : 0 < L) (hL' : L ≤ 2 ^ 128) {T : Int}
    {ins : List RefExpr} {c : Compiled} (h : uintOverflowingSubImpl L T ins = some c) :
    c.Implements (uintOverflowingSub L) ins := by
  unfold uintOverflowingSubImpl at h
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
  have hsz : ∀ brs r, Compiled.size ⟨subCode rc k a b T, brs, 1, r⟩ = 9 := fun _ _ => rfl
  simp only [hsz] at hrun hout ⊢
  have hl := hs.loaded
  simp only [subCode] at hvalid hl
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hvalid
  obtain ⟨v₀, v₁, v₂, v₃, v₄, v₅⟩ := hvalid
  have sz₀ : Instr.size ⟨.assertEq a (.binOp .add ⟨.ap, 1⟩ (.deref b)), true⟩ = 1 := rfl
  have sz₁ : Instr.size ⟨.jnz (.imm 7) ⟨.ap, -1⟩, true⟩ = 2 := rfl
  have sz₂ : Instr.size ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add ⟨.ap, -1⟩ (.imm (2 ^ 128))), true⟩ = 2 :=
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
  -- Step 0: a = [ap + 1] + b, ap++.
  obtain ⟨t₁, n₁, rfl, ⟨⟨x', hx', hdab⟩, pc₁, ap₁, fp₁⟩, hrun⟩ :=
    hrun.stepAt ⟨Nat.le_refl _, by omega⟩ hout v₀ l₀
  rw [hx] at hx'
  cases hx'
  simp only [ResOperand.eval, DerefOrImm.eval, hy, Option.bind_eq_some_iff, Option.map_some,
    Option.some.injEq, Operation.apply] at hdab
  obtain ⟨d, hd, hdab⟩ := hdab
  rw [read_ap mem s 1 (by omega)] at hd
  have e₀ : ((s.ap : Int) + 1).toNat = s.ap + 1 := by omega
  rw [e₀] at hd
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
    -- Step 2: [ap + 0] = [ap - 1] + 2**128, ap++.
    obtain ⟨t₃, n₃, rfl, ⟨⟨w, hw0, hw⟩, pc₃, ap₃, fp₃⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₂ (by rw [pc₂, pc₁]; exact l₂)
    rw [CellRef.read_ap0] at hw0
    simp only [ResOperand.eval, DerefOrImm.eval, Option.bind_eq_some_iff, Option.map_some,
      Option.some.injEq, Operation.apply] at hw
    obtain ⟨d', hd', hw⟩ := hw
    rw [read_ap mem t₂ (-1) (by omega)] at hd'
    have e₁ : ((t₂.ap : Int) + -1).toNat = s.ap + 1 := by omega
    rw [e₁, hd] at hd'
    cases hd'
    rw [sz₂] at pc₃
    simp [incApBy] at ap₃
    -- Step 3: [ap - 1] = [[rc] + k].
    obtain ⟨t₄, n₄, rfl, ⟨⟨w', hw', hrw⟩, pc₄, ap₄, fp₄⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₃ (by rw [pc₃, pc₂, pc₁]; exact l₃)
    rw [read_ap mem t₃ (-1) (by omega)] at hw'
    have e₂ : ((t₃.ap : Int) + -1).toNat = t₂.ap := by omega
    rw [e₂, hw0] at hw'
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
      [[.binOp .add (rc.shift 3) (.imm (k + 1))], subOverflowOut L]⟩ (by simp)
    simp only [hsz] at hex
    obtain ⟨rfl, rfl⟩ := hrun.stop (htpc ▸ hex)
    obtain ⟨hlt, hr⟩ := sub_overflow hdab (by omega) (by omega) (hw ▸ hwlt) (L := L)
      (by omega) hL'
    refine ⟨1, [[p + Felt.ofInt k + 1], [d + Felt.ofInt L]], _, rfl, htpc, ?_, ?_, rfl, ?_,
      p + Felt.ofInt k, x, y, d + Felt.ofInt L, rfl, rfl, Or.inr ⟨rfl, hlt, hr⟩⟩
    · dsimp only; omega
    · rw [fp₅, fp₄, fp₃, fp₂, fp₁]
    · have hread : (rc.shift 3).read mem u = some p := by
        rw [CellRef.read_shift (s := s) (by omega) (by rw [fp₅, fp₄, fp₃, fp₂, fp₁]), hp]
      have hout' : RefExpr.eval mem u (subOverflowOut L) = some [d + Felt.ofInt L] := by
        unfold subOverflowOut
        split
        · rename_i hL2
          have e₄ : ((u.ap : Int) + -1).toNat = t₂.ap := by omega
          have hreadw : CellRef.read mem u ⟨.ap, -1⟩ = some w := by
            rw [read_ap mem u (-1) (by omega), e₄, hw0]
          simp [RefExpr.eval, CellExpr.eval, hreadw, ← hw, hL2]
        · have e₄ : ((u.ap : Int) + -2).toNat = s.ap + 1 := by omega
          have hreadd : CellRef.read mem u ⟨.ap, -2⟩ = some d := by
            rw [read_ap mem u (-2) (by omega), e₄, hd]
          simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hreadd]
      have hbuf : RefExpr.eval mem u [.binOp .add (rc.shift 3) (.imm (k + 1))] =
          some [p + Felt.ofInt k + 1] := by
        simp [RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hread, Felt.ofInt_succ, Felt.add_assoc']
      simp only [evalRefs, List.mapM_cons, List.mapM_nil, hbuf, hout']
      rfl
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
    rw [e₁, hd] at hz'
    cases hz'
    simp only [ResOperand.eval] at hrz
    rw [CellRef.read_shift (s := s) (by omega) (by omega), hp] at hrz
    simp only [Option.bind_some] at hrz
    rw [addr_eq (by omega)] at hrz
    have e₃ : ((p.val : Int) + (k : Int)).toNat = p.val + k := by omega
    rw [e₃] at hrz
    have hdlt : d.val < 2 ^ 128 := hrcv k (by dsimp only; omega) _ (by simpa using hrz)
    rw [sz₅] at pc₃
    simp [incApBy] at ap₃
    have htpc : t₃.pc = Exit.pc s.pc 9 .fallthrough := by simp only [Exit.pc]; omega
    have hex : ¬ InRange s.pc 9 t₃.pc := by simp only [InRange]; omega
    obtain ⟨rfl, rfl⟩ := hrun.stop hex
    obtain ⟨hle, hr⟩ := sub_noOverflow hdab (by omega) hdlt
    refine ⟨0, [[p + Felt.ofInt k + 1], [d]], _, rfl, htpc, ?_, ?_, rfl, ?_,
      p + Felt.ofInt k, x, y, d, rfl, rfl, Or.inl ⟨rfl, hle, hr⟩⟩
    · dsimp only; omega
    · rw [fp₃, fp₂, fp₁]
    · have hread : (rc.shift 2).read mem u = some p := by
        rw [CellRef.read_shift (s := s) (by omega) (by rw [fp₃, fp₂, fp₁]), hp]
      have e₄ : ((u.ap : Int) + -1).toNat = s.ap + 1 := by omega
      have hreadd : CellRef.read mem u ⟨.ap, -1⟩ = some d := by
        rw [read_ap mem u (-1) (by omega), e₄, hd]
      simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hread, hreadd,
        Felt.ofInt_succ, Felt.add_assoc']


/-! ## `u32_overflowing_add`, `u64_overflowing_add` -/

/-- Arithmetic of the no-overflow branch of a small addition. -/
theorem smallAdd_noOverflow {x y z v : Felt} {L : Nat} (hL : L ≤ 2 ^ 128) (hz : x + y = z)
    (hx : x.val < 2 ^ 128) (hy : y.val < 2 ^ 128) (hv : z + Felt.ofInt (2 ^ 128 - L) = v)
    (hvlt : v.val < 2 ^ 128) : x.val + y.val < L ∧ z.val = x.val + y.val := by
  have h1 := congrArg Fin.val hz
  have h2 := congrArg Fin.val hv
  rw [Felt.val_add] at h1 h2
  rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at h2
  simp only [PRIME_eq] at *
  omega

/-- Arithmetic of the overflow branch of a small addition. -/
theorem smallAdd_overflow {x y z w : Felt} {L : Nat} (hL : L ≤ 2 ^ 128) (hz : x + y = z)
    (hx : x.val < L) (hy : y.val < L) (hw : w + Felt.ofInt L = z)
    (hwlt : w.val < 2 ^ 128) : L ≤ x.val + y.val ∧ w.val = x.val + y.val - L := by
  have h1 := congrArg Fin.val hz
  have h2 := congrArg Fin.val hw
  rw [Felt.val_add] at h1 h2
  rw [Felt.val_ofInt_of_nonneg (by omega) (by rw [PRIME_eq]; omega)] at h2
  have := w.isLt
  simp only [Int.toNat_natCast, PRIME_eq] at *
  omega

/-- Upstream `build_small_uint_overflowing_add` (`int/unsigned.rs`), limit `L < 2^128`:
```
%{ memory[ap + 0] = a + b < L %}
jmp rel 8 if [ap + 0] != 0, ap++          // NoOverflow
[ap + 0] = a + b, ap++                    // z
[ap - 1] = [ap + 0] + L, ap++             // w = z - L
[ap - 1] = [[rc] + k]                     // range-check w
jmp rel (T - 6)                           // Overflow
[ap + 1] = a + b, ap++                    // z
[ap - 1] = [ap + 0] + (2**128 - L), ap++  // v = z + 2**128 - L
[ap - 2] = [[rc] + k]                     // range-check v, so z < L
``` -/
def smallAddCode (L : Nat) (rc : CellRef) (k : Nat) (a b : CellRef) (T : Int) : List Instr :=
  [⟨.jnz (.imm 8) ⟨.ap, 0⟩, true⟩,
   ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add (a.shift 1) (.deref (b.shift 1))), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 0⟩ (.imm L)), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 3) k), false⟩,
   ⟨.jump (.imm (T - 6)) true, false⟩,
   ⟨.assertEq ⟨.ap, 1⟩ (.binOp .add (a.shift 1) (.deref (b.shift 1))), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 0⟩ (.imm (2 ^ 128 - L))), true⟩,
   ⟨.assertEq ⟨.ap, -2⟩ (.doubleDeref (rc.shift 3) k), false⟩]

/-- `uN_overflowing_add` for `L < 2^128`, specialised. -/
def smallOverflowingAddImpl (L : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rrc, ra, rb] => do
    let (rc, k) ← rrc.asBuffer
    let a ← ra.asDeref
    let b ← rb.asDeref
    let code := smallAddCode L rc k a b T
    if code.all Instr.valid then
      some ⟨code,
        [⟨.fallthrough, 3, 4, [[.binOp .add (rc.shift 3) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩,
         ⟨.jump 6 (T - 6), 3, 5, [[.binOp .add (rc.shift 3) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩],
        1, some (rc, k)⟩
    else none
  | _ => none

theorem smallOverflowingAddImpl_sound {L : Nat} (hL : L ≤ 2 ^ 128) {T : Int}
    {ins : List RefExpr} {c : Compiled} (h : smallOverflowingAddImpl L T ins = some c) :
    c.Implements (uintOverflowingAdd L) ins := by
  unfold smallOverflowingAddImpl at h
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
  have hsz : ∀ brs r, Compiled.size ⟨smallAddCode L rc k a b T, brs, 1, r⟩ = 12 :=
    fun _ _ => rfl
  simp only [hsz] at hrun hout ⊢
  have hl := hs.loaded
  simp only [smallAddCode] at hvalid hl
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hvalid
  obtain ⟨v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇⟩ := hvalid
  have sz₀ : Instr.size ⟨.jnz (.imm 8) ⟨.ap, 0⟩, true⟩ = 2 := rfl
  have sz₁ : Instr.size ⟨.assertEq ⟨.ap, 0⟩ (.binOp .add (a.shift 1) (.deref (b.shift 1))), true⟩
    = 1 := rfl
  have sz₂ : Instr.size ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 0⟩ (.imm L)), true⟩ = 2 := rfl
  have sz₃ : Instr.size ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 3) k), false⟩ = 1 := rfl
  have sz₄ : Instr.size ⟨.jump (.imm (T - 6)) true, false⟩ = 2 := rfl
  have sz₅ : Instr.size ⟨.assertEq ⟨.ap, 1⟩ (.binOp .add (a.shift 1) (.deref (b.shift 1))), true⟩
    = 1 := rfl
  have sz₆ : Instr.size ⟨.assertEq ⟨.ap, -1⟩ (.binOp .add ⟨.ap, 0⟩ (.imm (2 ^ 128 - L))), true⟩
    = 2 := rfl
  obtain ⟨l₀, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₁, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₂, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₃, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₄, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₅, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₆, hl⟩ := loaded_cons.mp hl
  obtain ⟨l₇, -⟩ := loaded_cons.mp hl
  rw [sz₀] at l₁ l₂ l₃ l₄ l₅ l₆ l₇
  rw [sz₁] at l₂ l₃ l₄ l₅ l₆ l₇
  rw [sz₂] at l₃ l₄ l₅ l₆ l₇
  rw [sz₃] at l₄ l₅ l₆ l₇
  rw [sz₄] at l₅ l₆ l₇
  rw [sz₅] at l₆ l₇
  rw [sz₆] at l₇
  have hpc := hs.pcBound
  have hap := hs.apBound
  -- Step 0: jmp rel 8 if [ap + 0] != 0, ap++.
  obtain ⟨t₁, n₁, rfl, ⟨f, -, hf0, hf1, ap₁, fp₁⟩, hrun⟩ :=
    hrun.stepAt ⟨Nat.le_refl _, by omega⟩ hout v₀ l₀
  simp [incApBy] at ap₁
  rw [sz₀] at hf0
  have hxa : (a.shift 1).read mem t₁ = some x := by rw [CellRef.read_shift ap₁ fp₁, hx]
  have hyb : (b.shift 1).read mem t₁ = some y := by rw [CellRef.read_shift ap₁ fp₁, hy]
  by_cases hf₀ : f = 0
  · -- Overflow.
    have pc₁ := hf0 hf₀
    -- Step 1: [ap + 0] = a + b, ap++.
    obtain ⟨t₂, n₂, rfl, ⟨⟨z, hz, hzab⟩, pc₂, ap₂, fp₂⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₁ (by rw [pc₁]; exact l₁)
    rw [CellRef.read_ap0] at hz
    simp only [ResOperand.eval, DerefOrImm.eval, hxa, hyb, Option.bind_some, Option.map_some,
      Option.some.injEq, Operation.apply] at hzab
    rw [sz₁] at pc₂
    simp [incApBy] at ap₂
    -- Step 2: [ap - 1] = [ap + 0] + L, ap++.
    obtain ⟨t₃, n₃, rfl, ⟨⟨z', hz', hw⟩, pc₃, ap₃, fp₃⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₂ (by rw [pc₂, pc₁]; exact l₂)
    rw [read_ap mem t₂ (-1) (by omega)] at hz'
    have e₁ : ((t₂.ap : Int) + -1).toNat = t₁.ap := by omega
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
    have htpc : t₅.pc = Exit.pc s.pc 12 (.jump 6 (T - 6)) := by
      rw [pc₅, pc₄, pc₃, pc₂, pc₁]; simp only [jumpTarget, Exit.pc, ite_true]
    have hex := hs.exitsOutside ⟨.jump 6 (T - 6), 3, 5,
      [[.binOp .add (rc.shift 3) (.imm (k + 1))], [.deref ⟨.ap, -1⟩]]⟩ (by simp)
    simp only [hsz] at hex
    obtain ⟨rfl, rfl⟩ := hrun.stop (htpc ▸ hex)
    obtain ⟨hge, hr⟩ := smallAdd_overflow hL hzab hxlt hylt hw hwlt
    refine ⟨1, [[p + Felt.ofInt k + 1], [w]], _, rfl, htpc, ?_, ?_, rfl, ?_,
      p + Felt.ofInt k, x, y, w, rfl, rfl, Or.inr ⟨rfl, hge, hr⟩⟩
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
    obtain ⟨jv, hjv, pc₁⟩ := hf1 hf₀
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv
    subst hjv
    have hpc₀ : s.pc < 2 ^ 65 := by omega
    rw [relJump_small hpc₀ (by decide) (by decide)] at pc₁
    -- Step 5: [ap + 1] = a + b, ap++.
    obtain ⟨t₂, n₂, rfl, ⟨⟨z, hz, hzab⟩, pc₂, ap₂, fp₂⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₅
        (by rw [pc₁, show s.pc + Int.toNat 8 = s.pc + 2 + 1 + 2 + 1 + 2 by omega]; exact l₅)
    rw [read_ap mem t₁ 1 (by omega)] at hz
    have e₀ : ((t₁.ap : Int) + 1).toNat = s.ap + 2 := by omega
    rw [e₀] at hz
    simp only [ResOperand.eval, DerefOrImm.eval, hxa, hyb, Option.bind_some, Option.map_some,
      Option.some.injEq, Operation.apply] at hzab
    rw [sz₅] at pc₂
    simp [incApBy] at ap₂
    -- Step 6: [ap - 1] = [ap + 0] + (2**128 - L), ap++.
    obtain ⟨t₃, n₃, rfl, ⟨⟨v, hv, hvz⟩, pc₃, ap₃, fp₃⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₆ (by rw [pc₂, pc₁]; simpa [Nat.add_assoc] using l₆)
    rw [read_ap mem t₂ (-1) (by omega)] at hv
    have e₁ : ((t₂.ap : Int) + -1).toNat = s.ap + 1 := by omega
    rw [e₁] at hv
    simp only [ResOperand.eval, DerefOrImm.eval, CellRef.read_ap0, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Option.some.injEq] at hvz
    obtain ⟨z', hz', _, rfl, hvz⟩ := hvz
    have e₂ : t₂.ap = s.ap + 2 := by omega
    rw [e₂, hz] at hz'
    cases hz'
    simp only [Operation.apply] at hvz
    rw [sz₆] at pc₃
    simp [incApBy] at ap₃
    -- Step 7: [ap - 2] = [[rc] + k].
    obtain ⟨t₄, n₄, rfl, ⟨⟨v', hv', hrv⟩, pc₄, ap₄, fp₄⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₇
        (by rw [pc₃, pc₂, pc₁]; simpa [Nat.add_assoc] using l₇)
    rw [read_ap mem t₃ (-2) (by omega)] at hv'
    have e₃ : ((t₃.ap : Int) + -2).toNat = s.ap + 1 := by omega
    rw [e₃, hv] at hv'
    cases hv'
    simp only [ResOperand.eval] at hrv
    rw [CellRef.read_shift (s := s) (by omega) (by omega), hp] at hrv
    simp only [Option.bind_some] at hrv
    rw [addr_eq (by omega)] at hrv
    have e₄ : ((p.val : Int) + (k : Int)).toNat = p.val + k := by omega
    rw [e₄] at hrv
    have hvlt : v.val < 2 ^ 128 := hrcv k (by dsimp only; omega) _ (by simpa using hrv)
    simp [incApBy] at ap₄
    have htpc : t₄.pc = Exit.pc s.pc 12 .fallthrough := by
      simp only [Exit.pc]; rw [pc₄, pc₃, pc₂, pc₁]; rfl
    have hex : ¬ InRange s.pc 12 t₄.pc := by rw [htpc]; simp only [InRange, Exit.pc]; omega
    obtain ⟨rfl, rfl⟩ := hrun.stop hex
    obtain ⟨hlt, hr⟩ := smallAdd_noOverflow hL hzab (by omega) (by omega) hvz hvlt
    refine ⟨0, [[p + Felt.ofInt k + 1], [z]], _, rfl, htpc, ?_, ?_, rfl, ?_,
      p + Felt.ofInt k, x, y, z, rfl, rfl, Or.inl ⟨rfl, hlt, hr⟩⟩
    · dsimp only; omega
    · rw [fp₄, fp₃, fp₂, fp₁]
    · have hread : (rc.shift 3).read mem u = some p := by
        rw [CellRef.read_shift (s := s) (by omega) (by rw [fp₄, fp₃, fp₂, fp₁]), hp]
      have e₅ : ((u.ap : Int) + -1).toNat = s.ap + 2 := by omega
      have hreadz : CellRef.read mem u ⟨.ap, -1⟩ = some z := by
        rw [read_ap mem u (-1) (by omega), e₅, hz]
      simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hread, hreadz,
        Felt.ofInt_succ, Felt.add_assoc']


/-! ## `uN_eq` -/

/-- `d + y = x` has `d = 0` exactly when `x = y`. -/
theorem diff_zero_iff {d y x : Felt} (h : d + y = x) : d = 0 ↔ x = y := by
  have h1 := congrArg Fin.val h
  rw [Felt.val_add] at h1
  have := d.isLt; have := y.isLt
  have h0 : (0 : Felt).val = 0 := rfl
  constructor
  · intro hd; apply Fin.ext; subst hd; rw [h0] at h1; simp only [PRIME_eq] at *; omega
  · intro hxy; apply Fin.ext; subst hxy; rw [h0]; simp only [PRIME_eq] at *; omega

/-- Upstream `build_cell_eq` (`misc.rs`), used for `u8/u16/u32/u64/u128_eq`:
```
a = [ap + 0] + b, ap++
jmp rel 4 if [ap - 1] != 0               // NotEqual: fall through past the jump
jmp rel (T - j)                          // Equal
``` -/
def eqCode (a : CellRef) (b : DerefOrImm) (T : Int) : List Instr :=
  let i₀ : Instr := ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩
  [i₀, ⟨.jnz (.imm 4) ⟨.ap, -1⟩, false⟩, ⟨.jump (.imm (T - (i₀.size + 2))) true, false⟩]

/-- `uN_eq`, specialised; the first operand must be a cell. -/
def uintEqImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [ra, rb] => do
    let a ← ra.asDeref
    let b ← rb.asDerefOrImm
    let j := Instr.size ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩ + 2
    let code := eqCode a b T
    if code.all Instr.valid then
      some ⟨code, [⟨.fallthrough, 1, 2, []⟩, ⟨.jump j (T - j), 1, 3, []⟩], 0, none⟩
    else none
  | _ => none

theorem uintEqImpl_sound {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : uintEqImpl T ins = some c) : c.Implements uintEq ins := by
  unfold uintEqImpl at h
  split at h
  case h_2 => cases h
  rename_i ra rb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, b, hb, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hvalid
  cases h
  intro mem s u n vals hs hrun hout
  obtain ⟨va, vs₁, hva, hvs₁, rfl⟩ := evalRefs_cons.mp hs.inputs
  obtain ⟨vb, vs₂, hvb, hvs₂, rfl⟩ := evalRefs_cons.mp hvs₁
  cases hvs₂
  rw [RefExpr.eval_asDeref ha] at hva
  rw [RefExpr.eval_asDerefOrImm hb] at hvb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hva
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hvb
  generalize hi₀ : (⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩ : Instr) = i₀ at *
  have hm₁ := Instr.size_pos i₀
  have hm₂ := Instr.size_le i₀
  have hsz : ∀ brs r, Compiled.size ⟨eqCode a b T, brs, 0, r⟩ = i₀.size + 4 := by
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
  -- Step 0: a = [ap + 0] + b, ap++.
  obtain ⟨t₁, n₁, rfl, hsem, hrun⟩ := hrun.stepAt ⟨Nat.le_refl _, by omega⟩ hout v₀ l₀
  subst hi₀
  obtain ⟨⟨x', hx', hd⟩, pc₁, ap₁, fp₁⟩ := hsem
  rw [hx] at hx'
  cases hx'
  simp only [ResOperand.eval, CellRef.read_ap0, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at hd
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
  · -- Equal.
    have pc₂ := hf0 hf₀
    rw [sz₁] at pc₂
    obtain ⟨t₃, n₃, rfl, ⟨jv, hjv, pc₃, ap₃, fp₃⟩, hrun⟩ :=
      hrun.stepAt ⟨by omega, by omega⟩ hout v₂ (by rw [pc₂, pc₁]; exact l₂)
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv
    subst hjv
    simp [incApBy] at ap₃
    generalize hm : Instr.size ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩ = m at *
    have htpc : t₃.pc = Exit.pc s.pc (m + 4) (.jump (m + 2) (T - (m + 2))) := by
      rw [pc₃, pc₂, pc₁]; simp only [jumpTarget, Exit.pc, ite_true, Nat.add_assoc]
    have hex := hs.exitsOutside ⟨.jump (m + 2) (T - (m + 2)), 1, 3, []⟩ (by simp)
    rw [hsz] at hex
    obtain ⟨rfl, rfl⟩ := hrun.stop (htpc ▸ hex)
    exact ⟨1, [], _, rfl, htpc, by dsimp only; omega, by rw [fp₃, fp₂, fp₁], rfl, rfl, x, y, rfl,
      rfl, Or.inr ⟨rfl, (diff_zero_iff hd).mp hf₀⟩⟩
  · -- Not equal.
    obtain ⟨jv, hjv, pc₂⟩ := hf1 hf₀
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv
    subst hjv
    rw [relJump_small (by omega) (by decide) (by decide)] at pc₂
    have htpc : t₂.pc = Exit.pc s.pc (Instr.size ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩ + 4)
        .fallthrough := by
      simp only [Exit.pc]; rw [pc₂, pc₁]; simp; omega
    have hex : ¬ InRange s.pc (Instr.size ⟨.assertEq a (.binOp .add ⟨.ap, 0⟩ b), true⟩ + 4)
        t₂.pc := by rw [htpc]; simp only [InRange, Exit.pc]; omega
    obtain ⟨rfl, rfl⟩ := hrun.stop hex
    exact ⟨0, [], _, rfl, htpc, by dsimp only; omega, by rw [fp₂, fp₁], rfl, rfl, x, y, rfl, rfl,
      Or.inl ⟨rfl, fun he => hf₀ ((diff_zero_iff hd).mpr he)⟩⟩

open LocalWitness

/-! ## Standalone executions of range-checked unsigned operations

Subtraction and full-width addition share a control-flow shape. Their first
assertion and the direction of the overflow adjustment differ. The flag in
the first temporary slot witnesses the branch. The range check constrains
the raw value on fallthrough and the adjusted value on the jump path.
-/

private def carryCode (add : Bool) :=
  (if add then u128AddCode else subCode) ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ ⟨.fp, 2⟩ 1000

private def carryImage (add : Bool) (x y flag raw adjusted check : Felt) :=
  image (carryCode add) [x, y, flag, raw, adjusted] [check]

private theorem carryFirst (add : Bool) (x y flag d w r : Felt)
    (eq : if add then d = x + y else d + y = x) :
    Step (carryImage add x y flag d w r) start ⟨1, 68, 64⟩ := by
  cases add
  · refine Step.mk (w := Felt.ofInt (wordsOf (carryCode false))[0]) (i := (carryCode false)[0].repr.1)
      (o := ⟨x, d, y, some (d + y)⟩) (dstA := 65) (op0A := 68) (op1A := 66)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some eq) rfl rfl rfl
    all_goals rfl
  · refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[0]) (i := (carryCode true)[0].repr.1)
      (o := ⟨d, x, y, some (x + y)⟩) (dstA := 68) (op0A := 65) (op1A := 66)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some (Eq.symm eq)) rfl rfl rfl
    all_goals rfl

private theorem carryChoice (add : Bool) (x y flag d w r : Felt) :
    Step (carryImage add x y flag d w r) ⟨1, 68, 64⟩ ⟨if flag = 0 then 3 else 8, 69, 64⟩ := by
  cases add <;>
    refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[1]) (i := (carryCode true)[1].repr.1)
      (o := ⟨flag, 0, Felt.ofNat' 7, none⟩) (dstA := 67) (op0A := 63) (op1A := 2)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
  all_goals rfl

private theorem carryOrdinary (add : Bool) (x y d : Felt) :
    Step (carryImage add x y 1 d 0 d) ⟨8, 69, 64⟩ ⟨9, 69, 64⟩ := by
  cases add <;>
    refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[8]) (i := (carryCode true)[5].repr.1)
      (o := ⟨d, pointer, d, some d⟩) (dstA := 68) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem carryAdjust (add : Bool) (x y d w : Felt)
    (eq : if add then w + Felt.ofInt (2^128) = d else d + Felt.ofInt (2^128) = w) :
    Step (carryImage add x y 0 d w w) ⟨3, 69, 64⟩ ⟨5, 70, 64⟩ := by
  cases add
  · refine Step.mk (w := Felt.ofInt (wordsOf (carryCode false))[3]) (i := (carryCode false)[2].repr.1)
      (o := ⟨w, d, Felt.ofInt (2^128), some (d + Felt.ofInt (2^128))⟩)
      (dstA := 69) (op0A := 68) (op1A := 4)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some eq) rfl rfl rfl
    all_goals rfl
  · refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[3]) (i := (carryCode true)[2].repr.1)
      (o := ⟨d, w, Felt.ofInt (2^128), some (w + Felt.ofInt (2^128))⟩)
      (dstA := 68) (op0A := 69) (op1A := 4)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some eq) rfl rfl rfl
    all_goals rfl

private theorem carryCheck (add : Bool) (x y d w : Felt) :
    Step (carryImage add x y 0 d w w) ⟨5, 70, 64⟩ ⟨6, 70, 64⟩ := by
  cases add <;>
    refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[5]) (i := (carryCode true)[3].repr.1)
      (o := ⟨w, pointer, w, some w⟩) (dstA := 69) (op0A := 64) (op1A := 128)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem carryJump (add : Bool) (x y d w : Felt) :
    Step (carryImage add x y 0 d w w) ⟨6, 70, 64⟩ ⟨1000, 70, 64⟩ := by
  cases add <;>
    refine Step.mk (w := Felt.ofInt (wordsOf (carryCode true))[6]) (i := (carryCode true)[4].repr.1)
      (o := ⟨0, 0, Felt.ofNat' 994, some (Felt.ofNat' 994)⟩) (dstA := 63) (op0A := 63) (op1A := 7)
      rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
  all_goals rfl

private theorem carryConstruct (add : Bool) (brs : List BranchImpl)
    (outside : ∀ br ∈ brs, ¬ InRange 0 9 (br.exit.pc 0 9))
    (x y d : Felt) (eq : if add then d = x + y else d + y = x)
    (range : d.val < 2^128 ∨ ∃ w : Felt, w.val < 2^128 ∧
      (if add then w + Felt.ofInt (2^128) = d else d + Felt.ofInt (2^128) = w)) :
    Constructed ⟨carryCode add, brs, 1, some (⟨.fp, 0⟩, 0)⟩ binary [[pointer], [x], [y]] := by
  have size : codeSize (carryCode add) = 9 := by cases add <;> rfl
  have short : (wordsOf (carryCode add)).length ≤ 64 := by cases add <;> decide
  rcases range with ordinary | ⟨w, bound, adjust⟩
  · refine construct [x, y, 1, d, 0] [d] short ?_ rfl rfl (by simpa using ordinary) ?_
    · simpa only [Compiled.size, size, start] using outside
    simp only [Compiled.size, size]
    exact ⟨⟨9, 69, 64⟩, 3, .step (by decide) (carryFirst add x y 1 d 0 d eq)
      (.step (by decide) (carryChoice add x y 1 d 0 d)
        (.step (by decide) (carryOrdinary add x y d) (.done _))), by decide⟩
  · refine construct [x, y, 0, d, w] [w] short ?_ rfl rfl (by simpa using bound) ?_
    · simpa only [Compiled.size, size, start] using outside
    simp only [Compiled.size, size]
    exact ⟨⟨1000, 70, 64⟩, 5, .step (by decide) (carryFirst add x y 0 d w w eq)
      (.step (by decide) (carryChoice add x y 0 d w w) (.step (by decide) (carryAdjust add x y d w adjust)
        (.step (by decide) (carryCheck add x y d w)
          (.step (by decide) (carryJump add x y d w) (.done _))))), by decide⟩

/-- A subtraction trace needs a range check on either the raw difference
or the difference biased by 2^128. No unsigned interpretation is assumed. -/
theorem sub_checked_constructed (L : Nat) {x y : Felt}
    (range : (x - y).val < 2^128 ∨ (x - y + Felt.ofInt (2^128)).val < 2^128) :
    ∃ c, uintOverflowingSubImpl L 1000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  refine ⟨_, rfl, carryConstruct false _ ?_ x y (x - y) ?_ ?_⟩
  · intro br hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> dsimp only <;> decide
  · change x - y + y = x
    apply Fin.ext
    rw [Felt.val_add, Felt.val_sub, Nat.mod_add_mod, Nat.add_right_comm,
      Nat.sub_add_cancel (Nat.le_of_lt y.isLt), Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]
  · rcases range with ok | wrapped
    · exact .inl ok
    · exact .inr ⟨_, wrapped, rfl⟩

/-- All widths use the same subtraction code. A borrow uses a 2^128 bias in
the checked cell. The output reference itself accounts for the word width. -/
theorem sub_constructed (L : Nat) {x y : Felt} (hx : x.val < 2^128) (hy : y.val < 2^128) :
    ∃ c, uintOverflowingSubImpl L 1000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  apply sub_checked_constructed
  by_cases h : y.val ≤ x.val
  · left
    rw [Felt.val_sub, show PRIME - y.val + x.val = PRIME + (x.val - y.val) from by
      have := y.isLt; omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
    omega
  · right
    rw [Felt.val_add, Felt.val_sub, val_two128, Nat.mod_add_mod,
      show PRIME - y.val + x.val + 2^128 = PRIME + (2^128 + x.val - y.val) from by
        have := y.isLt; omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_trans (by omega) (by decide : 2^128 < PRIME))]
    omega

private theorem sumRange {L : Nat} (hL : L ≤ 2^128) {x y : Felt} (hx : x.val < L) (hy : y.val < L) :
    (x + y).val < L ∨ ∃ w : Felt, w.val < 2^128 ∧ w + Felt.ofInt L = x + y := by
  have large : 2^128 + 2^128 < PRIME := by decide
  by_cases h : (x + y).val < L
  · exact .inl h
  have total := Felt.val_add_of_lt (a := x) (b := y) (by omega)
  have small : x.val + y.val - L < L := by omega
  have low : (Felt.ofNat' (x.val + y.val - L)).val = x.val + y.val - L := by
    rw [Felt.val_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine .inr ⟨Felt.ofNat' (x.val + y.val - L), by omega, ?_⟩
  apply Fin.ext
  rw [Felt.val_add, low, Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
    Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega), total]

/-- The full-width addition witness uses the actual carry or ordinary path. -/
theorem add128_constructed {x y : Felt} (hx : x.val < 2^128) (hy : y.val < 2^128) :
    ∃ c, u128OverflowingAddImpl 1000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] :=
  ⟨_, rfl, carryConstruct true _ (by decide) x y (x + y) rfl (sumRange (Nat.le_refl _) hx hy)⟩

private def smallBody (L : Nat) :=
  smallAddCode L ⟨.fp, 0⟩ 0 ⟨.fp, 1⟩ ⟨.fp, 2⟩ 1000

-- Instruction headers are independent of the modulus. Use the width-8
-- headers as a common spelling. Each fetch must still agree with the actual
-- code, and the immediate operands at PCs 4 and 10 must agree with L.
private def smallWord (i : Fin 12) : Felt :=
  Felt.ofInt ((wordsOf (smallBody 256))[i.val]'i.isLt)

private def smallInstr (i : Fin 8) : Instruction :=
  ((smallBody 256)[i.val]'i.isLt).repr.1

private def smallImage (L : Nat) (x y flag a b check : Felt) :=
  image (smallBody L) [x, y, flag, a, b] [check]

private def bias (L : Nat) := Felt.ofInt (2^128 - (L : Int))

private theorem smallChoice (L : Nat) (x y flag a b check : Felt) :
    Step (smallImage L x y flag a b check) start ⟨if flag = 0 then 2 else 8, 68, 64⟩ := by
  refine Step.mk (w := smallWord 0) (i := smallInstr 0)
    (o := ⟨flag, 0, Felt.ofNat' 8, none⟩) (dstA := 67) (op0A := 63) (op1A := 1)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
  all_goals rfl

private theorem smallCarry (L : Nat) (x y w : Felt) :
    Step (smallImage L x y 0 (x + y) w w) ⟨2, 68, 64⟩ ⟨3, 69, 64⟩ := by
  refine Step.mk (w := smallWord 2) (i := smallInstr 1)
    (o := ⟨x + y, x, y, some (x + y)⟩) (dstA := 68) (op0A := 65) (op1A := 66)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem smallWrap (L : Nat) (x y w : Felt) (eq : w + Felt.ofInt L = x + y) :
    Step (smallImage L x y 0 (x + y) w w) ⟨3, 69, 64⟩ ⟨5, 70, 64⟩ := by
  refine Step.mk (w := smallWord 3) (i := smallInstr 2)
    (o := ⟨x + y, w, Felt.ofInt L, some (w + Felt.ofInt L)⟩)
    (dstA := 68) (op0A := 69) (op1A := 4)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl (congrArg some eq) rfl rfl rfl
  all_goals rfl

private theorem smallCheck (L : Nat) (x y w : Felt) :
    Step (smallImage L x y 0 (x + y) w w) ⟨5, 70, 64⟩ ⟨6, 70, 64⟩ := by
  refine Step.mk (w := smallWord 5) (i := smallInstr 3)
    (o := ⟨w, pointer, w, some w⟩) (dstA := 69) (op0A := 64) (op1A := 128)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem smallJump (L : Nat) (x y w : Felt) :
    Step (smallImage L x y 0 (x + y) w w) ⟨6, 70, 64⟩ ⟨1000, 70, 64⟩ := by
  refine Step.mk (w := smallWord 6) (i := smallInstr 4)
    (o := ⟨0, 0, Felt.ofNat' 994, some (Felt.ofNat' 994)⟩) (dstA := 63) (op0A := 63) (op1A := 7)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl trivial rfl rfl rfl
  all_goals rfl

private def smallOrdinary (L : Nat) (x y : Felt) :=
  smallImage L x y 1 (x + y + bias L) (x + y) (x + y + bias L)

private theorem smallSum (L : Nat) (x y : Felt) :
    Step (smallOrdinary L x y) ⟨8, 68, 64⟩ ⟨9, 69, 64⟩ := by
  refine Step.mk (w := smallWord 8) (i := smallInstr 5)
    (o := ⟨x + y, x, y, some (x + y)⟩) (dstA := 69) (op0A := 65) (op1A := 66)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem smallBias (L : Nat) (x y : Felt) :
    Step (smallOrdinary L x y) ⟨9, 69, 64⟩ ⟨11, 70, 64⟩ := by
  let v := x + y + bias L
  refine Step.mk (w := smallWord 9) (i := smallInstr 6)
    (o := ⟨v, x + y, bias L, some v⟩) (dstA := 68) (op0A := 69) (op1A := 10)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem smallChecked (L : Nat) (x y : Felt) :
    Step (smallOrdinary L x y) ⟨11, 70, 64⟩ ⟨12, 70, 64⟩ := by
  let v := x + y + bias L
  refine Step.mk (w := smallWord 11) (i := smallInstr 7)
    (o := ⟨v, pointer, v, some v⟩) (dstA := 68) (op0A := 64) (op1A := 128)
    rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl rfl rfl rfl rfl
  all_goals rfl

private theorem biasRange {L : Nat} (hL : L ≤ 2^128) {z : Felt} (h : z.val < L) :
    (z + bias L).val < 2^128 := by
  have : 2^128 < PRIME := by decide
  unfold bias
  rw [Felt.val_add, Felt.val_ofInt_of_nonneg (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- With smaller widths the ordinary path checks the biased sum. The
overflow path checks the sum after subtracting the word modulus. -/
theorem addSmall_constructed {L : Nat} (hL : L ≤ 2^128) {x y : Felt}
    (hx : x.val < L) (hy : y.val < L) :
    ∃ c, smallOverflowingAddImpl L 1000 binary = some c ∧
      Constructed c binary [[pointer], [x], [y]] := by
  have short : (wordsOf (smallBody L)).length ≤ 64 := by change 12 ≤ 64; decide
  refine ⟨_, rfl, ?_⟩
  rcases sumRange hL hx hy with ordinary | ⟨w, bound, eq⟩
  · let v := x + y + bias L
    refine construct [x, y, 1, v, x + y] [v] short ?_ rfl rfl
      (by simpa [v] using biasRange hL ordinary) ?_
    · change ∀ br ∈ (_ : List BranchImpl), ¬ InRange 0 12 (br.exit.pc 0 12)
      intro br hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> dsimp only <;> decide
    change ∃ t n, RunIn (smallOrdinary L x y) (InRange 0 12) n start t ∧ ¬ InRange 0 12 t.pc
    exact ⟨⟨12, 70, 64⟩, 4, .step (by decide) (smallChoice L x y 1 v (x + y) v)
      (.step (by decide) (smallSum L x y) (.step (by decide) (smallBias L x y)
        (.step (by decide) (smallChecked L x y) (.done _)))), by decide⟩
  · refine construct [x, y, 0, x + y, w] [w] short ?_ rfl rfl (by simpa using bound) ?_
    · change ∀ br ∈ (_ : List BranchImpl), ¬ InRange 0 12 (br.exit.pc 0 12)
      intro br hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> dsimp only <;> decide
    change ∃ t n, RunIn (smallImage L x y 0 (x + y) w w) (InRange 0 12) n start t ∧
      ¬ InRange 0 12 t.pc
    exact ⟨⟨1000, 70, 64⟩, 5, .step (by decide) (smallChoice L x y 0 (x + y) w w)
      (.step (by decide) (smallCarry L x y w) (.step (by decide) (smallWrap L x y w eq)
        (.step (by decide) (smallCheck L x y w) (.step (by decide) (smallJump L x y w) (.done _))))),
      by decide⟩

end HairyCairoSpec.Refine
