import HairyCairoSpec.Refine.Block
import HairyCairoSpec.Refine.Quotient
import HairyCairoSpec.Refine.Libfuncs.Felt252
import HairyCairoSpec.Refine.Libfuncs.Uint
import HairyCairoSpec.Refine.Libfuncs.Divmod
import HairyCairoSpec.Sierra.Libfuncs.Arith

/-! # `felt252_div`, `uN_wide_mul`, `downcast`

Upstream: `cairo-lang-sierra-to-casm-2.19.6/src/invocations/felt252.rs` (`bin_op_helper`, the
`Div` case), `int/mod.rs` (`build_small_wide_mul`) and `casts.rs` (`build_downcast`,
`add_directional_downcast::<true>`, `validate_lt`, `validate_ge`).

`felt252_div`, with `a = [c]` and `b` a cell or an immediate:

```
a = [ap + 0] * b, ap++          // tempvar res = a / b (no hint: the VM deduces [ap + 0])
```

output `[ap - 1]`. `uN_wide_mul` emits nothing: its output is the expression `[a] * b`.

`downcast` from `[0, F)` to `[0, T)` (`T < 2^128`), with `range_check = [[rc] + k]` and the value
`[v]`:

```
%{ memory[ap + 0] = 2**128 <= (v - T) % PRIME %}
jmp rel 7 if [ap + 0] != 0, ap++          // Success
v = [ap + 0] + T, ap++                     // failure: v - T is range-checked, so v ≥ T
[ap - 1] = [[rc] + k]
jmp rel Failure
Success:
[ap + 0] = v + (2**128 - T), ap++          // v + 2**128 - T < 2**128, so v < T
[ap - 1] = [[rc] + k]
```
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-! ## `felt252_div` -/

/-- The instruction of `felt252_div`. -/
def felt252DivInstr (a : CellRef) (b : DerefOrImm) : Instr :=
  ⟨.assertEq a (.binOp .mul ⟨.ap, 0⟩ b), true⟩

/-- `felt252_div`, specialised. -/
def felt252DivImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [ra, rb] => do
    let a ← ra.asDeref
    let b ← rb.asDerefOrImm
    if (felt252DivInstr a b).valid then
      some ⟨[felt252DivInstr a b], [⟨.fallthrough, 1, 1, [[.deref ⟨.ap, -1⟩]]⟩], 0, none⟩
    else none
  | _ => none

theorem felt252DivImpl_sound {ins : List RefExpr} {c : Compiled}
    (h : felt252DivImpl ins = some c) : c.Implements felt252Div ins := by
  unfold felt252DivImpl at h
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
  have hsz : Instr.size (felt252DivInstr a b) ≤ 2 := Instr.size_le _
  have hsz0 := Instr.size_pos (felt252DivInstr a b)
  have hin : ∀ j, j < codeSize [felt252DivInstr a b] →
      InRange s.pc (Compiled.size ⟨[felt252DivInstr a b], [⟨.fallthrough, 1, 1,
        [[.deref ⟨.ap, -1⟩]]⟩], 0, none⟩) (s.pc + j) := by
    intro j hj; simp only [Compiled.size, InRange]; omega
  obtain ⟨hh, m, rfl, hrest⟩ := hrun.asserts (by rfl) (by simpa using hvalid) hs.loaded hin hout
  have hex : ¬ InRange s.pc (Compiled.size ⟨[felt252DivInstr a b], [⟨.fallthrough, 1, 1,
      [[.deref ⟨.ap, -1⟩]]⟩], 0, none⟩) (s.afterAsserts [felt252DivInstr a b]).pc := by
    simp only [Compiled.size, InRange, Registers.afterAsserts_pc]; omega
  obtain ⟨rfl, rfl⟩ := hrest.stop hex
  simp only [AssertsHold, AssertHolds, felt252DivInstr, and_true] at hh
  obtain ⟨x', hx', hr⟩ := hh
  rw [hx] at hx'; cases hx'
  simp only [ResOperand.eval, DerefOrImm.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Operation.apply] at hr
  obtain ⟨r, hr0, y', hy', hry⟩ := hr
  have hb' : b.eval mem s = some y := hy
  have hyy : y' = y := by
    cases b with
    | deref cb => simp only [DerefOrImm.eval] at hy' hb'; rw [hy'] at hb'; cases hb'; rfl
    | imm v => simp only [DerefOrImm.eval, Option.some.injEq] at hy' hb'; rw [← hy', hb']
  subst hyy
  rw [CellRef.read_ap0] at hr0
  have hap : (s.afterAsserts [felt252DivInstr a b]).ap = s.ap + 1 := by
    simp [Registers.afterAsserts, Registers.afterAssert, felt252DivInstr, incApBy]
  refine ⟨0, [[r]], _, rfl, ?_, hap, Registers.afterAsserts_fp _ _, rfl, ?_, rfl, x, y', r, rfl,
    rfl, hry⟩
  · simp [Exit.pc, Compiled.size, Registers.afterAsserts_pc]
  · have : CellRef.read mem (s.afterAsserts [felt252DivInstr a b]) ⟨.ap, -1⟩ = some r := by
      rw [read_ap _ _ _ (by omega), hap]
      have e : (((s.ap + 1 : Nat) : Int) + -1).toNat = s.ap := by omega
      rw [e, hr0]
    simp [evalRefs, RefExpr.eval, CellExpr.eval, this]

/-- The field equation determines the executable quotient, including zero numerators. -/
theorem felt252Div_result {a b : Felt} (nz : b ≠ 0) {br : Nat} {ys}
    (h : felt252Div.rel br [[a], [b]] ys) :
    br = 0 ∧ ∃ q, ys = [[q]] ∧ Felt.div? a b = some q := by
  obtain ⟨rfl, x, y, q, hxy, rfl, eq⟩ := h
  simp only [List.cons.injEq, and_true] at hxy
  obtain ⟨rfl, rfl⟩ := hxy
  exact ⟨rfl, q, rfl, (CairoPrime.div_iff nz).mp eq⟩

theorem felt252Div_det : felt252Div.Deterministic := by
  rintro ins b b' outs outs' ⟨x, y, rfl, nz⟩ h h'
  obtain ⟨rfl, q, rfl, eq⟩ := felt252Div_result nz h
  obtain ⟨rfl, q', rfl, eq'⟩ := felt252Div_result nz h'
  cases Option.some.inj (eq.symm.trans eq')
  exact ⟨rfl, rfl⟩

theorem felt252DivImpl_constrained {ins : List RefExpr} {c : Compiled}
    (h : felt252DivImpl ins = some c) : c.HintsConstrained felt252Div ins :=
  hintsConstrained felt252Div_det (felt252DivImpl_sound h)

/-! ## `uN_wide_mul` -/

/-- `uN_wide_mul`, specialised: no code, the output is `[a] * b`. -/
def uintWideMulImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [ra, rb] => do
    let a ← ra.asDeref
    let b ← rb.asDerefOrImm
    pure ⟨[], [⟨.fallthrough, 0, 0, [[.binOp .mul a b]]⟩], 0, none⟩
  | _ => none

theorem uintWideMulImpl_sound {L : Nat} (hL : L ≤ 2 ^ 64) {ins : List RefExpr} {c : Compiled}
    (h : uintWideMulImpl ins = some c) : c.Implements (uintWideMul L) ins := by
  unfold uintWideMulImpl at h
  split at h
  case h_2 => cases h
  rename_i ra rb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  apply implements_of_noCode
  intro mem s vals hvals hpre
  obtain ⟨va, vs, hva, hvs, rfl⟩ := evalRefs_cons.mp hvals
  obtain ⟨vb, vs', hvb, hvs', rfl⟩ := evalRefs_cons.mp hvs
  cases hvs'
  rw [RefExpr.eval_asDeref ha] at hva
  rw [RefExpr.eval_asDerefOrImm hb] at hvb
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hva
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hvb
  obtain ⟨_, _, hpre, hxl, hyl⟩ := hpre
  simp only [List.cons.injEq, and_true, List.reverse_nil] at hpre
  obtain ⟨rfl, rfl⟩ := hpre
  refine ⟨[[x * y]], ?_, rfl, x, y, x * y, rfl, rfl, ?_⟩
  · simp [evalRefs, RefExpr.eval, CellExpr.eval_binOp (op := .mul) (by decide), hx, hy, CellOp.fn]
  · have hP := two_pow_251_lt_PRIME
    have : x.val * y.val ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul (by omega) (by omega)
    rw [Felt.val_mul]; exact Nat.mod_eq_of_lt (by omega)

/-! ## `downcast` -/

/-- `jmp rel 7 if [ap + 0] != 0, ap++`. -/
def downcastJnz : Instr := ⟨.jnz (.imm 7) ⟨.ap, 0⟩, true⟩

/-- The failure block: `v = [ap + 0] + T, ap++; [ap - 1] = [[rc] + k]`. -/
def downcastFail (rc : CellRef) (k : Nat) (v : CellRef) (Tb : Nat) : List Instr :=
  [⟨.assertEq (v.shift 1) (.binOp .add ⟨.ap, 0⟩ (.imm Tb)), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 2) k), false⟩]

/-- `jmp rel (T - 5)` to the failure target. -/
def downcastJmp (T : Int) : Instr := ⟨.jump (.imm (T - 5)) true, false⟩

/-- The success block: `[ap + 0] = v + (2**128 - T), ap++; [ap - 1] = [[rc] + k]`. -/
def downcastOk (rc : CellRef) (k : Nat) (v : CellRef) (Tb : Nat) : List Instr :=
  [⟨.assertEq ⟨.ap, 0⟩ (.binOp .add (v.shift 1) (.imm (2 ^ 128 - Tb))), true⟩,
   ⟨.assertEq ⟨.ap, -1⟩ (.doubleDeref (rc.shift 2) k), false⟩]

/-- The code of a one-sided downcast. -/
def downcastCode (rc : CellRef) (k : Nat) (v : CellRef) (Tb : Nat) (T : Int) : List Instr :=
  downcastJnz :: (downcastFail rc k v Tb ++ downcastJmp T :: downcastOk rc k v Tb)

/-- `downcast` from `[0, F)` to `[0, Tb)`, specialised; `T` is the failure target's offset. -/
def downcastImpl (Tb : Nat) (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [rrc, rv] => do
    let (rc, k) ← rrc.asBuffer
    let v ← rv.asDeref
    let code := downcastCode rc k v Tb T
    if code.all Instr.valid then
      some ⟨code,
        [⟨.fallthrough, 2, 3, [[.binOp .add (rc.shift 2) (.imm (k + 1))], [.deref (v.shift 2)]]⟩,
         ⟨.jump 5 (T - 5), 2, 4, [[.binOp .add (rc.shift 2) (.imm (k + 1))]]⟩], 1, some (rc, k)⟩
    else none
  | _ => none

theorem downcastCode_size (rc : CellRef) (k : Nat) (v : CellRef) (Tb : Nat) (T : Int) :
    codeSize (downcastCode rc k v Tb T) = 10 := rfl

theorem shift_shift (c : CellRef) (a b : Nat) : (c.shift a).shift b = c.shift (a + b) := by
  rcases c with ⟨r, o⟩; cases r <;> simp [CellRef.shift]; omega

theorem downcastImpl_sound {F Tb : Nat} (hF : F ≤ 2 ^ 128) (hT : Tb < 2 ^ 128) {T : Int}
    {ins : List RefExpr} {c : Compiled} (h : downcastImpl Tb T ins = some c) :
    c.Implements (downcast F Tb) ins := by
  unfold downcastImpl at h
  split at h
  case h_2 => cases h
  rename_i rrc rv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨rc, k⟩, hrc, v, hv, h⟩ := h
  split at h
  case isFalse => cases h
  rename_i hvalid
  cases h
  dsimp only at hvalid ⊢
  intro mem s u n vals hs hrun hout
  -- The inputs.
  obtain ⟨vrc, vs₁, hvrc, hvs₁, rfl⟩ := evalRefs_cons.mp hs.inputs
  obtain ⟨vv, vs₂, hvv, hvs₂, rfl⟩ := evalRefs_cons.mp hvs₁
  cases hvs₂
  rw [RefExpr.eval_asDeref hv] at hvv
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hvv
  obtain ⟨p, hp, rfl⟩ := RefExpr.eval_asBuffer hrc hvrc
  obtain ⟨_, _, hpre, hxlt⟩ := hs.typed
  simp only [List.cons.injEq, and_true, List.reverse_nil] at hpre
  obtain ⟨rfl, rfl⟩ := hpre
  have hrcv : RcValid mem p (k + 1) := hs.rc rc k rfl p hp
  have hP := two_pow_251_lt_PRIME
  have hpc := hs.pcBound
  -- The code.
  have hsz : ∀ brs w r, Compiled.size ⟨downcastCode rc k v Tb T, brs, w, r⟩ = 10 :=
    fun _ _ _ => rfl
  simp only [hsz] at hrun hout ⊢
  have hl := hs.loaded
  simp only [downcastCode] at hl hvalid
  obtain ⟨l₀, hl⟩ := loaded_cons.mp hl
  obtain ⟨lF, hl⟩ := loaded_appendCode.mp hl
  obtain ⟨lJ, lOk⟩ := loaded_cons.mp hl
  simp only [List.all_cons, List.all_append, Bool.and_eq_true] at hvalid
  obtain ⟨v₀, vF, vJ, vOk⟩ := hvalid
  have szJnz : downcastJnz.size = 2 := rfl
  have szF : codeSize (downcastFail rc k v Tb) = 3 := rfl
  have szJ : (downcastJmp T).size = 2 := rfl
  rw [szJnz] at lF hl lJ lOk
  rw [szF] at lJ lOk
  rw [szJ] at lOk
  -- Step 0: the jnz.
  obtain ⟨t₁, n₁, rfl, ⟨f, -, hf0, hf1, ap₁, fp₁⟩, hrun⟩ :=
    hrun.stepAt ⟨Nat.le_refl _, by omega⟩ hout v₀ l₀
  simp only [downcastJnz, incApBy, ite_true] at ap₁
  rcases t₁ with ⟨p₁, a₁, f₁⟩
  simp only at ap₁ fp₁ hf0 hf1 hrun
  subst ap₁ fp₁
  by_cases hf₀ : f = 0
  · -- Failure: fall through into the failure block.
    have pc₁ : p₁ = s.pc + 2 := hf0 hf₀
    subst pc₁
    obtain ⟨hh, m, rfl, hrunF⟩ := hrun.asserts (code := downcastFail rc k v Tb) (by rfl) vF lF
      (fun j hj => by simp only [szF] at hj; show InRange s.pc 10 (s.pc + 2 + j); exact ⟨by omega, by omega⟩) hout
    simp only [AssertsHold, AssertHolds, downcastFail, Registers.afterAssert, and_true] at hh
    obtain ⟨⟨x', hx', hxw⟩, ⟨w', hw', hrw⟩⟩ := hh
    rw [rdShift (s := s)] at hx'
    rw [hx] at hx'; cases hx'
    simp only [ResOperand.eval, DerefOrImm.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Operation.apply, Option.some.injEq] at hxw
    obtain ⟨w, hw0, _, rfl, hxw⟩ := hxw
    rw [rdAp mem _ _ _ 0 (s.ap + 1) (by simp)] at hw0
    rw [rdAp mem _ _ _ (-1) (s.ap + 1) (by simp [incApBy]; omega), hw0] at hw'
    obtain rfl := Option.some.inj hw'
    have hwr := read_rc (s := s) (d := 2) (by simp [incApBy]) (by rfl) hp hrw
    have hwlt : w.val < 2 ^ 128 := hrcv k (by omega) w hwr
    -- The jump.
    have eJ : Registers.afterAsserts ⟨s.pc + 2, s.ap + 1, s.fp⟩ (downcastFail rc k v Tb) =
        ⟨s.pc + 2 + 3, s.ap + 2, s.fp⟩ := by
      simp only [Registers.afterAsserts, Registers.afterAssert, downcastFail, incApBy]; rfl
    rw [eJ] at hrunF
    obtain ⟨t₃, n₃, rfl, ⟨jv, hjv, pc₃, ap₃, fp₃⟩, hrunJ⟩ :=
      hrunF.stepAt ⟨by dsimp only; omega, by dsimp only; omega⟩ hout vJ lJ
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv
    subst hjv
    have hapJ : s.ap + 2 = s.ap + 2 := rfl
    have hfpJ : s.fp = s.fp := rfl
    simp only [downcastJmp, incApBy, Bool.false_eq_true, ite_false, Nat.add_zero] at ap₃
    have htpc : t₃.pc = Exit.pc s.pc 10 (.jump 5 (T - 5)) := by
      rw [pc₃]; simp only [jumpTarget, Exit.pc, ite_true]
    have hex := hs.exitsOutside ⟨.jump 5 (T - 5), 2, 4,
      [[.binOp .add (rc.shift 2) (.imm (k + 1))]]⟩ (by simp)
    simp only [hsz] at hex
    obtain ⟨rfl, hu⟩ := hrunJ.stop (htpc ▸ hex)
    subst hu
    -- x = w + T with w < 2^128: x ≥ T.
    have hTv : (Felt.ofInt (Tb : Int)).val = Tb := by
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]; rfl
    have hxv : x.val = w.val + Tb := by
      rw [← hxw, Felt.val_add_of_lt (by rw [hTv]; omega), hTv]
    refine ⟨1, [[p + Felt.ofInt k + 1]], _, rfl, htpc, ?_, ?_, rfl, ?_, p + Felt.ofInt k, x, rfl,
      Or.inr ⟨rfl, by omega, rfl⟩⟩
    · rw [ap₃, hapJ]
    · rw [fp₃, hfpJ]
    · have hread : (rc.shift 2).read mem u = some p := by
        rw [CellRef.read_shift (s := s) (by rw [ap₃, hapJ]) (by rw [fp₃, hfpJ]), hp]
      simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hread, Felt.ofInt_succ,
        Felt.add_assoc']
  · -- Success: jump to the success block.
    obtain ⟨jv, hjv, pc₁⟩ := hf1 hf₀
    simp only [DerefOrImm.eval, Option.some.injEq] at hjv
    subst hjv
    rw [relJump_seven (by omega)] at pc₁
    subst pc₁
    obtain ⟨hh, m, rfl, hrunO⟩ := hrun.asserts (code := downcastOk rc k v Tb) (by rfl) vOk
      (by have e : s.pc + 7 = s.pc + 2 + 3 + 2 := by omega
          rw [e]; exact lOk)
      (fun j hj => by
        have : codeSize (downcastOk rc k v Tb) = 3 := rfl
        simp only [this] at hj; show InRange s.pc 10 (s.pc + 7 + j); exact ⟨by omega, by omega⟩) hout
    simp only [AssertsHold, AssertHolds, downcastOk, Registers.afterAssert, and_true] at hh
    obtain ⟨⟨z, hz0, hzx⟩, ⟨z', hz', hrz⟩⟩ := hh
    rw [rdAp mem _ _ _ 0 (s.ap + 1) (by simp)] at hz0
    simp only [ResOperand.eval, DerefOrImm.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Operation.apply, Option.some.injEq] at hzx
    obtain ⟨x', hx', _, rfl, hzx⟩ := hzx
    rw [rdShift (s := s)] at hx'
    rw [hx] at hx'; cases hx'
    rw [rdAp mem _ _ _ (-1) (s.ap + 1) (by simp [incApBy]; omega), hz0] at hz'
    obtain rfl := Option.some.inj hz'
    have hzr := read_rc (s := s) (d := 2) (by simp [incApBy]) (by rfl) hp hrz
    have hzlt : z.val < 2 ^ 128 := hrcv k (by omega) z hzr
    have hcodeOk : codeSize (downcastOk rc k v Tb) = 3 := rfl
    have hpcE : (Registers.afterAsserts ⟨s.pc + 7, s.ap + 1, s.fp⟩ (downcastOk rc k v Tb)).pc =
        s.pc + 10 := by rw [Registers.afterAsserts_pc, hcodeOk]
    have hex : ¬ InRange s.pc 10
        (Registers.afterAsserts ⟨s.pc + 7, s.ap + 1, s.fp⟩ (downcastOk rc k v Tb)).pc := by
      rw [hpcE]; simp only [InRange]; omega
    obtain ⟨rfl, rfl⟩ := hrunO.stop hex
    have hapE : (Registers.afterAsserts ⟨s.pc + 7, s.ap + 1, s.fp⟩ (downcastOk rc k v Tb)).ap =
        s.ap + 2 := by rw [Registers.afterAsserts_ap]; rfl
    have hfpE := Registers.afterAsserts_fp ⟨s.pc + 7, s.ap + 1, s.fp⟩ (downcastOk rc k v Tb)
    -- z = x + (2^128 - T) < 2^128 with x < F ≤ 2^128: x < T.
    have hSv : (Felt.ofInt ((2 : Int) ^ 128 - Tb)).val = 2 ^ 128 - Tb := by
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]; omega
    have hzv : z.val = x.val + (2 ^ 128 - Tb) := by
      rw [← hzx, Felt.val_add_of_lt (by rw [hSv]; omega), hSv]
    refine ⟨0, [[p + Felt.ofInt k + 1], [x]], _, rfl, by rw [hpcE]; rfl, hapE, hfpE, rfl, ?_,
      p + Felt.ofInt k, x, rfl, Or.inl ⟨rfl, by omega, rfl⟩⟩
    have hread : (rc.shift 2).read mem
        (Registers.afterAsserts ⟨s.pc + 7, s.ap + 1, s.fp⟩ (downcastOk rc k v Tb)) = some p := by
      rw [CellRef.read_shift (s := s) hapE hfpE, hp]
    have hreadv : (v.shift 2).read mem
        (Registers.afterAsserts ⟨s.pc + 7, s.ap + 1, s.fp⟩ (downcastOk rc k v Tb)) = some x := by
      rw [CellRef.read_shift (s := s) hapE hfpE, hx]
    simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hread, hreadv, Felt.ofInt_succ,
      Felt.add_assoc']

end HairyCairoSpec.Refine
