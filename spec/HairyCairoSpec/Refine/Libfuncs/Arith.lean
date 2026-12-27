import HairyCairoSpec.Refine.Equations
import HairyCairoSpec.Refine.Quotient
import HairyCairoSpec.Refine.Libfuncs.Felt252
import HairyCairoSpec.Refine.Libfuncs.Uint
import HairyCairoSpec.Refine.Libfuncs.Divmod
import HairyCairoSpec.Sierra.Libfuncs.Arith

/-! # `felt252_div`, `uN_wide_mul`, `downcast`

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/felt252.rs` (`bin_op_helper`, the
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
  unfold_impl felt252DivImpl at h with ⟨a, ha, b, hb, valid, rfl⟩
  refine Follow.implements (sem := fun _ => _) (by simpa using valid) fun mem s vs e => ?_
  obtain ⟨x, _, hx, rest, rfl⟩ := inputCell ha e.inputs
  obtain ⟨y, _, hy, done, rfl⟩ := inputOperand hb rest
  cases done
  obtain ⟨q, hq⟩ := read_tmp s 0 e.total
  refine .first (times a (tmp 0) b) fun div => .fall ?_
  exact Compiled.leaves 0 (outs := [[.deref (tmp 0)]]) rfl rfl
    ⟨_, evalRefs_single_deref.mpr ⟨q, hq, rfl⟩, rfl, x, y, q, rfl, rfl,
      Option.some.inj ((read_times div hq hy).symm.trans hx)⟩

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

theorem downcastImpl_sound {F Tb : Nat} (hF : F ≤ 2 ^ 128) (hT : Tb < 2 ^ 128) {T : Int}
    {ins : List RefExpr} {c : Compiled} (h : downcastImpl Tb T ins = some c) :
    c.Implements (downcast F Tb) ins := by
  unfold_impl downcastImpl at h with ⟨⟨rc, k⟩, hrc, v, hv, valid, rfl⟩
  refine Follow.implements (sem := fun _ => _) valid fun mem s vs e => ?_
  obtain ⟨p, _, hp, rest, rfl⟩ := inputBuffer hrc e.inputs
  obtain ⟨x, _, hx, done, rfl⟩ := inputCell hv rest
  cases done
  obtain ⟨_, _, same, bound⟩ := e.typed
  cases same
  have prime := two_pow_251_lt_PRIME
  refine .skip 3 (a := tmp 0) (fun _ => ?_) (fun _ _ _ => ?_)
  · refine .block [diff (tmp 1) v (.imm Tb), atPtr (tmp 1) rc k] fun ⟨sub, check, _⟩ => ?_
    have hw := read_diff sub hx rfl
    have small := check_bound (n := 1) e hp check hw
    have val : (Felt.ofInt (Tb : Int)).val = Tb := by
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]; rfl
    have sum : x.val = (x - Felt.ofInt Tb).val + Tb := by
      rw [← Fin.ext_iff.mp (show x - Felt.ofInt Tb + Felt.ofInt Tb = x by grind),
        Felt.val_add_of_lt (by omega), val]
    exact .leave (Compiled.leaves 1 (outs := [rcNext rc k]) rfl rfl
      ⟨[[_]], evalRefs_cons.mpr ⟨_, _, rcNext_eval hp, rfl, rfl⟩, _, x, rfl,
        Or.inr ⟨rfl, by omega, rfl⟩⟩)
  · refine .block [plus (tmp 1) v (.imm (2 ^ 128 - Tb)), atPtr (tmp 1) rc k]
      fun ⟨sum, check, _⟩ => .fall ?_
    have small := check_bound (n := 1) e hp check (read_plus sum hx rfl)
    have val : (Felt.ofInt ((2 : Int) ^ 128 - Tb)).val = 2 ^ 128 - Tb := by
      rw [Felt.val_ofInt_of_nonneg (by omega) (by omega)]; omega
    rw [Felt.val_add_of_lt (by omega), val] at small
    exact Compiled.leaves 0 (outs := [rcNext rc k, [.deref v]]) rfl rfl
      ⟨_, outs_rc hp (cell_eval hx), _, x, rfl, Or.inl ⟨rfl, by omega, rfl⟩⟩

end HairyCairoSpec.Refine
