import HairyCairoSpec.Refine.Libfuncs.Uint
import HairyCairoSpec.Sierra.Libfuncs.Gas

/-! # `withdraw_gas`

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/gas.rs` (`build_withdraw_gas`, the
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
  unfold_impl withdrawGasImpl at h with ⟨⟨rc, off⟩, hrc, g, hg, valid, rfl⟩
  obtain ⟨valid, hk⟩ := Bool.and_eq_true_iff.mp valid
  have hk := of_decide_eq_true hk
  refine Follow.implements (sem := fun _ => _) valid fun mem s vs e => ?_
  obtain ⟨p, _, hp, rest, rfl⟩ := inputBuffer hrc e.inputs
  obtain ⟨x, _, hx, done, rfl⟩ := inputCell hg rest
  cases done
  obtain ⟨_, _, same, bound⟩ := e.typed
  cases same
  refine .skip 3 (a := tmp 0) (fun _ => ?_) (fun _ _ _ => ?_)
  · refine .block [plus (tmp 1) g (.imm (2 ^ 128 - k)), atPtr (tmp 1) rc off] fun ⟨sum, check, _⟩ => ?_
    have less := withdraw_fail bound hk (check_bound (n := 1) e hp check (read_plus sum hx rfl))
    exact .leave (Compiled.leaves 1 (outs := [rcNext rc off, [.deref g]]) rfl rfl
      ⟨_, outs_rc hp (cell_eval hx), _, x, x, rfl, rfl, Or.inr ⟨rfl, less, rfl⟩⟩)
  · refine .block [diff (tmp 1) g (.imm k), atPtr (tmp 1) rc off] fun ⟨sub, check, _⟩ => .fall ?_
    have hd := read_diff sub hx rfl
    have ⟨le, out⟩ := withdraw_ok hk (check_bound (n := 1) e hp check hd) (x := x) (by grind)
    exact Compiled.leaves 0 (outs := [rcNext rc off, [.deref (tmp 1)]]) rfl rfl
      ⟨_, outs_rc hp (cell_eval hd), _, x, _, rfl, rfl, Or.inl ⟨rfl, le, out⟩⟩

end HairyCairoSpec.Refine
