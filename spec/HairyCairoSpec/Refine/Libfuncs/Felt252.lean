import HairyCairoSpec.Refine.Exec
import HairyCairoSpec.Sierra.Libfuncs.Felt252

/-! # `felt252` arithmetic and constants

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/felt252.rs`
(`build_felt252_op_with_var`, `build` for `Const`). These emit no instructions: the result is a
deferred cell expression `[a] op b` (or an immediate), materialised later by `store_temp`.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The field operation a `CellOp` denotes (`div` excluded). -/
def CellOp.fn : CellOp → Felt → Felt → Felt
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => fun _ _ => 0

/-- Upstream `build_felt252_op_with_var`: `a` must be `[c]`, `b` a cell or an immediate. -/
def felt252BinOpImpl (op : CellOp) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [ra, rb] => do
    let a ← ra.asDeref
    let b ← rb.asDerefOrImm
    if op = .div then none else
    pure ⟨[], [⟨.fallthrough, 0, 0, [[.binOp op a b]]⟩], 0, none⟩
  | _ => none

/-- Upstream `Felt252Concrete::Const`: an immediate. -/
def felt252ConstImpl (c : Int) (ins : List RefExpr) : Option Compiled :=
  if ins = [] then some ⟨[], [⟨.fallthrough, 0, 0, [[.imm c]]⟩], 0, none⟩ else none

theorem CellExpr.eval_binOp {mem : Memory} {s : Registers} {op : CellOp} (hop : op ≠ .div)
    (a : CellRef) (b : DerefOrImm) :
    (CellExpr.binOp op a b).eval mem s =
      (a.read mem s).bind fun x => (b.eval mem s).map (op.fn x) := by
  cases op <;> first | rfl | exact absurd rfl hop

theorem felt252BinOpImpl_sound {op : CellOp} {ins : List RefExpr} {c : Compiled}
    (h : felt252BinOpImpl op ins = some c) : c.Implements (felt252BinOp op.fn) ins := by
  unfold felt252BinOpImpl at h
  split at h
  · rename_i ra rb
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    split at h
    · cases h
    · rename_i hop
      simp only [Option.pure_def, Option.some.injEq] at h
      subst h
      apply implements_of_noCode
      intro mem s vals hvals _
      obtain ⟨va, vs, hva, hvs, rfl⟩ := evalRefs_cons.mp hvals
      obtain ⟨vb, vs', hvb, hvs', rfl⟩ := evalRefs_cons.mp hvs
      cases hvs'
      rw [RefExpr.eval_asDeref ha] at hva
      rw [RefExpr.eval_asDerefOrImm hb] at hvb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hva
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hvb
      refine ⟨[[op.fn x y]], ?_, rfl, x, y, rfl, rfl⟩
      simp [evalRefs, RefExpr.eval, CellExpr.eval_binOp hop, hx, hy]
  · cases h

theorem felt252ConstImpl_sound {c : Int} {ins : List RefExpr} {cc : Compiled}
    (h : felt252ConstImpl c ins = some cc) : cc.Implements (felt252Const c) ins := by
  unfold felt252ConstImpl at h
  split at h
  · rename_i hins
    cases h; subst hins
    apply implements_of_noCode
    intro mem s vals hvals hpre
    cases hpre
    exact ⟨[[Felt.ofInt c]], rfl, rfl, rfl, rfl⟩
  · cases h

/-- `const_as_immediate<C>` for a constant of several cells: no code, the immediates. -/
def constCellsImpl (cs : List Int) (ins : List RefExpr) : Option Compiled :=
  if ins = [] then some ⟨[], [⟨.fallthrough, 0, 0, [cs.map CellExpr.imm]⟩], 0, none⟩ else none

theorem eval_imms (mem : Memory) (s : Registers) :
    ∀ cs : List Int, RefExpr.eval mem s (cs.map CellExpr.imm) = some (cs.map Felt.ofInt)
  | [] => rfl
  | c :: cs => by
    simp only [RefExpr.eval, List.map_cons, List.mapM_cons, CellExpr.eval] at *
    have := eval_imms mem s cs
    simp only [RefExpr.eval] at this
    simp [this]

theorem constCellsImpl_sound {cs : List Int} {ins : List RefExpr} {cc : Compiled}
    (h : constCellsImpl cs ins = some cc) : cc.Implements (constCells cs) ins := by
  unfold constCellsImpl at h
  split at h
  · rename_i hins
    cases h; subst hins
    apply implements_of_noCode
    intro mem s vals hvals hpre
    cases hpre
    exact ⟨[cs.map Felt.ofInt], by simp [evalRefs, eval_imms], rfl, rfl, rfl⟩
  · cases h

end HairyCairoSpec.Refine
