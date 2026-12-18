import HairyCairoSpec.Refine.Libfuncs.Arith
import HairyCairoSpec.Refine.Libfuncs.Locals

/-! # Specialization at an immediate and unspent gas

The four constant field operations in cairo-lang-sierra-to-casm 2.19.6 (felt252.rs)
use the same lowering as an invocation whose second input is the constant expression.
The proof changes the arity of the Sierra relation and the CASM inputs together.

The no-builtin-token form of get_unspent_gas (gas.rs) returns two cells. The
first is the unmodified gas counter. Only the second incorporates the refund.
-/

namespace HairyCairoSpec.Sierra

/-- Specialize the last argument to a single constant cell in both the precondition and relation. -/
def LibfuncSem.atConst (sem : LibfuncSem) (k : Int) : LibfuncSem where
  branches := sem.branches
  pre vs := sem.pre (vs ++ [[Felt.ofInt k]])
  rel b vs := sem.rel b (vs ++ [[Felt.ofInt k]])

theorem LibfuncSem.atConst_det {sem : LibfuncSem} (h : sem.Deterministic) (k : Int) :
    (sem.atConst k).Deterministic :=
  fun vs => h (vs ++ [[Felt.ofInt k]])

/-- get_unspent_gas for a constant refund from verifier-supplied metadata. -/
def unspentGas (k : Nat) : LibfuncSem where
  branches := 1
  pre ins := ∃ g, ins = [[g]]
  rel b ins outs := b = 0 ∧ ∃ g, ins = [[g]] ∧ outs = [[g], [g + Felt.ofNat' k]]

theorem unspentGas_det (k : Nat) : (unspentGas k).Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, g, rfl, rfl⟩ ⟨rfl, g', h, rfl⟩
  simp_all

end HairyCairoSpec.Sierra

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

theorem evalRefs_append_single {mem : Memory} {s : Registers} {ins : List RefExpr}
    {vs : List Value} {r : RefExpr} {v : Value}
    (h : evalRefs mem s ins = some vs) (hr : r.eval mem s = some v) :
    evalRefs mem s (ins ++ [r]) = some (vs ++ [v]) := by
  induction ins generalizing vs with
  | nil =>
    cases h
    exact evalRefs_cons.mpr ⟨v, [], hr, rfl, rfl⟩
  | cons a as ih =>
    obtain ⟨x, xs, hx, hxs, rfl⟩ := evalRefs_cons.mp h
    exact evalRefs_cons.mpr ⟨x, _, hx, ih hxs, rfl⟩

theorem Compiled.Implements.atConst {c : Compiled} {sem : LibfuncSem} {ins : List RefExpr}
    {k : Int} (h : c.Implements sem (ins ++ [[.imm k]])) :
    c.Implements (sem.atConst k) ins := by
  intro mem s t n vs hs run exit
  have hv : evalRefs mem s (ins ++ [[.imm k]]) = some (vs ++ [[Felt.ofInt k]]) :=
    evalRefs_append_single hs.inputs rfl
  exact h mem s t n _ ⟨hs.loaded, hs.pcBound, hs.apBound, hs.exitsOutside, hv,
    hs.typed, hs.rc, hs.total⟩ run exit

/-- The constant field operations. The division equation has a unique solution. -/
def feltOpConst (op : CellOp) (k : Int) : LibfuncSem :=
  (if op = .div then felt252Div else felt252BinOp op.fn).atConst k

/-- Pass the immediate as the second reference of the binary implementation. -/
def feltOpConstImpl (op : CellOp) (k : Int) (ins : List RefExpr) : Option Compiled :=
  if op = .div then felt252DivImpl (ins ++ [[.imm k]])
  else felt252BinOpImpl op (ins ++ [[.imm k]])

theorem feltOpConstImpl_sound {op : CellOp} {k : Int} {ins : List RefExpr} {c : Compiled}
    (h : feltOpConstImpl op k ins = some c) : c.Implements (feltOpConst op k) ins := by
  unfold feltOpConstImpl at h
  unfold feltOpConst
  split <;> simp_all only [↓reduceIte]
  · exact (felt252DivImpl_sound h).atConst
  · exact (felt252BinOpImpl_sound h).atConst

theorem feltOpConst_div_det (k : Int) : (feltOpConst .div k).Deterministic :=
  LibfuncSem.atConst_det felt252Div_det k

theorem feltOpConst_div_constrained {k : Int} {ins : List RefExpr} {c : Compiled}
    (h : feltOpConstImpl .div k ins = some c) : c.HintsConstrained (feltOpConst .div k) ins :=
  hintsConstrained (feltOpConst_div_det k) (feltOpConstImpl_sound h)

/-- Preserve the counter and return a second reference for the total, with zero folded. -/
def unspentGasImpl (k : Nat) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => r.asDeref.map fun c =>
    ⟨[], [⟨.fallthrough, 0, 0, [[.deref c], [addWithConst c k]]⟩], 0, none⟩
  | _ => none

theorem eval_addWithConst {mem : Memory} {s : Registers} {c : CellRef} {x : Felt}
    (h : c.read mem s = some x) (k : Nat) :
    (addWithConst c k).eval mem s = some (x + Felt.ofNat' k) := by
  unfold addWithConst
  split
  · rename_i hk
    subst hk
    rw [show Felt.ofNat' 0 = 0 by decide]
    simp [CellExpr.eval, h]
  · simp [CellExpr.eval, DerefOrImm.eval, h, Felt.ofInt_natCast]

theorem unspentGasImpl_sound {k : Nat} {ins : List RefExpr} {c : Compiled}
    (h : unspentGasImpl k ins = some c) : c.Implements (unspentGas k) ins := by
  unfold unspentGasImpl at h
  split at h
  case h_2 => cases h
  obtain ⟨cell, hcell, rfl⟩ := Option.map_eq_some_iff.mp h
  apply implements_of_noCode
  intro mem s vals hvals _
  obtain ⟨v, vs, hv, hvs, rfl⟩ := evalRefs_cons.mp hvals
  cases hvs
  rw [RefExpr.eval_asDeref hcell] at hv
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hv
  refine ⟨[[g], [g + Felt.ofNat' k]], ?_, rfl, g, rfl, rfl⟩
  simp [evalRefs, RefExpr.eval, eval_addWithConst hg]
  simp [CellExpr.eval, hg]

end HairyCairoSpec.Refine
