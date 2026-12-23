import HairyCairoSpec.Refine.Libfuncs.Control
import HairyCairoSpec.Refine.Libfuncs.Arith
import HairyCairoSpec.Refine.Libfuncs.Locals

/-! # Specialization at an immediate and unspent gas

The four constant field operations in cairo-lang-sierra-to-casm 2.22.0 (felt252.rs)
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

/-! ## Executions for scalar comparisons, division, products and embeddings

The same concrete builders serve both signed and unsigned integers.
The temporary holds a difference or a quotient as required by the instruction.
-/
namespace HairyCairoSpec.Refine.ScalarWitness

open HairyCairoSpec.Casm LocalWitness

/-- Disjoint code, inputs and one temporary. Cells outside this layout hold zero. -/
private def frame (code : List Instr) (x y tmp : Felt) : Memory := fun i =>
  some (if i = 10 then x else if i = 11 then y else if i = 12 then tmp
    else Felt.ofInt ((wordsOf code)[i]?.getD 0))

private theorem frame_loaded {code : List Instr} {x y tmp : Felt} (short : (wordsOf code).length ≤ 10) :
    Loaded (frame code x y tmp) plain.pc (wordsOf code) := by
  intro i hi
  simp [frame, plain, show i ≠ 10 by omega, show i ≠ 11 by omega, show i ≠ 12 by omega,
    List.getElem?_eq_getElem hi]

private def equalityCode := eqCode ⟨.fp, 0⟩ (.deref ⟨.fp, 1⟩) 1000

private theorem sub_plus (x y : Felt) : x - y + y = x := by
  apply Fin.ext
  rw [Felt.val_add, Felt.val_sub, Nat.mod_add_mod, Nat.add_right_comm,
    Nat.sub_add_cancel (Nat.le_of_lt y.isLt), Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]

private theorem subtract_step (x y : Felt) :
    Step (frame equalityCode x y (x - y)) plain ⟨1, 13, 10⟩ := by
  refine Step.mk (w := Felt.ofInt (wordsOf equalityCode)[0])
    (i := equalityCode[0].repr.1) (o := ⟨x, x - y, y, some (x - y + y)⟩)
    (dstA := 10) (op0A := 12) (op1A := 11) rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl
    (congrArg some (sub_plus x y)) rfl rfl rfl
  all_goals rfl

private theorem compare_step (x y : Felt) :
    Step (frame equalityCode x y (x - y)) ⟨1, 13, 10⟩ ⟨if x - y = 0 then 3 else 5, 13, 10⟩ := by
  refine Step.mk (w := Felt.ofInt (wordsOf equalityCode)[1])
    (i := equalityCode[1].repr.1) (o := ⟨x - y, 0, Felt.ofNat' 4, none⟩)
    (dstA := 12) (op0A := 9) (op1A := 2) rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl
    trivial rfl rfl rfl
  all_goals rfl

private theorem jump_step (x y : Felt) :
    Step (frame equalityCode x y (x - y)) ⟨3, 13, 10⟩ ⟨1000, 13, 10⟩ := by
  refine Step.mk (w := Felt.ofInt (wordsOf equalityCode)[3])
    (i := equalityCode[2].repr.1) (o := ⟨0, 0, Felt.ofNat' 997, some (Felt.ofNat' 997)⟩)
    (dstA := 9) (op0A := 9) (op1A := 4) rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl
    trivial rfl rfl rfl
  all_goals rfl

private theorem constructPlain {rs : List RefExpr} {xs : List Sierra.Value} {c : Compiled}
    (x y tmp : Felt)
    (short : (wordsOf c.code).length ≤ 10)
    (outside : ∀ br ∈ c.branches, ¬ InRange plain.pc c.size (br.exit.pc plain.pc c.size))
    (inputs : evalRefs (frame c.code x y tmp) plain rs = some xs)
    (rc : c.rcBase = none)
    (trace : ∃ t n, RunIn (frame c.code x y tmp) (InRange plain.pc c.size) n plain t ∧
        ¬ InRange plain.pc c.size t.pc) : ConstructedAt plain c rs xs := by
  obtain ⟨t, n, run, exited⟩ := trace
  exact ⟨_, t, n, run, exited, fun _ pre =>
    ⟨frame_loaded short, by decide, by decide, outside, inputs, pre, by simp [RcHyp, rc], fun _ => rfl⟩⟩

/-- Both equal and unequal paths have a VM trace for arbitrary field cells. -/
theorem equality_constructed (x y : Felt) :
    ∃ c, uintEqImpl 1000 unary = some c ∧ ConstructedAt plain c unary [[x], [y]] := by
  refine ⟨_, rfl, constructPlain x y (x - y) ?_ ?_ rfl rfl ?_⟩
  · decide
  · decide
  · have compare := compare_step x y
    by_cases h : x - y = 0
    · rw [ite_eq_left h] at compare
      exact ⟨⟨1000, 13, 10⟩, 3, .step (by decide) (subtract_step x y)
        (.step (by decide) compare (.step (by decide) (jump_step x y) (.done _))), by decide⟩
    · rw [ite_eq_right h] at compare
      exact ⟨⟨5, 13, 10⟩, 2, .step (by decide) (subtract_step x y)
        (.step (by decide) compare (.done _)), by decide⟩

private def zeroCode : List Instr := [⟨.jnz (.imm 1000) ⟨.fp, 0⟩, false⟩]

private theorem zero_step (x : Felt) :
    Step (frame zeroCode x 0 0) plain ⟨if x = 0 then 2 else 1000, 12, 10⟩ := by
  refine Step.mk (w := Felt.ofInt (wordsOf zeroCode)[0])
    (i := zeroCode[0].repr.1) (o := ⟨x, 0, Felt.ofNat' 1000, none⟩)
    (dstA := 10) (op0A := 9) (op1A := 1) rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl
    trivial rfl rfl rfl
  all_goals rfl

theorem zero_constructed (x : Felt) :
    ∃ c, felt252IsZeroImpl 1000 (unary.take 1) = some c ∧
      ConstructedAt plain c (unary.take 1) [[x]] := by
  refine ⟨_, rfl, constructPlain x 0 0 ?_ ?_ rfl rfl ?_⟩
  · decide
  · decide
  · refine ⟨_, 1, .step (by decide) (zero_step x) (.done _), ?_⟩
    split <;> decide

private def divCode := [felt252DivInstr ⟨.fp, 0⟩ (.deref ⟨.fp, 1⟩)]

/-- The sole division instruction checks [fp] = [ap] * [fp+1].
The typed caller supplies the quotient equation for its nonzero denominator. -/
theorem quotient_constructed (x y q : Felt) (eq : q * y = x) :
    ∃ c, felt252DivImpl unary = some c ∧ ConstructedAt plain c unary [[x], [y]] := by
  have step : Step (frame divCode x y q) plain ⟨1, 13, 10⟩ := by
    refine Step.mk (w := Felt.ofInt (wordsOf divCode)[0])
      (i := divCode[0].repr.1) (o := ⟨x, q, y, some (q * y)⟩)
      (dstA := 10) (op0A := 12) (op1A := 11) rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl
      (congrArg some eq) rfl rfl rfl
    all_goals rfl
  exact ⟨_, rfl, constructPlain x y q (by decide) (by decide) rfl rfl
    ⟨_, 1, .step (by decide) step (.done _), by decide⟩⟩

private def immediateCode (k : Int) := [felt252DivInstr ⟨.fp, 0⟩ (.imm k)]

/-- A constant operand occupies no frame slot. Division reads its second word
directly as the multiplier and asserts the product at the original input. -/
theorem immediate_constructed (op : CellOp) (k : Int) (x : Felt)
    (division : op = .div → ∃ q, q * Felt.ofInt k = x) :
    ∃ c, feltOpConstImpl op k (unary.take 1) = some c ∧
      ConstructedAt plain c (unary.take 1) [[x]] := by
  cases op
  case div =>
    obtain ⟨q, eq⟩ := division rfl
    have step : Step (frame (immediateCode k) x 0 q) plain ⟨2, 13, 10⟩ := by
      -- Only the header is independent of k. The fetch is checked against
      -- the actual image, and address 1 must contain the declared literal.
      refine Step.mk (w := Felt.ofInt (wordsOf (immediateCode 1))[0])
        (i := (immediateCode 1)[0].repr.1) (o := ⟨x, q, Felt.ofInt k, some (q * Felt.ofInt k)⟩)
        (dstA := 10) (op0A := 12) (op1A := 1) rfl rfl trivial ?_ ?_ rfl rfl ?_ rfl rfl
        (congrArg some eq) rfl rfl rfl
      all_goals rfl
    refine ⟨_, rfl, constructPlain x 0 q ?_ ?_ rfl rfl ⟨_, 1, .step ?_ step (.done _), ?_⟩⟩
    all_goals exact of_decide_eq_true rfl
  all_goals
    refine ⟨_, rfl, constructPlain x 0 0 ?_ ?_ rfl rfl ⟨plain, 0, .done _, ?_⟩⟩
    all_goals exact of_decide_eq_true rfl

/-- Wide products and embeddings are deferred. Their output references
are read from the initial frame without executing an instruction. -/
theorem wide_constructed (x y : Felt) :
    ∃ c, uintWideMulImpl unary = some c ∧ ConstructedAt plain c unary [[x], [y]] :=
  ⟨_, rfl, constructPlain x y 0 (by decide) (by decide) rfl rfl ⟨plain, 0, .done _, by decide⟩⟩

/-- Every ordinary field binary operation is a deferred expression on two frame cells. -/
theorem field_constructed (op : CellOp) (ordinary : op ≠ .div) (x y : Felt) :
    ∃ c, felt252BinOpImpl op unary = some c ∧ ConstructedAt plain c unary [[x], [y]] := by
  cases op
  case div => contradiction
  all_goals exact ⟨_, rfl, constructPlain x y 0 (by decide) (by decide) rfl rfl
    ⟨plain, 0, .done _, by decide⟩⟩

theorem passthrough_constructed (x : Felt) :
    ∃ c, passthroughImpl (unary.take 1) = some c ∧ ConstructedAt plain c (unary.take 1) [[x]] :=
  ⟨_, rfl, constructPlain x 0 0 (by decide) (by decide) rfl rfl ⟨plain, 0, .done _, by decide⟩⟩

end HairyCairoSpec.Refine.ScalarWitness
