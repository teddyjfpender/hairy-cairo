import HairyCairoSpec.Sierra.Types

/-! # Libfunc semantics

A libfunc is specified as a relation between its input cells and, for each branch, its output
cells. Implementations (CASM code) are then proved to refine that relation
(`Refine/SierraCasm.lean`). One directory per generic libfunc under `libfuncs/` names the Lean
module that holds its relation and proof.
-/

namespace HairyCairoSpec.Sierra

/-- The semantics of a libfunc: for each branch, which input/output pairs are allowed. -/
structure LibfuncSem where
  /-- Number of branches. -/
  branches : Nat
  /-- `rel b ins outs`: branch `b` may map `ins` to `outs`. -/
  rel : Fin branches → List Felt → List Felt → Prop

/-- `felt252_add`: one branch, `c = a + b`. -/
def felt252Add : LibfuncSem where
  branches := 1
  rel := fun _ ins outs => ∃ a b, ins = [a, b] ∧ outs = [a + b]

/-- `felt252_sub`: one branch, `c = a - b`. -/
def felt252Sub : LibfuncSem where
  branches := 1
  rel := fun _ ins outs => ∃ a b, ins = [a, b] ∧ outs = [a - b]

/-- `felt252_mul`: one branch, `c = a * b`. -/
def felt252Mul : LibfuncSem where
  branches := 1
  rel := fun _ ins outs => ∃ a b, ins = [a, b] ∧ outs = [a * b]

/-- `u128_overflowing_add` (ignoring the range-check pointer): branch 0 = no overflow,
branch 1 = overflow, result wraps modulo `2^128`. -/
def u128OverflowingAdd : LibfuncSem where
  branches := 2
  rel := fun b ins outs => ∃ x y : Felt, ins = [x, y] ∧ x.val < 2 ^ 128 ∧ y.val < 2 ^ 128 ∧
    match b.val with
    | 0 => x.val + y.val < 2 ^ 128 ∧ outs = [Felt.ofNat' (x.val + y.val)]
    | _ => 2 ^ 128 ≤ x.val + y.val ∧ outs = [Felt.ofNat' (x.val + y.val - 2 ^ 128)]

end HairyCairoSpec.Sierra
