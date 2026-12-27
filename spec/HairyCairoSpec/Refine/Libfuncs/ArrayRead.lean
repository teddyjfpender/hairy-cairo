import HairyCairoSpec.Refine.Libfuncs.Uint
import HairyCairoSpec.Refine.Libfuncs.Box
import HairyCairoSpec.Sierra.Libfuncs.Array

/-! # Reading arrays: `array_pop_front`, `array_snapshot_pop_front`, `array_len`

Upstream: `cairo-lang-sierra-to-casm-2.22.0/src/invocations/array.rs`.

`build_pop_front` (both forms), with the array `[start], [end]` as cells and `T` of `n` cells:

```
tempvar is_non_empty = arr_end - arr_start;      // [end] = [ap + 0] + [start], ap++
jump NonEmpty if is_non_empty != 0;              // jmp rel 4 if [ap - 1] != 0
jump Failure;                                    // jmp rel (T - j)
NonEmpty:
```

with outputs `[start] + n, [end]` and `[start]` (the box) on `NonEmpty`, and `[start], [end]` (the
snapshot form) or nothing (the consuming form) on `Failure`. It is `build_cell_eq`'s code
(`eqCode`) with `end` and `start` as the operands.

`build_array_len` for `T` of one cell: no code, the output `[end] - [start]`.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- The two cells of an array reference `[start], [end]`. -/
def RefExpr.asArray : RefExpr → Option (CellRef × CellRef)
  | [.deref a, .deref b] => some (a, b)
  | _ => none

theorem RefExpr.eval_asArray {mem : Memory} {s : Registers} {r : RefExpr} {ca cb : CellRef}
    {v : Value} (h : r.asArray = some (ca, cb)) (hv : r.eval mem s = some v) :
    ∃ x y, ca.read mem s = some x ∧ cb.read mem s = some y ∧ v = [x, y] := by
  unfold RefExpr.asArray at h
  split at h <;> cases h
  simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval] at hv
  cases hx : ca.read mem s <;> cases hy : cb.read mem s <;> simp [hx, hy] at hv
  exact ⟨_, _, rfl, rfl, hv.symm⟩

/-- Two dereferenced cells in one argument. -/
theorem inputPair {mem : Memory} {s : Registers} {r : RefExpr} {a b : CellRef}
    {rs : List RefExpr} {vs : List Value} (hr : r.asArray = some (a, b))
    (h : evalRefs mem s (r :: rs) = some vs) :
    ∃ x y xs, a.read mem s = some x ∧ b.read mem s = some y ∧
      evalRefs mem s rs = some xs ∧ vs = [x, y] :: xs := by
  obtain ⟨v, xs, hv, hxs, rfl⟩ := evalRefs_cons.mp h
  obtain ⟨x, y, hx, hy, rfl⟩ := RefExpr.eval_asArray hr hv
  exact ⟨x, y, xs, hx, hy, hxs, rfl⟩

/-- `array_pop_front<T>`, `array_snapshot_pop_front<T>`, `array_pop_front_consume<T>` (`consume`) for
`T` of `n` cells, specialised. -/
def arrayPopFrontImpl (n : Nat) (consume : Bool) (T : Int) (ins : List RefExpr) :
    Option Compiled :=
  match ins with
  | [r] => do
    let (sc, ec) ← r.asArray
    let j := Instr.size ⟨.assertEq ec (.binOp .add ⟨.ap, 0⟩ (.deref sc)), true⟩ + 2
    let code := eqCode ec (.deref sc) T
    if code.all Instr.valid then
      some ⟨code,
        [⟨.fallthrough, 1, 2, [[.binOp .add (sc.shift 1) (.imm n), .deref (ec.shift 1)],
          [.deref (sc.shift 1)]]⟩,
         ⟨.jump j (T - j), 1, 3,
          if consume then [] else [[.deref (sc.shift 1), .deref (ec.shift 1)]]⟩], 0, none⟩
    else none
  | _ => none

theorem arrayPopFrontImpl_sound {n : Nat} {consume : Bool} {T : Int} {ins : List RefExpr}
    {c : Compiled} (h : arrayPopFrontImpl n consume T ins = some c) :
    c.Implements (arrayPopFront n consume) ins := by
  unfold_impl arrayPopFrontImpl at h with ⟨⟨sc, ec⟩, hr, valid, rfl⟩
  refine Follow.implements (sem := fun _ => _) valid fun mem s vs e => ?_
  obtain ⟨_, _, harr, ⟨⟩, rfl⟩ := evalRefs_cons.mp e.inputs
  obtain ⟨y, x, hy, hx, rfl⟩ := RefExpr.eval_asArray hr harr
  refine eqCode_follow hx hy (fun ne => ?_) (fun eq => ?_)
  · exact Compiled.leaves 0 (outs := [[.binOp .add sc (.imm n), .deref ec], [.deref sc]]) rfl rfl
      ⟨[[y + Felt.ofNat' n, x], [y]],
        by simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hx, hy, Felt.ofInt_natCast],
        y, x, rfl, Or.inl ⟨rfl, ne.symm, rfl⟩⟩
  · refine Compiled.leaves 1 (steps := 3) (outs := if consume then [] else [[.deref sc, .deref ec]])
      (by cases consume <;> rfl) rfl
      ⟨if consume then [] else [[y, x]], ?_, y, x, rfl, Or.inr ⟨rfl, eq.symm, rfl⟩⟩
    cases consume
    · simp [evalRefs, RefExpr.eval, CellExpr.eval, hx, hy]
    · rfl

/-- `array_len<T>` for `T` of one cell, specialised: no code, the output `[end] - [start]`. -/
def arrayLenImpl (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [r] => do
    let (sc, ec) ← r.asArray
    some ⟨[], [⟨.fallthrough, 0, 0, [[.binOp .sub ec (.deref sc)]]⟩], 0, none⟩
  | _ => none

theorem arrayLenImpl_sound {ins : List RefExpr} {c : Compiled} (h : arrayLenImpl ins = some c) :
    c.Implements arrayLen ins := by
  unfold_impl arrayLenImpl at h with ⟨⟨sc, ec⟩, hr, rfl⟩
  rename_i r
  apply implements_of_noCode
  intro mem s vals hins _
  obtain ⟨v, vs, hv, ⟨⟩, rfl⟩ := evalRefs_cons.mp hins
  obtain ⟨y, x, hy, hx, rfl⟩ := RefExpr.eval_asArray hr hv
  exact ⟨[[x - y]], by simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, hx, hy],
    rfl, y, x, rfl, rfl⟩

end HairyCairoSpec.Refine
