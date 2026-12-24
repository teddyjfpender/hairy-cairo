import HairyCairoChecker.Math.HeapRelation
import HairyCairoChecker.Math.CurvePoint

/-! # The curve accumulator and its offset box

* `ec_state_init`: a point on the curve that is also stored in the returned box;
* `ec_state_add_mul`: one record of the curve builtin on accumulator, point
  and scalar, returning its two result cells and the unchanged box;
* `ec_state_try_finalize_nz`: subtract the boxed point by the secant formula,
  or the second branch exactly when both points coincide. Domain: distinct
  abscissae or equal points, all on the curve.

The random choice of the initial point, a fresh box and the builtin's own
arithmetic are not claimed. The checker reports `external_random` and
`external_air` at these statements.
-/

namespace HairyCairoChecker.Math.Accumulator

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/curve-accumulator/v1"

/-- The three operations. -/
inductive Shape where
  /-- Start from a hinted point. -/
  | init
  /-- Scalar multiplication by the builtin. -/
  | addMul
  /-- Remove the initial point. -/
  | finalize
  deriving DecidableEq, Repr

/-- Generic name of each shape. -/
def names : Shape → List String
  | .init => ["ec_state_init"]
  | .addMul => ["ec_state_add_mul"]
  | .finalize => ["ec_state_try_finalize_nz"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .init => .ecInit
  | .addMul => .ecAddMul
  | .finalize => .ecFinalize

/-- Sierra relation. -/
def sem : Shape → HeapSem
  | .init => Curve.init
  | .addMul => Curve.addMul
  | .finalize => Curve.finalize

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .ecInit => some .init
  | .ecAddMul => some .addMul
  | .ecFinalize => some .finalize
  | _ => none

instance (x y : Felt) : Decidable (Curve.On x y) := by unfold Curve.On; infer_instance

/-- The two coordinates stored in a box. -/
private def point (H : Heap) (p : Felt) : Option {uv : Felt × Felt // H.Cells p.val [uv.1, uv.2]} := do
  let u ← H p.val
  let v ← H (p.val + 1)
  if h : H.Cells p.val [u, v] then some ⟨(u, v), h⟩ else none

private theorem point_total {H : Heap} {p u v : Felt} (h : H.Cells p.val [u, v]) :
    point H p = some ⟨(u, v), h⟩ := by
  unfold point
  simp only [h.1, h.2.1, Option.bind_eq_bind, Option.bind_some]
  rw [dite_eq_left_of_eq_true (eq_true h)]

private def begin (H : Heap) (p : Felt) : Option (Executable.Witness (Curve.init H) []) := do
  let uv ← point H p
  if on : Curve.On uv.val.1 uv.val.2 then
    some ⟨0, [[uv.val.1, uv.val.2, p]], rfl, ⟨rfl, rfl, _, _, _, rfl, on, uv.property⟩⟩
  else none

private def multiply (H : Heap) (r u v p k x y : Felt) :
    Option (Executable.Witness (Curve.addMul H) [[r], [u, v, p], [k], [x, y]]) := do
  match ← Cells.record .ecOp H r [u, v, x, y, k] with
  | ⟨[a, b], h⟩ => some ⟨0, [[r + Felt.ofNat' 7], [a, b, p]], ⟨r, u, v, p, k, x, y, rfl⟩,
      ⟨rfl, r, u, v, p, k, x, y, a, b, rfl, rfl, h⟩⟩
  | _ => none

private def finish (H : Heap) (x y p : Felt) :
    Option (Executable.Witness (Curve.finalize H) [[x, y, p]]) := do
  let uv ← point H p
  if on : Curve.On x y ∧ Curve.On uv.val.1 uv.val.2 then
    if same : x = uv.val.1 ∧ y = uv.val.2 then
      some ⟨1, [], ⟨x, y, p, _, _, rfl, on.1, uv.property, on.2⟩,
        ⟨x, y, p, _, _, rfl, uv.property, .inr ⟨rfl, rfl, same⟩⟩⟩
    else
      match sum : Curve.secant x y uv.val.1 (0 - uv.val.2) with
      | some (a, b) =>
        if ok : x ≠ uv.val.1 ∧ Curve.On a b then
          some ⟨0, [[a, b]], ⟨x, y, p, _, _, rfl, on.1, uv.property, on.2⟩,
            ⟨x, y, p, _, _, rfl, uv.property, .inl ⟨rfl, a, b, rfl, ok.1, sum, ok.2⟩⟩⟩
        else none
      | none => none
  else none

/-- Read the box or the builtin record. The extra value is the box of a new accumulator. -/
def answer : (l : Shape) → (H : Heap) → Felt → (xs : List Value) →
    Option (Executable.Witness (sem l H) xs)
  | .init, H, fresh, [] => begin H fresh
  | .addMul, H, _, [[r], [u, v, p], [k], [x, y]] => multiply H r u v p k x y
  | .finalize, H, _, [[x, y, p]] => finish H x y p
  | _, _, _, _ => none

private theorem total (l : Shape) (H : Heap) (vs : List Value) (b : Nat) (ws : List Value)
    (pre : (sem l H).pre vs) (rel : (sem l H).rel b vs ws) :
    ∃ fresh, (answer l H fresh vs).isSome := by
  cases l with
  | init =>
    obtain ⟨_, rfl, x, y, p, _, on, stored⟩ := rel
    refine ⟨p, ?_⟩
    change (begin H p).isSome
    unfold begin
    rw [point_total stored]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [dite_eq_left_of_eq_true (eq_true on)]
    rfl
  | addMul =>
    obtain ⟨_, r, u, v, p, k, x, y, a, c, rfl, _, stored⟩ := rel
    refine ⟨0, ?_⟩
    change (multiply H r u v p k x y).isSome
    unfold multiply
    obtain ⟨⟨ys, h⟩, found⟩ := Option.isSome_iff_exists.mp (Cells.record_total stored)
    rw [found]
    match ys, h with
    | [_, _], _ => rfl
    | [], h => cases h.2.1
    | [_], h => cases h.2.1
    | _ :: _ :: _ :: _, h => cases h.2.1
  | finalize =>
    obtain ⟨x, y, p, u, v, rfl, left, stored, right⟩ := pre
    obtain ⟨x', y', p', u', v', e, stored', cases⟩ := rel
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    cases stored.1.symm.trans stored'.1
    cases stored.2.1.symm.trans stored'.2.1
    refine ⟨0, ?_⟩
    change (finish H x y p).isSome
    unfold finish
    rw [point_total stored]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [dite_eq_left_of_eq_true (eq_true ⟨left, right⟩)]
    split
    · rfl
    · next differ =>
      rcases cases with ⟨_, a, c, _, apart, sum, on⟩ | ⟨_, _, same⟩
      · split
        · next found =>
          cases sum.symm.trans found
          rw [dite_eq_left_of_eq_true (eq_true ⟨apart, on⟩)]
          rfl
        · next missing => cases sum.symm.trans missing
      · exact absurd same differ

open CurvePoint (gx gy dx dy)

private def boxed : Heap := fun a => if a = 100 then some gx else if a = 101 then some gy else some 0

private theorem boxed_cells : boxed.Cells (100 : Felt).val [gx, gy] := ⟨rfl, rfl, trivial⟩

private theorem on_g : Curve.On gx gy := by decide +kernel

/-- The family record. -/
def relation : HeapRelation where
  key := "accumulator"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["ec_state_init", "ec_state_add_mul", "ec_state_try_finalize_nz"]
  names := names
  arity := fun _ => 0
  select := select
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  sample := fun l _ => by
    cases l with
    | init => exact ⟨boxed, [], 0, _, rfl, rfl, rfl, gx, gy, 100, rfl, on_g, boxed_cells⟩
    | addMul =>
      exact ⟨fun _ => some 0, [[0], [0, 0, 0], [0], [0, 0]], 0, _, ⟨0, 0, 0, 0, 0, 0, 0, rfl⟩, rfl,
        0, 0, 0, 0, 0, 0, 0, 0, 0, rfl, rfl, rfl, rfl, 0, 0, by decide, by decide,
        ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩, ⟨rfl, rfl, trivial⟩⟩
    | finalize =>
      exact ⟨boxed, [[gx, gy, 100]], 1, _, ⟨gx, gy, 100, gx, gy, rfl, on_g, boxed_cells, on_g⟩,
        gx, gy, 100, gx, gy, rfl, boxed_cells, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
  answer := answer
  total := fun l _ H xs b ys pre rel => total l H xs b ys pre rel
  Law := fun l H xs b ys => (sem l H).rel b xs ys
  law := fun _ _ _ _ _ _ rel => rel

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

open Direct (slot slots)

private def state : RefExpr := [.deref ⟨.fp, 0⟩, .deref ⟨.fp, 1⟩, .deref ⟨.fp, 2⟩]

/-- The generator in the box at 300. -/
theorem witness_init : HeapRelation.Realized relation Shape.init [] := by
  derive_heap_frame .ecInit on []
    cells [(60, gy * gy), (61, gx * gx), (62, gx * gx * gx), (63, gx + Felt.ofInt Curve.beta),
      (64, gx), (65, gy), (66, 300), (300, gx), (301, gy)]
    to ⟨9, 67, 50⟩ steps 7 typed rfl

/-- Operands in the builtin's order. The last two cells are the segment's. -/
theorem witness_add_mul :
    HeapRelation.Realized relation Shape.addMul [[200], [3, 4, 90], [7], [5, 6]] := by
  derive_heap_frame .ecAddMul on [slot 0, [.deref ⟨.fp, 1⟩, .deref ⟨.fp, 2⟩, .deref ⟨.fp, 3⟩], slot 4, slots 5]
    cells [(50, 200), (51, 3), (52, 4), (53, 90), (54, 7), (55, 5), (56, 6), (200, 3), (201, 4),
      (202, 5), (203, 6), (204, 7), (205, 77), (206, 78)]
    to ⟨6, 60, 50⟩ steps 5 typed ⟨200, 3, 4, 90, 7, 5, 6, rfl⟩

/-- An accumulator equal to its boxed initial point has no finite result. -/
theorem witness_finalize_zero :
    HeapRelation.Realized relation Shape.finalize [[gx, gy, 300]] := by
  derive_heap_frame .ecFinalize on [state]
    cells [(50, gx), (51, gy), (52, 300), (60, gx), (61, gy), (300, gx), (301, gy)]
    to ⟨1001, 63, 50⟩ steps 6 typed ⟨gx, gy, 300, gx, gy, rfl, on_g, ⟨rfl, rfl, trivial⟩, on_g⟩

end HairyCairoChecker.Math.Accumulator
