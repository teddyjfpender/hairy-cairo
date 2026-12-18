import HairyCairoSpec.Sierra.Libfuncs.BoxedEnum
import HairyCairoSpec.Sierra.Libfuncs.Narrow

/-! # Sierra 1.10 enum matching

The layout and variant selectors are shared with the older enum libfuncs.
The match can consume a value, its snapshot, or a box around either one.
Snapshots preserve the representation of the payload.
-/

namespace HairyCairoSpec.Sierra

/-- No execution can return from a match on an empty enum. The precondition
intentionally permits even ill-typed values, so the proof requires a real trap. -/
def emptyEnum : LibfuncSem where
  branches := 0
  pre _ := True
  rel _ _ _ := False

/-- Branch, payload and selector relation, determined only by the Sierra types. -/
def enumMatchV2 : Bool → List Nat → HeapSem
  | _, [] => fun _ => emptyEnum
  | true, sizes => boxedEnum sizes
  | false, [a] => fun _ => enumMatchOne a
  | false, [a, b] => fun _ => enumMatch2 (max a b) a b
  | false, sizes => fun _ => enumMatchN (sizes.foldl max 0) sizes

theorem enumMatchV2_det (boxed : Bool) (sizes : List Nat) (bound : sizes.length < 2 ^ 30)
    (H : Heap) : (enumMatchV2 boxed sizes H).Deterministic := by
  unfold enumMatchV2
  split
  · intro _ _ _ _ _ _ absurd
    exact False.elim absurd
  · exact boxedEnum_det _ bound _
  · exact enumMatchOne_det _
  · exact enumMatch2_det _ _ _
  · exact enumMatchN_det _ _ (by omega)

end HairyCairoSpec.Sierra
