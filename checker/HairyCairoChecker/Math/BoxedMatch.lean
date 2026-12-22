import HairyCairoChecker.Math.HeapRelation

/-! # Match on a boxed enum, generic over the variant widths

`enum_boxed_match<E>`. The selector is read from the first cell of the box.
Branch `k` is the variant whose selector is stored there, and the result is
the box of its payload: the address after the selector and the padding.
Domain: the cell holds a selector of some variant. Nothing is claimed about
the payload's type, the padding or who owns the box.
-/

namespace HairyCairoChecker.Math.BoxedMatch

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/boxed-match/v1"

/-- Variant widths and the displacements in the jump table. -/
structure Shape where
  /-- Cells of each variant. -/
  sizes : List Nat
  /-- Table entries read from the program, used for three or more variants. -/
  table : List Int
  deriving DecidableEq, Repr

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .boxedEnum sizes table => some ⟨sizes, table⟩
  | _ => none

/-- Inhabited, with selectors that do not wrap. -/
def Legal (l : Shape) : Prop := 0 < l.sizes.length ∧ l.sizes.length < 2 ^ 30

instance (l : Shape) : Decidable (Legal l) := by unfold Legal; infer_instance

/-- The family record. -/
def relation : HeapRelation where
  key := "boxedMatch"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["enum_boxed_match"]
  names := fun _ => ["enum_boxed_match"]
  arity := fun _ => 1
  select := select
  Legal := Legal
  legal := fun _ => inferInstance
  impl := fun l => .boxedEnum l.sizes l.table
  sem := fun l => boxedEnum l.sizes
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  sample := fun l legal =>
    ⟨fun _ => some (variantTag l.sizes.length 0), [[0]], 0, _, ⟨0, rfl, 0, legal.1, rfl⟩,
      0, rfl, legal.1, rfl, rfl⟩
  answer := fun l H fresh xs => Executable.step ⟨H, 0⟩ fresh (.boxedEnum l.sizes l.table) xs
  total := fun l _ H xs b ys _ rel => by
    obtain ⟨p, rfl, small, tag, _⟩ := rel
    exact ⟨0, Executable.boxed_total ⟨H, 0⟩ 0 l.table small tag⟩
  Law := fun l H xs b ys => (boxedEnum l.sizes H).rel b xs ys
  law := fun _ _ _ _ _ _ rel => rel

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- The stored selector determines branch and result. -/
theorem exact (l : Shape) (legal : Legal l) (H : Heap) : (relation.sem l H).Deterministic :=
  boxedEnum_det l.sizes legal.2 H

open Direct (slot)

/-- A single variant is found without code. -/
theorem witness_one : HeapRelation.Realized relation (Shape.mk [2] []) [[100]] := by
  derive_heap_frame (.boxedEnum [2] []) on [slot 0] cells [(50, 100)]
    to ⟨1, 60, 50⟩ steps 0 typed ⟨100, rfl, 0, by decide, by decide +kernel⟩

/-- The second of two variants. -/
theorem witness_two : HeapRelation.Realized relation (Shape.mk [2, 1] [0]) [[100]] := by
  derive_heap_frame (.boxedEnum [2, 1] [0]) on [slot 0] cells [(50, 100), (60, 1), (100, 1)]
    to ⟨1001, 61, 50⟩ steps 2 typed ⟨100, rfl, 1, by decide, by decide +kernel⟩

end HairyCairoChecker.Math.BoxedMatch
