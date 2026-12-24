import HairyCairoChecker.Math.Relation

/-! # Array slices, back pops, group pops, tuple spans and boxed fields, generic over widths

`array_slice<T>`, `array_snapshot_pop_back<T>`, `array_snapshot_multi_pop_front<T>`,
`array_snapshot_multi_pop_back<T>`, `span_from_tuple<T>`, `tuple_from_span<T>`
and `struct_boxed_deconstruct<S>`.
The registry reads the width `n` of the first type argument from the
program's size table. Each row states pointer arithmetic on the two-cell
descriptor `[a, b]` only:

* slice at `i` of length `len`: `[a + i*n, a + (i+len)*n]` under the in-range
  condition of the relation, one range check;
* back pop: `[a, b - n]` and a box at `b - n` exactly when `a ≠ b`;
* group pop of `n` cells at either end exactly when `a + n ≤ b`, for ordered
  descriptors below `2^64`, one range check;
* a boxed tuple at `a` as the span `[a, a + n]`, and back exactly when
  `b - a = n`;
* a boxed structure at `a` with member widths `n0, n1, ...` as the boxes
  `a, a + n0, a + n0 + n1, ...`.

No claim is made about segment contents, ownership or whether the
descriptor is well formed.
-/

namespace HairyCairoChecker.Math.ArraySpan

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/array-span/v1"

/-- The operation and the width chosen by the registry. -/
inductive Shape where
  /-- Checked subrange. -/
  | slice (n : Nat)
  /-- Pop the last element. -/
  | popBack (n : Nat)
  /-- Pop a group of `n` cells at one end. -/
  | group (back : Bool) (n : Nat)
  /-- Span of a boxed tuple. -/
  | span (n : Nat)
  /-- Boxed tuple of a span with the exact length. -/
  | tuple (n : Nat)
  /-- Boxes of the members of a boxed structure. -/
  | fields (sizes : List Nat)
  deriving DecidableEq, Repr

/-- Generic names admitted for each shape. -/
def names : Shape → List String
  | .slice _ => ["array_slice"]
  | .popBack _ => ["array_snapshot_pop_back"]
  | .group false _ => ["array_snapshot_multi_pop_front"]
  | .group true _ => ["array_snapshot_multi_pop_back"]
  | .span _ => ["span_from_tuple"]
  | .tuple _ => ["tuple_from_span"]
  | .fields _ => ["struct_boxed_deconstruct"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .slice n => .arraySlice n
  | .popBack n => .arrayPopBack n
  | .group back n => .multiPop back n
  | .span n => .spanFromTuple n
  | .tuple n => .tupleFromSpan n
  | .fields sizes => .boxedStruct sizes

/-- Sierra relation. -/
def sem : Shape → LibfuncSem
  | .slice n => arraySlice n
  | .popBack n => arrayPopBack n
  | .group back n => multiPop back n
  | .span n => spanFromTuple n
  | .tuple n => tupleFromSpan n
  | .fields sizes => boxedStruct sizes

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .arraySlice n => some (.slice n)
  | .arrayPopBack n => some (.popBack n)
  | .multiPop back n => some (.group back n)
  | .spanFromTuple n => some (.span n)
  | .tupleFromSpan n => some (.tuple n)
  | .boxedStruct sizes => some (.fields sizes)
  | _ => none

/-- The builder of a group pop needs `0 < n < 2^32`. -/
def Legal : Shape → Prop
  | .group _ n => 0 < n ∧ n < 2 ^ 32
  | _ => True

instance (l : Shape) : Decidable (Legal l) := by
  cases l <;> unfold Legal <;> infer_instance

private theorem det (l : Shape) : (sem l).Deterministic := by
  cases l with
  | slice n => exact arraySlice_det n
  | group back n => exact multiPop_det back n
  | popBack n =>
    rintro vs b b' ws ws' - ⟨x, y, rfl, h⟩ ⟨x', y', e, h'⟩
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases h with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;> rcases h' with ⟨rfl, c', rfl⟩ | ⟨rfl, c', rfl⟩ <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd c c' | exact absurd c' c
  | span n =>
    rintro vs b b' ws ws' - ⟨rfl, x, rfl, rfl⟩ ⟨rfl, x', e, rfl⟩
    simp only [List.cons.injEq, and_true] at e
    subst e
    exact ⟨rfl, rfl⟩
  | fields sizes =>
    rintro vs b b' ws ws' - ⟨rfl, x, rfl, rfl⟩ ⟨rfl, x', e, rfl⟩
    simp only [List.cons.injEq, and_true] at e
    subst e
    exact ⟨rfl, rfl⟩
  | tuple n =>
    rintro vs b b' ws ws' - ⟨x, y, rfl, h⟩ ⟨x', y', e, h'⟩
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases h with ⟨rfl, c, rfl⟩ | ⟨rfl, c, rfl⟩ <;> rcases h' with ⟨rfl, c', rfl⟩ | ⟨rfl, c', rfl⟩ <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd c c' | exact absurd c' c

private theorem sample (l : Shape) (legal : Legal l) :
    ∃ xs b ys, (sem l).pre xs ∧ (sem l).rel b xs ys := by
  cases l with
  | slice n =>
    refine ⟨[[0], [0, 0], [0], [0]], 0, _, ⟨0, 0, 0, 0, 0, rfl, by decide, by decide⟩,
      0, 0, 0, 0, 0, rfl, .inl ⟨rfl, ?_, rfl⟩⟩
    rw [Felt.val_sub, Felt.val_mul]
    simp [PRIME_eq]
  | popBack n => exact ⟨[[0, 0]], 1, _, ⟨0, 0, rfl⟩, 0, 0, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  | group back n =>
    exact ⟨[[0], [0, 0]], 1, _, ⟨0, 0, 0, rfl, Nat.le_refl _, by decide⟩, 0, 0, 0, rfl,
      .inr ⟨rfl, by have := legal.1; change 0 < 0 + n; omega, rfl⟩⟩
  | span n => exact ⟨[[0]], 0, _, ⟨0, rfl⟩, rfl, 0, rfl, rfl⟩
  | fields sizes => exact ⟨[[0]], 0, _, ⟨0, rfl⟩, rfl, 0, rfl, rfl⟩
  | tuple n =>
    by_cases h : (0 : Felt) - 0 = Felt.ofNat' n
    · exact ⟨[[0, 0]], 0, _, ⟨0, 0, rfl⟩, 0, 0, rfl, .inl ⟨rfl, h, rfl⟩⟩
    · exact ⟨[[0, 0]], 1, _, ⟨0, 0, rfl⟩, 0, 0, rfl, .inr ⟨rfl, h, rfl⟩⟩

private theorem total (l : Shape) (R : RunContext) (fresh : Felt) (xs : List Value) (b : Nat)
    (ys : List Value) (pre : (sem l).pre xs) (rel : (sem l).rel b xs ys) :
    (Executable.step R fresh (impl l) xs).isSome := by
  cases l with
  | slice n =>
    obtain ⟨rc, x, y, i, len, rfl, h⟩ := rel
    obtain ⟨_, _, _, _, _, e, bound⟩ := pre
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ := e
    change Option.isSome (if h : i.val < 2 ^ 32 ∧ len.val < 2 ^ 32 then
      if ok : (y - x - (i + len) * Felt.ofNat' n).val < 2 ^ 128 then some _
      else if bad : ((i + len) * Felt.ofNat' n - (y - x + 1)).val < 2 ^ 128 then some _ else none
      else none) = true
    rw [dite_eq_left_of_eq_true (eq_true bound)]
    split
    · rfl
    · next no =>
      rcases h with ⟨_, ok, _⟩ | ⟨_, bad, _⟩
      · exact absurd ok no
      · rw [dite_eq_left_of_eq_true (eq_true bad)]; rfl
  | popBack n =>
    obtain ⟨x, y, rfl⟩ := pre
    change Option.isSome (if h : x = y then some _ else some _) = true
    split <;> rfl
  | group back n =>
    obtain ⟨p, x, y, rfl, bound⟩ := pre
    change Option.isSome (if h : x.val ≤ y.val ∧ y.val < 2 ^ 64 then
      if fit : x.val + n ≤ y.val then some _ else some _ else none) = true
    rw [dite_eq_left_of_eq_true (eq_true bound)]
    split <;> rfl
  | span n =>
    obtain ⟨x, rfl⟩ := pre
    rfl
  | fields sizes =>
    obtain ⟨x, rfl⟩ := pre
    rfl
  | tuple n =>
    obtain ⟨x, y, rfl⟩ := pre
    change Option.isSome (if h : y - x = Felt.ofNat' n then some _ else some _) = true
    split <;> rfl

/-- The family record. -/
def relation : Direct.Relation where
  key := "arraySpan"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["array_slice", "array_snapshot_pop_back", "array_snapshot_multi_pop_front",
    "array_snapshot_multi_pop_back", "span_from_tuple", "tuple_from_span",
    "struct_boxed_deconstruct"]
  names := names
  arity := fun _ => 1
  select := select
  Legal := Legal
  legal := fun _ => inferInstance
  impl := impl
  sem := sem
  sem_eq := fun l _ => by cases l <;> rfl
  helper := fun l => by cases l <;> rfl
  account := fun l => by cases l <;> rfl
  det := fun l _ => det l
  sample := sample
  total := fun l _ => total l

/-- The fixed-layout rule. -/
def rule : Direct.Rule := relation.rule

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

open Direct (slot slots codeOf)

/-- Two elements of two cells from index one of the three-element descriptor `[10, 16]`. -/
theorem witness_slice : Direct.Realized rule (Shape.slice 2) [[200], [10, 16], [1], [2]] := by
  derive_frame (.arraySlice 2) on [slot 0, slots 1, slot 3, slot 4]
    cells [(50, 200), (51, 10), (52, 16), (53, 1), (54, 2), (60, 6), (61, 3), (62, 6), (63, 1),
      (64, 0), (65, 2), (200, 0)]
    to ⟨17, 66, 50⟩ steps 7 legal trivial typed ⟨200, 10, 16, 1, 2, rfl, by decide, by decide⟩

/-- One element more than the same descriptor holds. -/
theorem witness_slice_outside : Direct.Realized rule (Shape.slice 2) [[200], [10, 16], [1], [3]] := by
  derive_frame (.arraySlice 2) on [slot 0, slots 1, slot 3, slot 4]
    cells [(50, 200), (51, 10), (52, 16), (53, 1), (54, 3), (60, 6), (61, 4), (62, 8), (63, 0),
      (64, 7), (65, 1), (200, 1)]
    to ⟨1001, 66, 50⟩ steps 8 legal trivial typed ⟨200, 10, 16, 1, 3, rfl, by decide, by decide⟩

/-- Last two-cell element of the descriptor `[10, 14]`. -/
theorem witness_back : Direct.Realized rule (Shape.popBack 2) [[10, 14]] := by
  derive_frame (.arrayPopBack 2) on [slots 0] cells [(50, 10), (51, 14), (60, 4)]
    to ⟨6, 61, 50⟩ steps 2 legal trivial typed ⟨10, 14, rfl⟩

/-- Two cells at the front of the descriptor `[10, 16]`. -/
theorem witness_group_front : Direct.Realized rule (Shape.group false 2) [[200], [10, 16]] := by
  derive_frame (.multiPop false 2) on [slot 0, slots 1]
    cells [(50, 200), (51, 10), (52, 16), (60, 1), (61, 4), (62, 12), (200, 4)]
    to ⟨13, 63, 50⟩ steps 4 legal (by constructor <;> decide)
    typed ⟨200, 10, 16, rfl, by decide, by decide⟩

/-- Two cells at the back of the same descriptor. -/
theorem witness_group_back : Direct.Realized rule (Shape.group true 2) [[200], [10, 16]] := by
  derive_frame (.multiPop true 2) on [slot 0, slots 1]
    cells [(50, 200), (51, 10), (52, 16), (60, 1), (61, 4), (62, 14), (200, 4)]
    to ⟨13, 63, 50⟩ steps 4 legal (by constructor <;> decide)
    typed ⟨200, 10, 16, rfl, by decide, by decide⟩

/-- The two-cell tuple boxed at 10. No code runs. -/
theorem witness_span : Direct.Realized rule (Shape.span 2) [[10]] := by
  derive_frame (.spanFromTuple 2) on [slot 0] cells [(50, 10)]
    to ⟨1, 60, 50⟩ steps 0 legal trivial typed ⟨10, rfl⟩

/-- The span `[10, 12]` has the length of the tuple. -/
theorem witness_tuple : Direct.Realized rule (Shape.tuple 2) [[10, 12]] := by
  derive_frame (.tupleFromSpan 2) on [slots 0] cells [(50, 10), (51, 12), (60, 2), (61, 0)]
    to ⟨6, 62, 50⟩ steps 3 legal trivial typed ⟨10, 12, rfl⟩

/-- Members of one and two cells in the box at 100. No code runs. -/
theorem witness_fields : Direct.Realized rule (Shape.fields [1, 2]) [[100]] := by
  derive_frame (.boxedStruct [1, 2]) on [slot 0] cells [(50, 100)]
    to ⟨1, 60, 50⟩ steps 0 legal trivial typed ⟨100, rfl⟩

end HairyCairoChecker.Math.ArraySpan
