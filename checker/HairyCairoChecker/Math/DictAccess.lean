import HairyCairoChecker.Math.HeapRelation

/-! # Dictionary access records

`felt252_dict_new<T>`, `felt252_dict_entry_get<T>` and
`felt252_dict_entry_finalize<T>` for one-cell values.

* new: the segment arena triple is copied with its count incremented and the
  start stored in the indexed info record is returned;
* entry get: the key is in the first cell of the record, the second cell is
  returned as the previous value and the pointer advances by three;
* entry finalize: the cell before the entry pointer holds the new value.

These are the unconditional cell equations. That the previous value is the
latest one written at this key, and that a new segment is fresh, need
`Dictionary.Contract` and `Dictionary.ArenaContract` (`dict_result`,
`Allocation.fresh`). The checker reports both as open at the statement.
-/

namespace HairyCairoChecker.Math.DictAccess

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/dictionary-record/v1"

/-- The three operations. -/
inductive Shape where
  /-- Start a dictionary. -/
  | new
  /-- Open an entry. -/
  | get
  /-- Close an entry. -/
  | finalize
  deriving DecidableEq, Repr

/-- Generic name of each shape. -/
def names : Shape → List String
  | .new => ["felt252_dict_new"]
  | .get => ["felt252_dict_entry_get"]
  | .finalize => ["felt252_dict_entry_finalize"]

/-- Registry implementation. -/
def impl : Shape → Impl
  | .new => .dictNew
  | .get => .dictGet
  | .finalize => .dictFinalize

/-- Sierra relation. -/
def sem : Shape → HeapSem
  | .new => dictNew
  | .get => dictGet
  | .finalize => dictFinalize

/-- The layout behind a registry selection. -/
def select (_ : String) : Impl → Option Shape
  | .dictNew => some .new
  | .dictGet => some .get
  | .dictFinalize => some .finalize
  | _ => none

instance (p : Felt) (a : Nat) : Decidable (Dictionary.Address p a) := by
  unfold Dictionary.Address; infer_instance

instance (H : Heap) (a : Nat) (info count finalized start : Felt) :
    Decidable (Dictionary.Allocation H a info count finalized start) := by
  unfold Dictionary.Allocation; infer_instance

private def start (H : Heap) (p : Felt) : Option (Executable.Witness (dictNew H) [[p]]) :=
  Cells.either p fun a => do
    let info ← H (a - 3)
    let count ← H (a - 2)
    let finalized ← H (a - 1)
    let first ← H (info + count * Felt.ofInt 3).val
    if h : Dictionary.Address p a ∧ Dictionary.Allocation H a info count finalized first then
      some ⟨0, [[p + Felt.ofNat' 3], [first]], ⟨p, rfl⟩,
        ⟨rfl, p, a, info, count, finalized, first, rfl, h.1, h.2, rfl⟩⟩
    else none

private def enter (H : Heap) (p key : Felt) :
    Option (Executable.Witness (dictGet H) [[p], [key]]) :=
  Cells.either p fun a => do
    let previous ← H (a + 1)
    if h : Dictionary.Address p a ∧ H a = some key ∧ H (a + 1) = some previous then
      some ⟨0, [[p + Felt.ofNat' 3], [previous]], ⟨p, key, rfl⟩,
        ⟨rfl, p, key, a, previous, rfl, h.1, h.2, rfl⟩⟩
    else none

private def leave (H : Heap) (p value : Felt) :
    Option (Executable.Witness (dictFinalize H) [[p], [value]]) :=
  Cells.either p fun a =>
    if h : Dictionary.Address p a ∧ 0 < a ∧ H (a - 1) = some value then
      some ⟨0, [[p]], ⟨p, value, rfl⟩, ⟨rfl, p, value, a, rfl, h.1, h.2, rfl⟩⟩
    else none

/-- Read the record at the pointer operand. -/
def answer : (l : Shape) → (H : Heap) → Felt → (xs : List Value) →
    Option (Executable.Witness (sem l H) xs)
  | .new, H, _, [[p]] => start H p
  | .get, H, _, [[p], [key]] => enter H p key
  | .finalize, H, _, [[p], [value]] => leave H p value
  | _, _, _, _ => none

private theorem total (l : Shape) (H : Heap) (vs : List Value) (b : Nat) (ws : List Value)
    (rel : (sem l H).rel b vs ws) : (answer l H 0 vs).isSome := by
  cases l with
  | new =>
    obtain ⟨_, p, a, info, count, finalized, first, rfl, address, made, _⟩ := rel
    change (start H p).isSome
    refine Cells.either_total address ?_
    have ok : Dictionary.Address p a ∧ Dictionary.Allocation H a info count finalized first :=
      ⟨address, made⟩
    obtain ⟨_, one, two, three, _, _, _, four⟩ := made
    simp only [one, two, three, four, Option.bind_eq_bind, Option.bind_some]
    rw [dite_eq_left_of_eq_true (eq_true ok)]
    rfl
  | get =>
    obtain ⟨_, p, key, a, previous, rfl, address, opened, _⟩ := rel
    change (enter H p key).isSome
    refine Cells.either_total address ?_
    simp only [opened.2, Option.bind_eq_bind, Option.bind_some]
    rw [dite_eq_left_of_eq_true (eq_true ⟨address, opened.1, trivial⟩)]
    rfl
  | finalize =>
    obtain ⟨_, p, value, a, rfl, address, closed, _⟩ := rel
    change (leave H p value).isSome
    refine Cells.either_total address ?_
    rw [dite_eq_left_of_eq_true (eq_true ⟨address, closed⟩)]
    rfl

private def arena : Heap := fun a =>
  some (([(100, 300), (101, 0), (103, 300), (104, 1), (300, 500)].lookup a).getD 0)

/-- The family record. -/
def relation : HeapRelation where
  key := "dictAccess"
  version := version
  L := Shape
  deq := inferInstance
  inventory := ["felt252_dict_new", "felt252_dict_entry_get", "felt252_dict_entry_finalize"]
  names := names
  arity := fun _ => 1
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
    | new =>
      exact ⟨arena, [[103]], 0, _, ⟨103, rfl⟩, rfl, 103, 103, 300, 0, 0, 500, rfl, by decide,
        by decide, rfl⟩
    | get =>
      exact ⟨fun _ => some 0, [[0], [0]], 0, _, ⟨0, 0, rfl⟩, rfl, 0, 0, 0, 0, rfl, by decide,
        ⟨rfl, rfl⟩, rfl⟩
    | finalize =>
      exact ⟨fun _ => some 0, [[1], [0]], 0, _, ⟨1, 0, rfl⟩, rfl, 1, 0, 1, rfl, by decide,
        ⟨by decide, rfl⟩, rfl⟩
  answer := answer
  total := fun l _ H xs b ys _ rel => ⟨0, total l H xs b ys rel⟩
  Law := fun l H xs b ys => (sem l H).rel b xs ys
  law := fun _ _ _ _ _ _ rel => rel

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

open Direct (slot)

/-- The first dictionary: the info segment at 300 holds the start 500. -/
theorem witness_new : HeapRelation.Realized relation Shape.new [[203]] := by
  derive_heap_frame .dictNew on [slot 0]
    cells [(50, 203), (60, 300), (63, 1), (65, 300), (200, 300), (203, 300), (204, 1), (300, 500)]
    to ⟨12, 66, 50⟩ steps 9 typed ⟨203, rfl⟩

/-- Key 7 with the previous value 9 in the record at 200. -/
theorem witness_get : HeapRelation.Realized relation Shape.get [[200], [7]] := by
  derive_heap_frame .dictGet on [slot 0, slot 1] cells [(50, 200), (51, 7), (200, 7), (201, 9)]
    to ⟨2, 60, 50⟩ steps 1 typed ⟨200, 7, rfl⟩

/-- The new value 11 is in the last cell of that record. -/
theorem witness_finalize : HeapRelation.Realized relation Shape.finalize [[203], [11]] := by
  derive_heap_frame .dictFinalize on [slot 0, slot 1] cells [(50, 203), (51, 11), (202, 11)]
    to ⟨2, 60, 50⟩ steps 1 typed ⟨203, 11, rfl⟩

end HairyCairoChecker.Math.DictAccess
