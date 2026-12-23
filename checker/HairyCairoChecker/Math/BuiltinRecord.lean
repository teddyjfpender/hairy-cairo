import HairyCairoChecker.Math.HeapRelation

/-! # Builtin invocations as memory records

`bitwise`, `u8_bitwise` to `u64_bitwise`, `pedersen` and
`hades_permutation`. The code writes its operands to consecutive cells at
the builtin pointer, returns the next cells of the same record and advances
the pointer by the record's width. This holds with no assumption on the
builtin.

`Law` adds the conditional reading: under `Builtin.Contract` for a function
`f` at this pointer the returned cells are `f` of the operands. For the
bitwise operations `f` is AND, XOR, OR (`bitwise_reading`). The contract is a
premise, reported by the checker as `external_air` at the same statement.
No function is named for the two hashes.
-/

namespace HairyCairoChecker.Math.BuiltinRecord

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/builtin-record/v1"

/-- Generic names for each builtin. The curve builtin has its own rule. -/
def names : Builtin → List String
  | .bitwise => ["bitwise", "u8_bitwise", "u16_bitwise", "u32_bitwise", "u64_bitwise"]
  | .pedersen => ["pedersen"]
  | .poseidon => ["hades_permutation"]
  | .ecOp => []

/-- The builtin behind a registry selection. -/
def select (_ : String) : Impl → Option Builtin
  | .builtin op => some op
  | _ => none

theorem flatten_singles : ∀ xs : Value, (singles xs).flatten = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (flatten_singles xs)

private def exchange (op : Builtin) (H : Heap) (p : Felt) (rest : List Value) :
    Option (Executable.Witness (builtin op H) ([p] :: rest)) :=
  if h : rest = singles rest.flatten ∧ rest.flatten.length = op.inputs then
    (Cells.record op H p rest.flatten).map fun ys =>
      ⟨0, [p + Felt.ofNat' op.width] :: singles ys.val, ⟨p, rest.flatten, congrArg _ h.1, h.2⟩,
        ⟨rfl, p, rest.flatten, ys.val, congrArg _ h.1, rfl, ys.property⟩⟩
  else none

/-- Read the record at the pointer operand. -/
def answer (op : Builtin) (H : Heap) (_ : Felt) :
    (xs : List Value) → Option (Executable.Witness (builtin op H) xs)
  | [p] :: rest => exchange op H p rest
  | _ => none

private theorem total (op : Builtin) (H : Heap) (vs : List Value) (b : Nat) (ws : List Value)
    (rel : (builtin op H).rel b vs ws) : (answer op H 0 vs).isSome := by
  obtain ⟨_, p, xs, ys, rfl, _, stored⟩ := rel
  have flat := flatten_singles xs
  change (exchange op H p (singles xs)).isSome
  unfold exchange
  rw [dite_eq_left_of_eq_true (eq_true ⟨by rw [flat], by rw [flat]; exact stored.1⟩),
    Option.isSome_map, flat]
  exact Cells.record_total stored

/-- One operand record of each builtin, filled with zeros. -/
private def zeros (n : Nat) : Value := List.replicate n 0

private theorem zero_cells : ∀ (n a : Nat), Heap.Cells (fun _ => some 0) a (zeros n)
  | 0, _ => trivial
  | n + 1, a => ⟨rfl, zero_cells n (a + 1)⟩

/-- The family record. -/
def relation : HeapRelation where
  key := "builtinRecord"
  version := version
  L := Builtin
  deq := inferInstance
  inventory := ["bitwise", "u8_bitwise", "u16_bitwise", "u32_bitwise", "u64_bitwise", "pedersen",
    "hades_permutation"]
  names := names
  arity := fun _ => 0
  select := select
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := .builtin
  sem := builtin
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  sample := fun op _ =>
    ⟨fun _ => some 0, [0] :: singles (zeros op.inputs), 0, _, ⟨0, _, rfl, List.length_replicate⟩,
      rfl, 0, _, zeros op.outputs, rfl, rfl, List.length_replicate, List.length_replicate,
      0, 0, by cases op <;> decide, by decide, zero_cells _ _, zero_cells _ _⟩
  answer := answer
  total := fun op _ H xs b ys _ rel => ⟨0, total op H xs b ys rel⟩
  Law := fun op H vs b ws => (builtin op H).rel b vs ws ∧
    ∀ p xs f, vs = [p] :: singles xs → op.Contract H p f →
      b = 0 ∧ ws = [p + Felt.ofNat' op.width] :: singles (f xs)
  law := fun _ _ _ _ _ _ rel => ⟨rel, fun _ _ _ e contract => builtin_result contract (e ▸ rel)⟩

/-- The layout family. -/
def family : Layout.Family := HeapRelation.family relation

/-- Under the bitwise contract at the pointer, a covered row returns AND, XOR, OR. -/
theorem bitwise_reading {H : Heap} {p x y : Felt} {b : Nat} {ws : List Value}
    (law : relation.Law Builtin.bitwise H [[p], [x], [y]] b ws)
    (contract : Builtin.bitwise.Contract H p bitwiseOutputs) :
    b = 0 ∧ ws = [[p + Felt.ofNat' 5], [Felt.ofNat' (x.val &&& y.val)],
      [Felt.ofNat' (x.val ^^^ y.val)], [Felt.ofNat' (x.val ||| y.val)]] :=
  law.2 p [x, y] bitwiseOutputs rfl contract

open Direct (slot)

/-- The record of 12 and 10. -/
theorem witness_bitwise : HeapRelation.Realized relation Builtin.bitwise [[200], [12], [10]] := by
  derive_heap_frame (.builtin .bitwise) on [slot 0, slot 1, slot 2]
    cells [(50, 200), (51, 12), (52, 10), (200, 12), (201, 10), (202, 8), (203, 6), (204, 14)]
    to ⟨3, 60, 50⟩ steps 2 typed ⟨200, [12, 10], rfl, rfl⟩

/-- A two-cell operand record. The third cell is whatever the segment holds. -/
theorem witness_pedersen : HeapRelation.Realized relation Builtin.pedersen [[200], [3], [4]] := by
  derive_heap_frame (.builtin .pedersen) on [slot 0, slot 1, slot 2]
    cells [(50, 200), (51, 3), (52, 4), (200, 3), (201, 4), (202, 77)]
    to ⟨3, 60, 50⟩ steps 2 typed ⟨200, [3, 4], rfl, rfl⟩

/-- Three operand lanes followed by the segment's three result lanes. -/
theorem witness_poseidon :
    HeapRelation.Realized relation Builtin.poseidon [[200], [3], [4], [5]] := by
  derive_heap_frame (.builtin .poseidon) on [slot 0, slot 1, slot 2, slot 3]
    cells [(50, 200), (51, 3), (52, 4), (53, 5), (200, 3), (201, 4), (202, 5), (203, 77), (204, 78),
      (205, 79)]
    to ⟨4, 60, 50⟩ steps 3 typed ⟨200, [3, 4, 5], rfl, rfl⟩

end HairyCairoChecker.Math.BuiltinRecord
