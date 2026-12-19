import HairyCairoSpec.Math.Store
import HairyCairoSpec.Math.Struct
import HairyCairoSpec.Math.Structural

/-! # Representation laws for nominal composite types

These operations rearrange opaque packets. Their laws are parametric in
the cells, including descriptor words and inactive cells. They make no
claim about the contents or ownership of any heap named by a packet.
-/

namespace HairyCairoSpec.Math.Composite

open Struct

/-- Distinct version for creation of an original plus a read-only view. -/
def snapshotVersion := "hc-math/snapshot/v1"

/-- A declared type ID and exact physical width. -/
abbrev Slot := Nat × Nat

/-- Variant tags for short sums and relative jumps for longer sums. -/
def selector (count index : Nat) : Nat :=
  if count ≤ 2 then index else 2 * (count - index) - 1

theorem distinct {n i j : Nat} (hi : i < n) (hj : j < n) :
    selector n i = selector n j ↔ i = j := by
  unfold selector
  split <;> omega

theorem bounded {n i : Nat} (hn : n ≤ 127) (hi : i < n) : selector n i < 254 := by
  unfold selector
  split <;> omega

/-- A selected, unboxed variant. The largest payload fixes the shared capacity. -/
structure Variant where
  /-- Nominal sum type. -/
  id : Nat
  /-- Number of arms. -/
  count : Nat
  /-- Zero-based variant. -/
  index : Nat
  /-- Largest payload width, excluding the tag. -/
  capacity : Nat
  /-- The selected member's type and width. -/
  member : Slot
  deriving DecidableEq, Repr

/-- Fill unused cells before the payload. -/
def Variant.padding (v : Variant) := v.capacity - v.member.2

/-- Mathematical operation at a resolved, nominal layout. -/
inductive Rule where
  /-- Materialize a whole packet. -/
  | store (slot : Slot)
  /-- Drop, copy or rename a packet with the corresponding permission. -/
  | move (op : Structural.Op) (slot : Slot)
  /-- Return the original and its read-only view, with their distinct nominal roles. -/
  | snapshot (slot : Slot) (view : Nat)
  /-- Assemble or take apart an ordered product. -/
  | record (op : Struct.Op) (layout : Struct.Layout)
  /-- Construct an unboxed sum. -/
  | inject (arm : Variant)
  deriving DecidableEq, Repr

/-- Independent fields, with a product represented by all its members. -/
def Rule.fields : Rule → List Slot
  | .store s | .move _ s | .snapshot s _ => [s]
  | .record _ l => l.fields
  | .inject v => [v.member]

/-- The declared operand slots in Sierra order. -/
def Rule.inputs : Rule → List Slot
  | .record op l =>
    if op = .pack then l.fields else [(l.id, (l.fields.map Prod.snd).sum)]
  | r => r.fields

/-- The declared result slots in Sierra order. -/
def Rule.outputs : Rule → List Slot
  | .store s => [s]
  | .move op s => Structural.result op s
  | .snapshot s view => [s,(view,s.2)]
  | .record op l =>
    if op = .pack then [(l.id, (l.fields.map Prod.snd).sum)] else l.fields
  | .inject v => [(v.id, v.capacity + 1)]

/-- The canonical local frame fits FP or stack offsets. -/
def Rule.Fits : Rule → Prop
  | .inject v => v.index < v.count ∧ v.count ≤ 127 ∧ v.member.2 ≤ v.capacity ∧
      v.capacity + 1 ≤ 32767
  | .record op l => Legal op l ∧ (l.fields.map Prod.snd).sum ≤ 32767
  | .store s | .move _ s | .snapshot s _ => s.2 ≤ 32767

instance (r : Rule) : Decidable r.Fits := by cases r <;> unfold Rule.Fits <;> infer_instance

variable {α : Type}

/-- An input is determined by its single opaque argument or its ordered fields. -/
def Rule.arguments (r : Rule) (ms : List (Packet α)) : List (Packet α) :=
  match r with
  | .record op l => Struct.input op l ms
  | _ => ms

/-- Selector, zero-fill, then the payload in its original order. -/
def Variant.encode (v : Variant) (embed : Nat → α) (payload : List α) : List α :=
  embed (selector v.count v.index) :: (List.replicate v.padding (embed 0) ++ payload)

theorem Variant.recover (v : Variant) (embed : Nat → α) (payload : List α) :
    (v.encode embed payload).drop (v.padding + 1) = payload := by
  simp [encode]

/-- Independent prediction, including writes and resource effects. The cells are
opaque to every operation except for generating a selector and its zero fill. -/
def Rule.effect (embed : Nat → α) (r : Rule) (ms : List (Packet α)) : Effect α :=
  match r with
  | .store _ =>
    let cells := ms.flatMap Prod.snd
    ⟨0, ms, cells, cells.length, cells.length⟩
  | .move op s => ⟨0, Structural.result op (s.1, ms.flatMap Prod.snd), [], 0, 0⟩
  | .snapshot s view =>
    let cells := ms.flatMap Prod.snd
    ⟨0, [(s.1,cells),(view,cells)], [], 0, 0⟩
  | .record op l => Struct.answer op l ms
  | .inject v => ⟨0, [(v.id, v.encode embed (ms.flatMap Prod.snd))], [], 0, 0⟩

/-- Recover all ordered fields, rejecting wrong nominal types and lengths. -/
def Rule.read (r : Rule) (xs : List (Packet α)) : Option (List (Packet α)) :=
  match r with
  | .record op l =>
    if op = .pack then
      if xs.map stamp = l.fields then some xs else none
    else
      match xs with
      | [(id,cells)] => if id = l.id then cut l.fields cells else none
      | _ => none
  | _ => if xs.map stamp = r.fields then some xs else none

private theorem accept_iff (xs ms : List (Packet α)) (fields : List Slot) :
    (if xs.map stamp = fields then some xs else none) = some ms ↔
      ms.map stamp = fields ∧ xs = ms := by
  split
  · rw [Option.some.injEq]
    exact ⟨fun e => ⟨e ▸ by assumption,e⟩, And.right⟩
  · exact ⟨by intro h; contradiction, by rintro ⟨h,rfl⟩; contradiction⟩

theorem Rule.read_iff (r : Rule) (xs ms : List (Packet α)) :
    r.read xs = some ms ↔ ms.map stamp = r.fields ∧ xs = r.arguments ms := by
  cases r with
  | record op l =>
    by_cases h : op = .pack
    · subst op
      exact accept_iff xs ms l.fields
    · cases xs with
      | nil => simp [read, arguments, input, product, h]
      | cons a xs =>
        obtain ⟨id,x⟩ := a
        cases xs with
        | cons => simp [read, arguments, input, product, h]
        | nil =>
          by_cases same : id = l.id
          · simp [read, arguments, fields, input, product, h, same, cut_iff, eq_comm (a := x)]
          · simp [read, arguments, input, product, h, same]
  | _ => exact accept_iff xs ms _

/-- Exact input and output shape for every opaque packet. -/
theorem nominal {r : Rule} (fit : r.Fits) (embed : Nat → α) {ms : List (Packet α)}
    (shape : ms.map stamp = r.fields) :
    (r.arguments ms).map stamp = r.inputs ∧ (r.effect embed ms).outputs.map stamp = r.outputs := by
  have n : (ms.flatMap Prod.snd).length = (r.fields.map Prod.snd).sum := by
    rw [← shape, List.length_flatMap, List.map_map]
    rfl
  cases r with
  | store s => exact ⟨shape,shape⟩
  | move op s =>
    refine ⟨shape, ?_⟩
    simp [Rule.effect, Rule.outputs, Structural.natural, stamp, n, Rule.fields]
  | snapshot s view =>
    exact ⟨shape, by simp [Rule.effect, Rule.outputs, stamp, n, Rule.fields]⟩
  | record op l =>
    change ms.map stamp = l.fields at shape
    cases op <;> simp [Rule.arguments, Rule.inputs, Rule.effect, Rule.outputs, input, answer, product,
      stamp, n, Rule.fields, shape]
  | inject v =>
    refine ⟨shape, ?_⟩
    simp only [Rule.effect, Rule.outputs, stamp, Variant.encode, List.map_cons, List.map_nil,
      List.cons.injEq, Prod.mk.injEq, List.length_cons, List.length_append, List.length_replicate,
      Variant.padding, n, Rule.fields, List.sum_cons, List.sum_nil, Nat.add_zero]
    simp [Nat.sub_add_cancel fit.2.2.1]

end HairyCairoSpec.Math.Composite
