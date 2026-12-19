/-! # Moving a value to the top of the stack

The model is polymorphic in the cells. A move consumes exactly one value
and produces one value with the original nominal type. Its ordered write
sequence and its allocation and step counts are independent of cell data.
-/

namespace HairyCairoSpec.Math.Store

/-- Version of the stack materialization rule. -/
def version := "hc-math/store/v1"

/-- The declaration fixes the type, number of cells and storage permissions. -/
structure Shape where
  /-- Nominal identity in the source program. -/
  id : Nat
  /-- Number of field cells in a value. -/
  width : Nat
  /-- Permission to materialize a value on the stack. -/
  storable : Bool
  /-- The type's zero-size property must agree with its width. -/
  zeroSized : Bool
  deriving DecidableEq, Repr

/-- A nominally tagged value, without assumptions about the cell type. -/
abbrev Packet (α : Type) := Nat × List α

/-- Full effects of one admitted materialization. -/
structure Effect (α : Type) where
  /-- Control leaves through branch zero. -/
  branch : Nat
  /-- The single replacement for the consumed input. -/
  outputs : List (Packet α)
  /-- Contents of the newly allocated cells, starting at entry AP. -/
  writes : List α
  /-- Number of newly allocated cells. -/
  advance : Nat
  /-- One machine step per newly allocated cell. -/
  steps : Nat
  deriving DecidableEq, Repr

variable {α : Type}

/-- Permission and layout agreement. -/
def Legal (s : Shape) : Prop :=
  s.storable = true ∧ (s.zeroSized = true ↔ s.width = 0)

instance (s : Shape) : Decidable (Legal s) := by unfold Legal; infer_instance

/-- Move the argument as an opaque, ordered list of cells. -/
def run (s : Shape) : List (Packet α) → Option (Effect α)
  | [(id, xs)] =>
    if Legal s ∧ id = s.id ∧ xs.length = s.width then
      some ⟨0, [(id,xs)], xs, xs.length, xs.length⟩
    else none
  | _ => none

/-- The specification mentions only declared sizes and the original cells. -/
theorem run_iff (s : Shape) (input : List (Packet α)) (e : Effect α) :
    run s input = some e ↔ Legal s ∧ ∃ xs,
      input = [(s.id, xs)] ∧ xs.length = s.width ∧
      e = ⟨0, input, xs, s.width, s.width⟩ := by
  match input with
  | [] | _ :: _ :: _ => simp [run]
  | [(id, xs)] =>
    simp only [run]
    constructor
    · intro h
      split at h
      · rename_i ok
        obtain ⟨legal, rfl, len⟩ := ok
        cases h
        exact ⟨legal, xs, rfl, len, by rw [len]⟩
      · contradiction
    · rintro ⟨legal, ys, same, len, rfl⟩
      cases same
      rw [ite_eq_left ⟨legal, rfl, len⟩, len]

/-- Two successful moves always preserve the same argument sequence. -/
theorem injective {s : Shape} {x y : List (Packet α)} {e : Effect α}
    (left : run s x = some e) (right : run s y = some e) : x = y := by
  obtain ⟨_, _, _, _, rfl⟩ := (run_iff ..).mp left
  obtain ⟨_, _, _, _, h⟩ := (run_iff ..).mp right
  exact congrArg Effect.outputs h

end HairyCairoSpec.Math.Store
