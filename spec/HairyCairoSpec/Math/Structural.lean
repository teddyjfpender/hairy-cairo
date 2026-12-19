/-! # Structural operations on an arbitrary whole value

One operand may occupy any number of cells, including none. Multiplicity
is a property of values and is independent of their internal representation.
-/

namespace HairyCairoSpec.Math.Structural

/-- Rules version for whole-value structural operations. -/
def version := "hc-math/structural/v1"

/-- These are three distinct operations on a single operand. -/
inductive Op where
  /-- Discard the value. -/
  | drop
  /-- Return the same value twice. -/
  | dup
  /-- Bind the same value once. -/
  | rename
  deriving DecidableEq, Repr

/-- The exact ordered list of values, including every empty value. -/
def result {α : Type} (op : Op) (x : α) : List α :=
  match op with
  | .drop => []
  | .dup => [x,x]
  | .rename => [x]

/-- Representation changes commute with selecting whole values. -/
theorem natural {α β : Type} (f : α → β) (op : Op) (x : α) :
    (result op x).map f = result op (f x) := by cases op <;> rfl

/-- A nominally typed value. The cells can be arbitrary and may be empty. -/
abbrev Packet (α : Type) := Nat × List α

/-- Branch and full typed outputs claimed by one invocation. -/
structure Effect (α : Type) where
  /-- Fallthrough is numbered zero. -/
  branch : Nat
  /-- Include the concrete type id with each individual result. -/
  outputs : List (Packet α)
  deriving DecidableEq, Repr

/-- Structural operations select whole typed values and have a single exit. -/
def effect {α : Type} (k : Op) (id : Nat) (v : List α) : Effect α :=
  ⟨0,result k (id,v)⟩

end HairyCairoSpec.Math.Structural
