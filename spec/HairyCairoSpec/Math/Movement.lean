/-! # The action of four structural operations on an arbitrary value -/

namespace HairyCairoSpec.Math.Movement

/-- Single-cell bridge version. -/
def version := "hc-math/move/v1"

/-- Two identities with distinct lowerings, contraction and weakening. -/
inductive Op where
  /-- Materialize a value on the stack. -/
  | store
  /-- Copy a value when permitted. -/
  | copy
  /-- Discard a value when permitted. -/
  | erase
  /-- Change the binding of a value. -/
  | rename
  deriving DecidableEq

/-- Output sequence independent of cell representation and execution. -/
def outputs {α : Type} (k : Op) (v : α) : List α :=
  match k with
  | .store | .rename => [v]
  | .copy => [v, v]
  | .erase => []

end HairyCairoSpec.Math.Movement
