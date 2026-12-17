/-! # Typed Core

The first IR after the front end: a small, explicitly typed, first-order language with
let-binding, `match` on enums and direct calls. Every Cairo construct elaborates into it; it is the
level at which source-level invariants are stated. Only the skeleton exists so far.
-/

namespace HairyCairoSpec.Core

/-- Core types. -/
inductive Ty where
  /-- `felt252`. -/
  | felt252
  /-- Unsigned integer of a bit width. -/
  | uint (bits : Nat)
  /-- Tuple / struct. -/
  | tuple (fields : List Ty)
  /-- Enum with variant payloads. -/
  | enum (variants : List Ty)
  deriving Repr

/-- Core expressions in A-normal form. -/
inductive Expr where
  /-- A variable. -/
  | var (x : Nat)
  /-- A literal. -/
  | lit (n : Int)
  /-- `let x = e₁ in e₂` (de Bruijn). -/
  | letIn (ty : Ty) (bound body : Expr)
  /-- A primitive operation (resolved to a libfunc during lowering). -/
  | prim (name : String) (args : List Nat)
  /-- A direct call. -/
  | call (fn : String) (args : List Nat)
  /-- Construct an enum variant. -/
  | inj (variant : Nat) (arg : Nat)
  /-- Match on an enum; one arm per variant. -/
  | matchEnum (scrutinee : Nat) (arms : List Expr)
  deriving Repr

end HairyCairoSpec.Core
