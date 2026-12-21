import HairyCairoSpec.Refine.Automatic

/-! # Generic opaque domains for the automatic fragment

Builtin segment pointers, the system pointer and heap boxes occupy one cell
whose contents are never inspected by a deterministic rule. A single
parameterized cell covers all of them: there is one lemma per property, generic
in the kind, and no per-builtin case analysis.
-/

namespace HairyCairoSpec.Refine.TypedFlow

/-- The Sierra generic type name of each opaque pointer. Box and Nullable take one
type argument, which is not tracked; the builtin pointers take none. -/
def handleKind : String → Option HandleKind
  | "Bitwise" => some .bitwise
  | "System" => some .system
  | "SegmentArena" => some .segmentArena
  | "Poseidon" => some .poseidon
  | "Pedersen" => some .pedersen
  | "BuiltinCosts" => some .builtinCosts
  | "AddMod" => some .addMod
  | "MulMod" => some .mulMod
  | "RangeCheck96" => some .rangeCheck96
  | "EcOp" => some .ecOp
  | "Box" => some .box
  | "Nullable" => some .nullable
  | _ => none

/-- Number of generic arguments of the declaration. -/
def HandleKind.arity : HandleKind → Nat
  | .box | .nullable => 1
  | _ => 0

/-- Every cell inhabits every handle domain. -/
theorem Cell.handle_ok (k : HandleKind) (x : Felt) : (Cell.handle k).ok x := trivial

/-- A handle is a single opaque cell: any one-cell value is valid, and nothing else. -/
theorem handle_valid_iff (k : HandleKind) (v : Value) :
    (scalar (.handle k)).Valid v ↔ v.length = 1 := by
  constructor
  · intro h
    exact h.length
  · intro h
    match v, h with
    | [_], _ => exact .cons trivial .nil

/-- Every handle domain is inhabited, so admitting it never makes a function vacuous. -/
theorem handle_inhabited (k : HandleKind) : ∃ v, (scalar (.handle k)).Valid v :=
  ⟨[0], .cons trivial .nil⟩

end HairyCairoSpec.Refine.TypedFlow
