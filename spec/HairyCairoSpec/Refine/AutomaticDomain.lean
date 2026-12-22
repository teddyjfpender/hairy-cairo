import HairyCairoSpec.Refine.Automatic

/-! # Generic opaque domains for the automatic fragment

Builtin segment pointers, the system pointer and heap boxes occupy one cell
whose contents are never inspected by a deterministic rule. A single
parameterized cell covers all of them: there is one lemma per property, generic
in the kind, and no per-builtin case analysis.
-/

namespace HairyCairoSpec.Refine.TypedFlow

/-- The Sierra generic type name of each argument-free opaque pointer. Box and
Nullable are decoded separately because they inherit the flags of their payload. -/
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
  | _ => none

/-- Sierra may drop a value of this kind. Builtin and system pointers are linear;
the cost table pointer is a copyable constant; boxes inherit the payload flag. -/
def HandleKind.droppable : HandleKind → Bool
  | .builtinCosts => true
  | .box drop _ | .nullable drop _ => drop
  | _ => false

/-- Sierra may duplicate a value of this kind. -/
def HandleKind.duplicatable : HandleKind → Bool
  | .builtinCosts => true
  | .box _ dup | .nullable _ dup => dup
  | _ => false

/-- Drop and duplicate flags of one cell domain. Range-check and gas tokens and
the zero padding of a verified result are linear. An uninitialized cell may only
be dropped. Ordinary values are unrestricted. -/
def Cell.flags : Cell → Bool × Bool
  | .rc | .gas | .zero => (false, false)
  | .hole => (true, false)
  | .handle k => (k.droppable, k.duplicatable)
  | _ => (true, true)

/-- Drop and duplicate flags of a domain, read off its cells. The four-cell
multiplication witness is linear; the other relational domains are plain data. -/
def Ty.flags : Ty → Bool × Bool
  | .product _ => (false, false)
  | .divisor256 _ | .variant .. | .orderedRange .. => (true, true)
  | .mk _ cs => (cs.all fun c => c.flags.1, cs.all fun c => c.flags.2)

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
