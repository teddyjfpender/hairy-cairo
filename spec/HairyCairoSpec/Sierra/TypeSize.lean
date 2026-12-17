/-! # Type sizes

How many cells a value of each Sierra type occupies, as upstream computes it:
`cairo-lang-sierra-type-size-2.19.6/src/lib.rs` (`get_type_size_map`). The map is built in
declaration order, so a type's size depends only on the sizes of types declared before it, as
upstream's does; a type upstream gives no size (`Const`, the circuit gate types, a struct with a
non-storable member) has none here either, and neither does a type this table does not know.

Sizes are what bind references to the calling convention: a function's parameters fill
`[fp - n - 2] .. [fp - 3]` and its results `[ap - m] .. [ap - 1]`, split by these sizes. A checker
that skipped the split for a type it could not size would let a certificate move cells between
neighbouring values (review finding M1-1), so callers treat `none` as a rejection.
-/

namespace HairyCairoSpec.Sierra

/-- A generic argument of a type declaration, as far as sizes need it. -/
inductive TypeArg where
  /-- `{"Type": id}`. -/
  | type (id : Nat)
  /-- `{"Value": n}`. -/
  | value (v : Int)
  /-- A user type name, a libfunc or a function: never a size. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A type declaration: id, generic id and generic arguments. -/
structure TypeDecl where
  /-- Concrete type id. -/
  id : Nat
  /-- Generic type id, for example `felt252`, `Struct`, `U96LimbsLtGuarantee`. -/
  generic : String
  /-- Generic arguments. -/
  args : List TypeArg
  deriving Repr, Inhabited

/-- What the size map records for a sized type. -/
structure TypeLayout where
  /-- Cells. -/
  size : Nat
  /-- Upstream's `TypeInfo::storable`: whether a struct containing the type has a size. -/
  storable : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Generic types of a fixed size (upstream's "Size 0/1/2" arms and the fixed circuit sizes). -/
def fixedSize : String → Option Nat
  | "Coupon" => some 0
  | "felt252" | "GasBuiltin" | "GasReserve" | "Bitwise" | "BuiltinCosts" | "EcOp" | "Nullable"
  | "u8" | "u16" | "u32" | "u64" | "u128" | "i8" | "i16" | "i32" | "i64" | "i128"
  | "RangeCheck" | "RangeCheck96" | "Box" | "System" | "StorageBaseAddress" | "StorageAddress"
  | "ContractAddress" | "ClassHash" | "Secp256k1Point" | "Secp256r1Point" | "Sha256StateHandle"
  | "Sha512StateHandle" | "Pedersen" | "Poseidon" | "Felt252Dict" | "Felt252DictEntry"
  | "SegmentArena" | "bytes31" | "BoundedInt" | "BoundedIntGuarantee" | "qm31" | "Blake2sState"
  | "U96Guarantee" | "CircuitData" | "AddMod" | "MulMod" => some 1
  | "Array" | "Span" | "EcPoint" | "SquashedFelt252Dict" | "IntRange"
  | "CircuitInputAccumulator" => some 2
  | "EcState" => some 3
  | "U128MulGuarantee" | "CircuitDescriptor" | "CircuitModulus" => some 4
  | "CircuitOutputs" => some 5
  | "CircuitPartialOutputs" => some 6
  | "CircuitFailureGuarantee" => some 8
  | _ => none

/-- Upstream's sizes are `i16`. -/
def maxTypeSize : Nat := 2 ^ 15 - 1

/-- A size map: concrete type id to layout, for the types that have one. -/
abbrev TypeSizes := List (Nat × TypeLayout)

/-- The type an argument names. -/
def TypeArg.typeId? : TypeArg → Option Nat
  | .type t => some t
  | _ => none

/-- The value an argument holds. -/
def TypeArg.value? : TypeArg → Option Int
  | .value v => some v
  | _ => none

/-- The layout of one declaration, given the layouts of the types declared before it; `none`
where upstream records no size. The first argument of `Struct` and `Enum` is the user type
name; every other argument must be a type. -/
def declLayout (known : TypeSizes) (d : TypeDecl) : Option TypeLayout := do
  let dep (a : TypeArg) : Option TypeLayout := a.typeId? >>= fun t => List.lookup t known
  let layout ← match d.generic with
    | "NonZero" | "Snapshot" => do
      let inner ← d.args.head? >>= dep
      pure ⟨inner.size, true⟩
    | "Uninitialized" => do
      let inner ← d.args.head? >>= dep
      pure ⟨inner.size, false⟩
    | "Struct" => do
      let members ← (d.args.drop 1).mapM dep
      guard (members.all (·.storable))
      pure ⟨(members.map (·.size)).sum, true⟩
    | "Enum" => do
      let variants ← (d.args.drop 1).mapM dep
      pure ⟨1 + (variants.map (·.size)).foldl max 0, true⟩
    | "U96LimbsLtGuarantee" => do
      let limbs ← d.args.head? >>= TypeArg.value?
      guard (1 ≤ limbs ∧ limbs ≤ 4)
      pure ⟨2 * limbs.toNat, true⟩
    | g => do pure ⟨← fixedSize g, true⟩
  guard (layout.size ≤ maxTypeSize)
  pure layout

/-- Upstream's `get_type_size_map`: every declaration in order. -/
def typeSizes (decls : List TypeDecl) : TypeSizes :=
  decls.foldl (fun known d => match declLayout known d with
    | some l => (d.id, l) :: known
    | none => known) []

/-- The size of a type, or `none` where upstream gives it none. -/
def TypeSizes.size? (m : TypeSizes) (ty : Nat) : Option Nat :=
  (List.lookup ty m).map (·.size)

example : fixedSize "EcPoint" = some 2 := rfl
example : fixedSize "Const" = none := rfl

end HairyCairoSpec.Sierra
