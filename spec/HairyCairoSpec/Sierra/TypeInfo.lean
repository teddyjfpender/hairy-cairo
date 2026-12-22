import HairyCairoSpec.Felt
import HairyCairoSpec.Sierra.TypeSize

/-! # Type permissions

Whether a value of each Sierra type may be stored, dropped or duplicated, and
whether it is zero-sized, as upstream computes it: `TypeInfo` in
`cairo-lang-sierra-2.22.0/src/extensions/types.rs`, filled in by each generic
type's `specialize` or `calc_info` under `src/extensions/modules`. The
permissions of these types agree with 2.19.6 (the modules differ only in
order and in one equivalent rewrite of the dictionary value check).

A type's permissions depend on the generic name, its value arguments and the
permissions of its type arguments. `declInfo` is one step of that rule. Upstream
also lets a type argument resolve through the program's own declared info,
which a recursive type needs; this restatement does not. A type has
permissions here only when every type argument has them recursively, so a
cyclic type, or a generic type this table does not know (`Const`), has none,
and callers refuse it. For a circuit this checks that the outputs are a
struct of circuit components. It does not repeat upstream's analysis of the
gate order (`get_circuit_info`), which decides whether the circuit exists and
not which permissions its types have.

The flags are in the order of a program's `declared_type_info`: storable,
droppable, duplicatable, zero-sized.
-/

namespace HairyCairoSpec.Sierra

/-- Upstream's `TypeInfo`, without the long id. -/
structure TypeInfo where
  /-- Can be stored by any of the store commands. -/
  storable : Bool
  /-- Can be dropped. -/
  droppable : Bool
  /-- Can be duplicated. -/
  duplicatable : Bool
  /-- Occupies no cells. -/
  zeroSized : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The ordered `declared_type_info` vector. -/
def TypeInfo.flags (i : TypeInfo) : List Bool := [i.storable, i.droppable, i.duplicatable, i.zeroSized]

/-- The type arguments of a declaration, in order. -/
def TypeDecl.typeArgs (d : TypeDecl) : List Nat := d.args.filterMap TypeArg.typeId?

/-- Types without generic arguments (`NoGenericArgsGenericType`). -/
def fixedInfo : String → Option TypeInfo
  | "felt252" | "bytes31" | "BuiltinCosts" | "EcPoint" | "EcState" | "CircuitModulus" | "qm31"
  | "Blake2sState" | "Secp256k1Point" | "Secp256r1Point" | "ContractAddress" | "ClassHash"
  | "Sha256StateHandle" | "Sha512StateHandle" | "StorageBaseAddress" | "StorageAddress"
  | "u8" | "u16" | "u32" | "u64" | "u128" | "i8" | "i16" | "i32" | "i64" | "i128" =>
    some ⟨true, true, true, false⟩
  | "GasBuiltin" | "EcOp" | "CircuitFailureGuarantee" | "U96Guarantee" | "AddMod" | "MulMod"
  | "Pedersen" | "Bitwise" | "RangeCheck" | "RangeCheck96" | "SegmentArena" | "Poseidon"
  | "U128MulGuarantee" | "System" => some ⟨true, false, false, false⟩
  | "GasReserve" => some ⟨true, true, false, false⟩
  | _ => none

private def dictScalars : List String := ["felt252", "u8", "u16", "u32", "u64", "u128"]

private def rangeScalars : List String :=
  ["u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128"]

/-- `specialize_with_dict_value_param`'s allowed values: a scalar, a nullable, or a two-variant
enum of unit structs (a `Struct` whose only argument is its user type is zero-sized). -/
def dictValue (decl : Nat → Option TypeDecl) (w : Nat) : Bool :=
  let unit (t : Nat) : Bool := match decl t with
    | some ⟨_, "Struct", [_]⟩ => true
    | _ => false
  match decl w with
  | some ⟨_, g, []⟩ => dictScalars.contains g
  | some ⟨_, "Nullable", [_]⟩ => true
  | some ⟨_, "Enum", [_, .type a, .type b]⟩ => unit a && unit b
  | _ => false

/-- `IntRange`'s `check_inner_type`. -/
def rangeInner (decl : Nat → Option TypeDecl) (w : Nat) : Bool :=
  match decl w with
  | some ⟨_, g, []⟩ => rangeScalars.contains g
  | some ⟨_, "BoundedInt", [.value _, .value _]⟩ => true
  | _ => false

/-- `CIRCUIT_COMPONENTS`. A component validates its own operands. -/
def circuitComponents : List String :=
  ["CircuitInput", "AddModGate", "SubModGate", "MulModGate", "InverseGate"]

/-- `is_circuit_component`. -/
def isComponent (decl : Nat → Option TypeDecl) (n : Nat) : Bool :=
  (decl n).any fun d => circuitComponents.contains d.generic

/-- `circuit_component_type_info`, shared by a circuit itself: never a value. -/
def componentInfo : TypeInfo := ⟨false, false, false, true⟩

/-- Types with exactly one type argument (`GenericTypeArgGenericType::calc_info`,
and in `circuit.rs` the inverse gate, a circuit and its data types). -/
def wrappedInfo (decl : Nat → Option TypeDecl) (g : String) (w : Nat) (c : TypeInfo) :
    Option TypeInfo :=
  match g with
  | "Box" | "Nullable" =>
    if c.storable then some ⟨true, c.droppable, c.duplicatable, false⟩ else none
  | "NonZero" =>
    if c.storable then some ⟨true, c.droppable, c.duplicatable, c.zeroSized⟩ else none
  | "Snapshot" =>
    if c.storable && !c.duplicatable then some ⟨true, true, true, c.zeroSized⟩ else none
  | "Array" | "SquashedFelt252Dict" =>
    if c.storable && !c.zeroSized then some ⟨true, c.droppable, false, false⟩ else none
  | "Span" =>
    if c.storable && !c.zeroSized then some ⟨true, c.droppable, c.duplicatable, false⟩ else none
  | "Uninitialized" =>
    if c.storable then some ⟨false, true, false, c.zeroSized⟩ else none
  | "Felt252Dict" | "Felt252DictEntry" =>
    if dictValue decl w && c.storable && c.droppable then some ⟨true, false, false, false⟩
    else none
  | "IntRange" =>
    if rangeInner decl w && c.storable && c.duplicatable && c.droppable && !c.zeroSized then
      some ⟨true, true, true, false⟩
    else none
  | "InverseGate" => if isComponent decl w then some componentInfo else none
  | "Circuit" =>
    match decl w with
    | some ⟨_, "Struct", .other :: outs⟩ =>
      if !outs.isEmpty && outs.all (fun a => a.typeId?.any (isComponent decl)) then some componentInfo
      else none
    | _ => none
  | "CircuitInputAccumulator" | "CircuitData" | "CircuitPartialOutputs" =>
    if (decl w).any (·.generic == "Circuit") then some ⟨true, true, false, false⟩ else none
  | "CircuitOutputs" | "CircuitDescriptor" =>
    if (decl w).any (·.generic == "Circuit") then some ⟨true, true, true, false⟩ else none
  | _ => none

/-- `BoundedInt`'s range condition. -/
def boundedRange (lo hi : Int) : Bool :=
  -(PRIME : Int) < lo && lo ≤ hi && hi < PRIME && hi - lo < PRIME

/-- `BoundedIntGuarantee` exists only for exactly the `u32` range (`is_u32_range`). -/
def guaranteeRange (lo hi : Int) : Bool := lo == 0 && hi == 2 ^ 32 - 1

/-- One step of upstream's rule: the permissions of a declaration from those of its type
arguments `cs`, in the order of `TypeDecl.typeArgs`. The first argument of `Struct` and `Enum`
is the user type and `Coupon`'s only argument is a function. `TypeArg` reads both as `other`, so
whoever builds `decl` must refuse any other argument kind there. -/
def declInfo (decl : Nat → Option TypeDecl) (d : TypeDecl) (cs : List TypeInfo) :
    Option TypeInfo :=
  match d.generic, d.args, cs with
  | "Struct", .other :: rest, cs =>
    if rest.all (·.typeId?.isSome) then
      some ⟨cs.all (·.storable), cs.all (·.droppable), cs.all (·.duplicatable),
        cs.all (·.zeroSized)⟩
    else none
  | "Enum", .other :: rest, cs =>
    if rest.all (·.typeId?.isSome) && cs.all (·.storable) then
      some ⟨true, cs.all (·.droppable), cs.all (·.duplicatable), false⟩
    else none
  | g, [.type w], [c] => wrappedInfo decl g w c
  | "Coupon", [.other], [] => some ⟨true, true, false, true⟩
  | "BoundedInt", [.value lo, .value hi], [] =>
    if boundedRange lo hi then some ⟨true, true, true, false⟩ else none
  | "BoundedIntGuarantee", [.value lo, .value hi], [] =>
    if guaranteeRange lo hi then some ⟨true, false, false, false⟩ else none
  | "U96LimbsLtGuarantee", [.value k], [] =>
    if 1 ≤ k && k ≤ 4 then some ⟨true, false, false, false⟩ else none
  | "CircuitInput", [.value i], [] => if 0 ≤ i then some componentInfo else none
  | g, [.type a, .type b], [_, _] =>
    if ["AddModGate", "SubModGate", "MulModGate"].contains g && isComponent decl a && isComponent decl b then
      some componentInfo
    else none
  | g, [], [] => fixedInfo g
  | _, _, _ => none

/-- Upstream's type info, as a relation: a declaration has permissions `i` when each of its
type arguments has permissions and `declInfo` maps them to `i`. Only finite, acyclic
derivations exist. -/
inductive HasInfo (decl : Nat → Option TypeDecl) : Nat → TypeInfo → Prop
  /-- One step of the rule over derived type arguments. -/
  | mk {n : Nat} {d : TypeDecl} {cs : List TypeInfo} {i : TypeInfo}
      (found : decl n = some d)
      (length : cs.length = d.typeArgs.length)
      (children : ∀ (k : Nat) (t : Nat) (c : TypeInfo),
        d.typeArgs[k]? = some t → cs[k]? = some c → HasInfo decl t c)
      (step : declInfo decl d cs = some i) : HasInfo decl n i

/-- A type has at most one set of permissions. -/
theorem HasInfo.unique {decl : Nat → Option TypeDecl} {n : Nat} {i j : TypeInfo}
    (hi : HasInfo decl n i) (hj : HasInfo decl n j) : i = j := by
  induction hi generalizing j with
  | @mk n d cs i found length _ step ih =>
    cases hj with
    | @mk _ d' cs' _ found' length' children' step' =>
      rw [found] at found'
      cases found'
      have : cs = cs' := by
        apply List.ext_getElem?
        intro k
        cases hk : cs[k]? with
        | none =>
          have : cs.length ≤ k := List.getElem?_eq_none_iff.mp hk
          exact (List.getElem?_eq_none_iff.mpr (by omega)).symm
        | some c =>
          have lt : k < cs.length := (List.getElem?_eq_some_iff.mp hk).1
          obtain ⟨t, ht⟩ : ∃ t, d.typeArgs[k]? = some t :=
            ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
          obtain ⟨c', hc'⟩ : ∃ c', cs'[k]? = some c' :=
            ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
          rw [hc', ih k t c ht hk (children' k t c' ht hc')]
      subst this
      rw [step] at step'
      exact Option.some.inj step'

example : fixedInfo "Felt252Dict" = none := rfl
example : guaranteeRange 0 4294967295 = true := by decide
example : guaranteeRange 0 255 = false := by decide
example : wrappedInfo (fun _ => none) "Uninitialized" 0 ⟨true, true, true, false⟩ =
    some ⟨false, true, false, false⟩ := rfl

end HairyCairoSpec.Sierra
