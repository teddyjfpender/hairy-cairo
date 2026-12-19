import HairyCairoChecker.Math.Boolean
import HairyCairoChecker.Math.ScalarConstant
import HairyCairoChecker.Math.Struct
import HairyCairoSpec.Math.Frame

/-! # Storage layouts for uninitialized locals

Only widths and storage permissions are needed to reserve cells. In
particular, a dictionary entry, array or linear token carries no claim
here that any particular tuple is a valid initialized value.
-/

namespace HairyCairoChecker.Math.Frame

open HairyCairoSpec HairyCairoSpec.Math.Frame V1

/-- A single, unambiguous concrete type argument. -/
def argument (d : V1.Decl) : Option Nat := do
  let [a] := d.args | none
  let [("Type", _)] := (← a.getObj?.toOption).toList | none
  typeArg a

private def identifies (name : String) (ty : Nat) (entry : Nat × V1.Decl) : Bool :=
  entry.2.generic == name && entry.2.args.mapM typeArg == some [ty]

private def uniqueUnary (p : V1.Sierra) (name : String) (ty : Nat) : Option Nat := do
  let [(id, d)] := p.types.filter (identifies name ty) | none
  guard (argument d == some ty)
  return id

private structure Layout where
  width : Nat
  drop : Bool
  copy : Bool

private def dictValue (p : V1.Sierra) (ty : Nat) : Bool :=
  Boolean.nominal p .conj == some ty ||
    (p.types.lookup ty).any fun d =>
      ["felt252", "u8", "u16", "u32", "u64", "u128"].contains d.generic && d.args.isEmpty

private def deriveLayout (p : V1.Sierra) (id : Nat) (d : V1.Decl)
    (child : Nat → Option Layout) : Option Layout := do
  match d.generic with
  | "Struct" =>
    let (tag, ids) ← Struct.record p id
    guard ((p.types.filter fun (j, t) =>
      t.generic == "Struct" && Struct.record p j == some (tag, ids)).map Prod.fst == [id])
    let fields ← ids.mapM child
    return ⟨(fields.map (·.width)).sum, fields.all (·.drop), fields.all (·.copy)⟩
  | "Enum" =>
    let domain ← V1.Automatic.domain p id
    guard (Store.checkedTree p 64 4096 id &&
      V1.Automatic.properties p id == some [true, true, true, false])
    return ⟨domain.cells.length, true, true⟩
  | "Poseidon" | "Bitwise" | "System" =>
    guard (d.args.isEmpty && (p.types.filter fun (_, t) =>
      t.generic == d.generic && t.args.isEmpty).map Prod.fst == [id])
    return ⟨1, false, false⟩
  | "BoundedIntGuarantee" =>
    let exact := fun (args : List Lean.Json) => args.mapM valueArg == some [0, 2^32 - 1]
    guard (d.args.all (fun a => a.getObj?.toOption.any (·.size == 1)) && exact d.args &&
      (p.types.filter fun (_, t) => t.generic == d.generic && exact t.args).map Prod.fst == [id])
    return ⟨1, false, false⟩
  | "Array" | "Snapshot" | "Box" | "Felt252Dict" | "Felt252DictEntry" =>
    let ty ← argument d
    guard (uniqueUnary p d.generic ty == some id)
    let base ← child ty
    match d.generic with
    | "Array" => guard (base.width > 0); return ⟨2, base.drop, false⟩
    | "Snapshot" => guard (!base.copy); return ⟨base.width, true, true⟩
    | "Box" => return ⟨1, base.drop, base.copy⟩
    | _ =>
      guard (dictValue p ty && base.drop && base.width == 1)
      return ⟨1, false, false⟩
  | _ =>
    let kind ← ScalarConstant.kindAt p id
    guard (ScalarConstant.Scalar p id kind ∧ Math.ScalarConstant.Legal PRIME kind)
    return ⟨1, true, true⟩

private def layout (p : V1.Sierra) : Nat → Nat → Nat → Option Layout
  | 0, _, _ => none
  | fuel+1, budget, id => do
    let d ← p.types.lookup id
    guard (id < 2^64 && budget > 0 && d.args.length ≤ budget)
    let before := p.types.takeWhile (fun (j, _) => j != id)
    let shape ← deriveLayout p id d fun ty => do
      guard (["Array", "Box", "Felt252Dict", "Felt252DictEntry"].contains d.generic ||
        (before.lookup ty).isSome)
      layout p fuel (budget / d.args.length) ty
    guard (shape.width ≤ Sierra.maxTypeSize &&
      p.sizes.lookup id == some ⟨shape.width, true⟩ &&
      (p.declared.lookup id).all (· == [true, shape.drop, shape.copy, shape.width == 0]))
    return shape

/-- The sole nominal box for this payload, with a checked one-cell
layout. The contents are validated independently at the point of use. -/
def boxId (p : V1.Sierra) (ty : Nat) : Option Nat := do
  let id ← uniqueUnary p "Box" ty
  guard (id != ty && id < 2^64 && (← layout p 64 4096 id).width == 1)
  return id

/-- The successful snapshot-pop outputs for a copyable element. The
snapshot of such an element is the element type itself. -/
def snapshotPop (p : V1.Sierra) (ty : Nat) : Option (List Nat) := do
  let elem ← layout p 64 4096 ty
  guard (elem.copy && elem.width > 0)
  let array ← uniqueUnary p "Array" ty
  let snap ← uniqueUnary p "Snapshot" array
  guard (array < 2^64 && snap < 2^64 && (← layout p 64 4096 snap).width == 2)
  return [snap, ← boxId p ty]

/-- Check the entire stored type and its unique, non-storable wrapper. -/
def storage (p : V1.Sierra) (ty : Nat) : Option (Nat × Nat) := do
  let base ← layout p 64 4096 ty
  let u ← uniqueUnary p "Uninitialized" ty
  guard (ty != u && u < 2^64 && base.width > 0 &&
    ((p.types.takeWhile (fun (j, _) => j != u)).lookup ty).isSome &&
    p.sizes.lookup u == some ⟨base.width, false⟩ &&
    (p.declared.lookup u).all (· == [false, true, false, false]))
  return (u, base.width)

private theorem passed {q : Prop} [Decidable q] {u : Unit} :
    (guard q : Option Unit) = some u ↔ q := by
  cases u
  by_cases h : q <;> simp [guard, h]

theorem layouts {p : V1.Sierra} {x : Local}
    (h : storage p x.ty = some (x.wrapper, x.width)) :
    p.sizes.lookup x.ty = some ⟨x.width, true⟩ ∧
    p.sizes.lookup x.wrapper = some ⟨x.width, false⟩ ∧
    (p.declared.lookup x.wrapper).all (· == [false, true, false, false]) = true ∧
    ∃ t, (x.wrapper, t) ∈ p.types ∧ t.generic = "Uninitialized" ∧ argument t = some x.ty := by
  unfold storage at h
  obtain ⟨shape, packed, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u, named, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, flags, eq⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rfl, same⟩ := Prod.mk.inj (Option.some.inj eq)
  simp only [passed, Bool.and_eq_true, beq_iff_eq] at flags
  rw [← same]
  refine ⟨?_, flags.1.2, flags.2, ?_⟩
  · unfold layout at packed
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp packed
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, yes, eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    simp only [passed, Bool.and_eq_true, beq_iff_eq] at yes
    exact yes.1.2
  · unfold uniqueUnary at named
    split at named <;> try contradiction
    next id d selected =>
      obtain ⟨_, tag, eq⟩ := Option.bind_eq_some_iff.mp named
      cases eq
      have hit : (x.wrapper, d) ∈ p.types.filter (identifies "Uninitialized" x.ty) := by
        rw [selected]
        simp
      obtain ⟨mem, kind⟩ := List.mem_filter.mp hit
      simp only [identifies, Bool.and_eq_true, beq_iff_eq] at kind
      exact ⟨d, mem, kind.1, eq_of_beq (passed.mp tag)⟩

end HairyCairoChecker.Math.Frame
