import HairyCairoChecker.SierraCasm.Guarantees
import HairyCairoSpec.Simulation.Relocate

/-! # What an operation does, from its declaration

`strictMeaning` gives a meaning to statement `i` of a whole Sierra program. Here the same relation
is found from a declaration and the metadata of one site, without any statement. A program whose
statements are not yet Sierra statements can then have a meaning of its own.
-/

namespace HairyCairoChecker.Matching

open HairyCairoChecker.V1
open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine HairyCairoSpec.Simulation

/-- The declarations of a program, without statements or functions. -/
structure Declarations where
  /-- Types by id. -/
  types : List (Nat × Decl)
  /-- Libfuncs by id. -/
  libfuncs : List (Nat × Decl)
  /-- Sizes of the types. -/
  sizes : TypeSizes
  /-- Explicit type properties. -/
  declared : List (Nat × List Bool)
  /-- Selected by the verifier, as in `V1.Sierra`. -/
  compactProducts : Bool
  /-- Selected by the verifier, as in `V1.Sierra`. -/
  compactDivisions : Bool

/-- The declarations of a Sierra program. -/
def declarationsOf (p : V1.Sierra) : Declarations :=
  ⟨p.types, p.libfuncs, p.sizes, p.declared, p.compactProducts, p.compactDivisions⟩

/-- What the declarations leave open at each site. -/
structure Sites where
  /-- Gas amounts. -/
  amounts : Meta
  /-- The word split at this site hands its guarantee to a caller, so its arithmetic is not yet
  established there (`V1.exportsAt`). It concerns `u128_to_u32_guarantees` alone. -/
  exported : Nat → Bool

/-- The sites of a Sierra program. -/
def sitesOf (p : V1.Sierra) (md : Meta) : Sites := ⟨md, exportsAt p md⟩

namespace Declarations

/-- A program with these declarations and nothing to run. -/
def program (d : Declarations) : V1.Sierra where
  types := d.types
  libfuncs := d.libfuncs
  stmts := #[]
  funcs := []
  sizes := d.sizes
  declared := d.declared
  compactProducts := d.compactProducts
  compactDivisions := d.compactDivisions

/-- The relation of a declaration at a site. The arithmetic guarantees are included, as in
`strictMeaning`. Calls have none: their meaning is not local. -/
def operation (d : Declarations) (s : Sites) : Operations := fun lib site =>
  (d.libfuncs.lookup lib).bind fun decl =>
  (d.program.implFor decl (metaCtx s.amounts site)).map fun
    | .mulWitness => fun _ => productDeferred.strong
    | .wordWitness => if s.exported site then Impl.wordWitness.sem else fun _ => wordDeferred.strong
    | .doubleDiv => fun _ => doubleDivDeferred.strong
    | .quadDiv => fun _ => quadDivDeferred.strong
    | .inverse => fun _ => Sierra.guaranteedInverse
    | impl => impl.sem

/-- The events of each declaration. -/
def events {E : Type} (d : Declarations) (shown : Decl → Events E) (lib : Nat) : Events E :=
  match d.libfuncs.lookup lib with
  | some decl => shown decl
  | none => fun _ _ _ _ => []

end Declarations

/-- The events of a Sierra program, by statement. -/
def statementEvents {E : Type} (shown : Decl → Events E) (p : V1.Sierra) : Events E := fun i =>
  match p.stmts[i]? with
  | some (.invoke lf _ _) => (declarationsOf p).events shown lf i
  | _ => fun _ _ _ => []

variable {p : V1.Sierra} {md : Meta} {i lf : Nat} {args : List Nat} {brs : List SBranch}

/-- No implementation depends on the statements. -/
theorem implFor_declarations (d : Decl) (ctx : ImplCtx) :
    (declarationsOf p).program.implFor d ctx = p.implFor d ctx := rfl

/-- **The declaration determines the statement.** Where an invocation is not a call, `strictMeaning`
is the relation of its declaration at its site. -/
theorem operation_meaning (hs : p.stmts[i]? = some (.invoke lf args brs))
    (h : ∀ d, p.libfuncs.lookup lf = some d → calleeOf p d = none ∨ strictMeaning p md i = none) :
    ((declarationsOf p).operation (sitesOf p md) lf i).map
      (PStmt.invoke · args (branchTargets i brs)) = strictMeaning p md i := by
  unfold Declarations.operation
  simp only [implFor_declarations]
  show ((p.libfuncs.lookup lf).bind fun decl => (p.implFor decl (metaCtx md i)).map _).map _ = _
  cases hd : p.libfuncs.lookup lf with
  | none =>
    simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, sourceAt, meaning,
      hs, hd]
  | some d =>
    cases hi : p.implFor d (metaCtx md i) with
    | none =>
      simp only [hi, Option.bind_some, Option.map_none]
      rcases h d hd with h | h
      · simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, sourceAt,
          meaning, hs, hd, hi, h]
      · exact h.symm
    | some impl =>
      have src : sourceAt p md i = some (impl, args, brs) := by simp [sourceAt, hs, hd, hi]
      have m := meaning_of_sourceAt src
      simp only [hi, Option.bind_some, Option.map_some, sitesOf]
      cases impl
      case wordWitness =>
        by_cases e : exportsAt p md i = true <;>
          simp [strictMeaning, arithmeticMeaning, deferredAt, src, m, e]
      all_goals
        simp [strictMeaning, exportsAt, arithmeticMeaning, deferredAt, withInversion, src, m]

end HairyCairoChecker.Matching
