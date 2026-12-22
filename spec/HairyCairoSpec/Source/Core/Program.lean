import HairyCairoSpec.Source.FieldProgram
import HairyCairoSpec.Source.Contract
import HairyCairoSpec.Sierra.Libfunc

/-! # Derived source programs: the felt fragment (`derived-core/v1`)

A derived program is any complete unit accepted by the field reader. Every
declaration, in source order, is an entry of the program. An input selects one
declaration and supplies exactly as many field arguments as it declares. The
observation is the single field result, encoded as one Sierra value of one cell.

No target artifact, certificate or producer label enters this meaning. A unit
the reader rejects, or one without declarations, is not admissible; its input
type then has a single placeholder element so that the type stays inhabited,
and no proof can use it, because admission fails.
-/

namespace HairyCairoSpec.Source.Core

open HairyCairoSpec.Source.FieldProgram (Function)

/-- Every resolved declaration of a unit, in source order. -/
abbrev Program := List (String × Function)

/-- Read the complete unit with the field reader. -/
def read (bytes : ByteArray) : Except String Program := FieldProgram.readAll bytes

/-- Positional valuation of an argument list. A valid input never reads past its end. -/
def env (args : List Felt) : Nat → Felt := fun i => args.getD i 0

/-- A declaration exists at `entry` and receives exactly its arity of arguments.
A rejected or empty unit has only the placeholder `(0, [])`. -/
def Valid (bytes : ByteArray) (entry : Nat) (args : List Felt) : Prop :=
  match read bytes with
  | .ok (f :: fs) => ∃ g, (f :: fs)[entry]? = some g ∧ args.length = g.2.arity
  | _ => entry = 0 ∧ args = []

/-- One invocation of one declaration of the unit. -/
structure Input (bytes : ByteArray) where
  /-- Declaration position, in source order. -/
  entry : Nat
  /-- Field arguments, in parameter order. -/
  args : List Felt
  /-- The declaration exists and the arity matches. -/
  valid : Valid bytes entry args

/-- Source value of an invocation. The placeholder of an inadmissible unit is 0. -/
def value (bytes : ByteArray) (i : Input bytes) : Felt :=
  match read bytes with
  | .ok fs => match fs[i.entry]? with
    | some f => f.2.body.eval (env i.args)
    | none => 0
  | .error _ => 0

/-- The complete observation: one Sierra value with one field cell. -/
def result (bytes : ByteArray) (i : Input bytes) : List Sierra.Value := [[value bytes i]]

/-- The first declaration with all-zero arguments, or the placeholder. -/
def anchor (bytes : ByteArray) : Input bytes :=
  match h : read bytes with
  | .ok (f :: fs) => ⟨0, List.replicate f.2.arity 0, by
      unfold Valid
      rw [h]
      exact ⟨f, rfl, List.length_replicate⟩⟩
  | .ok [] => ⟨0, [], by unfold Valid; rw [h]; exact ⟨rfl, rfl⟩⟩
  | .error _ => ⟨0, [], by unfold Valid; rw [h]; exact ⟨rfl, rfl⟩⟩

/-- A unit is admitted when the reader accepts it and it has a declaration. -/
def Admitted (bytes : ByteArray) : Prop := ∃ f fs, read bytes = .ok (f :: fs)

/-- Admission fixes every source byte. The result is the source value. -/
def model (src : ByteArray) : Semantics ByteArray (Input src) (List Sierra.Value) where
  admissible bytes := bytes = src ∧ Admitted src
  possible _ i vs := vs = result src i
  honest _ i o := o = some (result src i)
  honest_possible h := Option.some.inj h

/-- An admitted unit has a defined, total source meaning. -/
theorem defined {src : ByteArray} (ok : Admitted src) : Defined (model src) src :=
  ⟨⟨anchor src⟩, ⟨rfl, ok⟩, fun _ => ⟨_, rfl⟩, fun _ h => by simp [model] at h⟩

/-- Every valid input of an admitted unit names a real declaration of the right arity. -/
theorem Input.lookup {src : ByteArray} {fs : Program} (h : read src = .ok fs) (i : Input src)
    (nonempty : fs ≠ []) :
    ∃ g, fs[i.entry]? = some g ∧ i.args.length = g.2.arity ∧
      value src i = g.2.body.eval (env i.args) := by
  have v := i.valid
  unfold Valid at v
  rw [h] at v
  match fs, nonempty, v with
  | f :: rest, _, ⟨g, hg, ha⟩ =>
    refine ⟨g, hg, ha, ?_⟩
    unfold value
    rw [h]
    simp only [hg]

end HairyCairoSpec.Source.Core
