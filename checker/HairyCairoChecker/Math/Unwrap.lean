import HairyCairoChecker.Math.Relation

/-! # Removing NonZero from a curve point

`unwrap_non_zero<EcPoint>` returns the two coordinates of its operand
unchanged. The registry's builder emits no code.

The numeric types belong to `hc-math/cast/v1`, which also knows their domain
and that the value differs from zero. This rule refuses them, so a wrapper
without any value, such as `NonZero<BoundedInt<0, 0>>`, is never covered.
Nothing is claimed here about the point itself.
-/

namespace HairyCairoChecker.Math.Unwrap

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Casm
open HairyCairoSpec.Refine hiding Value
open HairyCairoChecker.V1

/-- Rules version. -/
def version := "hc-math/unwrap/v1"

/-- The argument is the nominal curve point and has a wrapper, both of two
cells. Type IDs are unique and the argument is nothing but a type. -/
def typed (p : V1.Sierra) (d : V1.Decl) : Bool :=
  decide (p.types.map Prod.fst).Nodup && d.args.all (fun a => a.getObj?.toOption.any fun obj => obj.size == 1) &&
  match d.args.mapM V1.typeArg with
  | some [t] => (p.types.lookup t).any (fun base => base.generic == "EcPoint" && base.args.isEmpty) &&
      p.typeSize t == some 2 && p.types.any fun (id, w) =>
        w.generic == "NonZero" && w.args.mapM V1.typeArg == some [t] && p.typeSize id == some 2
  | _ => false

/-- The family record. -/
def relation : Direct.Relation where
  key := "unwrap"
  version := version
  L := Unit
  deq := inferInstance
  inventory := ["unwrap_non_zero"]
  names := fun _ => ["unwrap_non_zero"]
  arity := fun _ => 1
  typed := fun p d _ => typed p d
  select := fun _ i => match i with
    | .passthrough => some ()
    | _ => none
  Legal := fun _ => True
  legal := fun _ => inferInstance
  impl := fun _ => .passthrough
  sem := fun _ => passthrough
  sem_eq := fun _ _ => rfl
  helper := fun _ => rfl
  account := fun _ => rfl
  det := by
    rintro _ - vs b b' ws ws' - ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  sample := fun _ _ => ⟨[[0, 0]], 0, _, trivial, rfl, rfl⟩
  total := fun _ _ _ _ _ _ _ _ _ => rfl

/-- The rule. -/
def rule : Direct.Rule := relation.rule

/-- The layout family. -/
def family : Layout.Family := Direct.family rule

open Direct (slots codeOf)

/-- The two coordinates of a curve point. No code runs. -/
theorem witness : Direct.Realized rule () [[3, 5]] := by
  derive_frame .passthrough on [slots 0] cells [(50, 3), (51, 5)]
    to ⟨1, 60, 50⟩ steps 0 legal trivial typed trivial

end HairyCairoChecker.Math.Unwrap
