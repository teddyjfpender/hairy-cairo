import HairyCairoChecker.LirSierra
import HairyCairoChecker.Matching.Operations
import HairyCairoSpec.Simulation.Lowered

/-! # Accepted Lowered programs through the simulation library

`LirSierra.check` is unchanged. For what it accepts, `placed_twin` gives equality of all finished
runs, events, stuck states and divergence, where `LirSierra.backward` and `backward_ill` relate
finished and ill-typed executions one at a time. No receipt or gate uses this module.
See docs/spec/22-simulation.md section 22.9.
-/

namespace HairyCairoChecker.Matching

open Lean (Json)
open HairyCairoChecker.V1 HairyCairoChecker.LirSierra
open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine HairyCairoSpec.Simulation
open HairyCairoSpec.Source (Defined Preserves)

variable {I E R : Type}

/-- The function selected by an invocation, its parameters and the arguments. -/
def entry (inv : I → Nat × List Refine.Value) (p : V1.Sierra) (i : I) : Option Entry :=
  p.funcs[(inv i).1]?.map fun f => (f.entry, f.params.map (·.1), (inv i).2)

/-- Sierra with the meaning used by the complete downstream kernel. -/
def target (legal : V1.Sierra → Prop) (md : Meta) (inv : I → Nat × List Refine.Value)
    (enforced reference : I → RunContext → Prop) (sub : ∀ i H, reference i H → enforced i H)
    (shown : Decl → Events E) (decode : List Refine.Value → R → Prop) : Machine V1.Sierra I E R :=
  sierraMachine legal (fun p => strictMeaning p md)
    (fun p i => (entry inv p i).map fun e => (e.1, Env.ofList e.2.1 e.2.2))
    (fun _ => enforced) (fun _ => reference) (sub _ _)
    (fun p => (statementEvents shown p).sierra (strictMeaning p md))
    fun _ => decode

/-- The blocks as `LirSierra` reconstructs them, with typed names and block positions. -/
def placed (md : Meta) (inv : I → Nat × List Refine.Value)
    (enforced reference : I → RunContext → Prop) (sub : ∀ i H, reference i H → enforced i H)
    (shown : Decl → Events E) (decode : List Refine.Value → R → Prop) : Machine Translation I E R :=
  loweredMachine (fun _ => True) (·.code md)
    (fun v i => (entry inv v.target i).map fun e =>
      let g := v.source.layout.scope e.1
      (g, v.source.layout.point e.1, Core.Lir.parameters (Core.Lir.names g e.2.1) e.2.2))
    (fun _ => enforced) (fun _ => reference) (sub _ _)
    (fun v => (statementEvents shown v.target).lowered (v.code md))
    fun _ => decode

variable {lir sierra cert : Json} {lh sh : String} {v : Translation} {md : Meta}
  {inv : I → Nat × List Refine.Value} {enforced reference : I → RunContext → Prop}
  {sub : ∀ i H, reference i H → enforced i H} {shown : Decl → Events E}
  {decode : List Refine.Value → R → Prop} {legal : V1.Sierra → Prop}

private theorem image (ok : check lir sierra cert lh sh = .ok v) :
    v.code md = Core.Lir.resolve v.source.layout (strictMeaning v.target md) := by
  unfold Translation.code; rw [exact_image ok]

/-- Every accepted translation moves in step, for all metadata, invocations and contexts. -/
theorem placed_twin (ok : check lir sierra cert lh sh = .ok v) :
    Twin (placed md inv enforced reference sub shown decode)
      (target legal md inv enforced reference sub shown decode) v v.target (fun _ v w => v = w)
      (fun _ _ _ => Lowered.Twin.Rel v.source.layout) :=
  lowered_twin (layout := fun v : Translation => v.source.layout)
    (code := fun v : Translation => v.code md) (code' := fun p => strictMeaning p md)
    (entry := fun v => entry inv v.target) (entry' := entry inv)
    (sub := @fun i H => sub i H) (ev := fun v => statementEvents shown v.target)
    (ev' := statementEvents shown) (decode := decode) (p := v) (q := v.target) (image ok) rfl rfl

/-- **Accepted Lowered programs are preserved.** -/
theorem placed_preserves (ok : check lir sierra cert lh sh = .ok v) (readable : legal v.target)
    (d : Defined (placed md inv enforced reference sub shown decode).semantics v)
    (settled : (placed md inv enforced reference sub shown decode).Settled v) :
    Preserves (placed md inv enforced reference sub shown decode).semantics
      (target legal md inv enforced reference sub shown decode).semantics v v.target :=
  (placed_twin ok).preserves readable d settled

/-- The same from facts about the Sierra program alone. -/
theorem placed_preserves_back (ok : check lir sierra cert lh sh = .ok v)
    (d : Defined (target legal md inv enforced reference sub shown decode).semantics v.target)
    (settled : (target legal md inv enforced reference sub shown decode).Settled v.target) :
    Preserves (placed md inv enforced reference sub shown decode).semantics
      (target legal md inv enforced reference sub shown decode).semantics v v.target :=
  placed_preserves ok d.legal ((placed_twin ok).flip.defined trivial d)
    ((placed_twin ok).flip.settled settled)

/-- `LirSierra.backward` with its converse, from the step relation. -/
theorem placed_returns (ok : check lir sierra cert lh sh = .ok v) {H : RunContext} {pc : Nat}
    {params : List Nat} {args vs : List Refine.Value} :
    let l := v.source.layout
    let g := l.scope pc
    Core.Lir.Returns (v.code md) H g (l.point pc)
        (Core.Lir.parameters (Core.Lir.names g params) args) vs ↔
      Refine.Returns (strictMeaning v.target md) H pc (Env.ofList params args) vs := by
  dsimp only
  rw [image ok, Core.Lir.parameters_related]
  exact Lowered.returns_iff

/-- `LirSierra.backward_ill` with its converse, from the step relation. -/
theorem placed_ill (ok : check lir sierra cert lh sh = .ok v) {H : RunContext} {pc : Nat}
    {params : List Nat} {args : List Refine.Value} :
    let l := v.source.layout
    let g := l.scope pc
    Core.Lir.IllTyped (v.code md) H g (l.point pc)
        (Core.Lir.parameters (Core.Lir.names g params) args) ↔
      Refine.IllTyped (strictMeaning v.target md) H pc (Env.ofList params args) := by
  dsimp only
  rw [image ok, Core.Lir.parameters_related]
  exact Lowered.ill_iff

end HairyCairoChecker.Matching
