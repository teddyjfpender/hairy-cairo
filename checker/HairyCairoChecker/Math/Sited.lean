import HairyCairoChecker.Math.Composite
import HairyCairoChecker.Math.Relation

/-! # Layout rules at an actual checked site

`store_local`, `downcast` and the address conversions consume a value whose
producer matters: a local that is still uninitialized, a word that the
declared source type bounds, an address of one nominal kind. They are
therefore never receipt-free. This file admits one of their layout rules
(`Direct.Rule`) at a statement only together with

* the verified reference environments of this program (`LocalStore.Bound`),
* the exact fragment the kernel checked there, its operands and its words,
* the operand and result types of the declaration (`Composite.role`), with
  every operand and result cell counted against the size table, and
* a checked derivation of every operand from an entry parameter or a typed
  result slot, over every incoming edge (`Composite.Verified`).

The mathematical meaning is the layout rule's own, for every width and every
reference. What a producer outside the packet operations guarantees about the
value it returned is not claimed here: the derivation is nominal.
-/

namespace HairyCairoChecker.Math.Sited

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine V1
open Composite (Need Scope Role role available live candidate Verified Origin)

/-- The layout, the operand and result types and the emitted fragment. -/
structure Instance (D : Direct.Rule) where
  /-- Libfunc id in the statement. -/
  lf : Nat
  /-- Layout of the rule. -/
  layout : D.L
  /-- Operand and result types by position. -/
  types : Role
  /-- Operand references. -/
  inputs : List RefExpr
  /-- The fragment. -/
  compiled : Compiled

variable {p : V1.Sierra} {D : Direct.Rule}

/-- Typed operands of the statement. -/
def required (u : Scope p) (q : Instance D) : List Need := u.site.args.zip q.types.inputs

/-- An operand has no binding after the statement, on any branch, unless the
branch introduces a result of the same name. -/
def consumed (u : Scope p) : Bool :=
  u.site.branches.all fun b => u.site.args.all fun x =>
    b.results.contains x || (LocalStore.binding u.report (b.target.getD (u.site.index+1)) x).isNone

/-- The libfunc, operands and branches of an invocation. -/
def calling (p : V1.Sierra) (i : Nat) : Option (Nat × List Nat × List (Option Nat × List Nat)) :=
  match p.stmts[i]? with
  | some (.invoke lf args brs) => some (lf,args,brs.map fun b => (b.target,b.results))
  | _ => none

/-- The declaration and its nominal types are the ones at this statement. -/
def Named (u : Scope p) (d : V1.Decl) (ctx : ImplCtx) (q : Instance D) : Prop :=
  (p.types.map Prod.fst).Nodup ∧ (p.declared.map Prod.fst).Nodup ∧
    (p.sizes.map Prod.fst).Nodup ∧ (p.libfuncs.map Prod.fst).Nodup ∧
    calling p u.site.index =
      some (q.lf,u.site.args,u.site.branches.map fun b => (b.target,b.results)) ∧
    (p.libfuncs.lookup q.lf).bind Composite.key = Composite.key d ∧
    ((Composite.key d).bind fun k => Composite.unique p.libfuncs k.1 k.2) = some q.lf ∧
    role p d ctx = some q.types ∧ u.site.args.length = q.types.inputs.length ∧
    u.site.branches.map (·.results.length) = q.types.outputs.map List.length ∧
    u.site.args.Nodup ∧ (∀ b ∈ u.site.branches, b.results.Nodup) ∧ consumed u = true

/-- The kernel's own fragment, references and words, with every operand and
result as wide as its type. -/
def Placed (u : Scope p) (ctx : ImplCtx) (q : Instance D) : Prop :=
  let s := u.site
  let c := q.compiled
  (envAt u.report.envs s.index).bind (fun e => Refine.Env.get e s.args) = some q.inputs ∧
    s.args.mapM (live u.report s.index) = some q.inputs ∧
    (required u q).all (available p u.report s.index) = true ∧
    ctx.outs.map (·.map fun r => some r.length) = q.types.outputs.map (·.map p.typeSize) ∧
    (D.impl q.layout).build (jumpOffset s.cert s.index s.branches) q.inputs = some c ∧
    compAt p s.image s.cert u.md u.report.envs s.index = some c ∧
    c.branches.map (·.outs) = ctx.outs ∧
    s.image.slice s.pc c.size = wordsOf c.code

/-- Everything a site rule checks. -/
def Supported (D : Direct.Rule) (u : Scope p) (d : V1.Decl) (ctx : ImplCtx) (q : Instance D) : Prop :=
  (Direct.family D).Admits p d ctx q.layout ∧ Named u d ctx q ∧ Placed u ctx q ∧
    Verified u (candidate u (required u q)) (required u q)

instance (u : Scope p) (d : V1.Decl) (ctx : ImplCtx) (q : Instance D) : Decidable (Named u d ctx q) := by
  unfold Named
  infer_instance

instance (u : Scope p) (ctx : ImplCtx) (q : Instance D) : Decidable (Placed u ctx q) := by
  unfold Placed
  infer_instance

instance (u : Scope p) (d : V1.Decl) (ctx : ImplCtx) (q : Instance D) :
    Decidable (Supported D u d ctx q) :=
  have : Decidable ((Direct.family D).Admits p d ctx q.layout) :=
    Layout.instDecidableAdmits (Direct.family D) p d ctx q.layout
  by unfold Supported; infer_instance

/-- Propose the instance from the program and the replay. -/
def identify (D : Direct.Rule) (u : Scope p) (d : V1.Decl) (ctx : ImplCtx) : Option (Instance D) := do
  let l ← Layout.resolve (Direct.family D) p d ctx
  let .invoke lf _ _ ← p.stmts[u.site.index]? | none
  let types ← role p d ctx
  let inputs ← u.site.args.mapM (live u.report u.site.index)
  let c ← compAt p u.site.image u.site.cert u.md u.report.envs u.site.index
  return ⟨lf,l.val,types,inputs,c⟩

/-- What a row of a site rule means. -/
structure Evidence (D : Direct.Rule) (u : Scope p) (d : V1.Decl) (ctx : ImplCtx) (q : Instance D) :
    Prop where
  /-- Every check, for this declaration at this statement. -/
  selected : Supported D u d ctx q
  /-- Every operand has a finite typed derivation over all incoming edges. -/
  sources : ∀ a ∈ required u q, Origin u u.site.index a
  /-- The rule's meaning at the layout, for all inputs, references and targets. -/
  meaning : Direct.Meaning D p d ctx q.layout
  /-- The fragment checked at this statement refines the relation at its own operands. -/
  fragment : q.compiled.Implements (D.sem q.layout) q.inputs

variable {u : Scope p} {d : V1.Decl} {ctx : ImplCtx} {q : Instance D}

theorem complete (ok : Supported D u d ctx q) : Evidence D u d ctx q where
  selected := ok
  sources := fun _ ha => Composite.rooted ok.2.2.2 ha
  meaning := Layout.complete ok.1
  fragment := Direct.refines ok.2.2.1.2.2.2.2.1

/-- The fragment is the one the kernel checked. -/
theorem placed (ok : Evidence D u d ctx q) :
    compAt p u.site.image u.site.cert u.md u.report.envs u.site.index = some q.compiled :=
  ok.selected.2.2.1.2.2.2.2.2.1

/-- Refuse an unsupported declaration, a missing derivation or a physical mismatch. -/
def resolve (D : Direct.Rule) (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) {site : Option Site}
    (b : LocalStore.Bound p site) (g : Composite.Graph p) :
    Option {q // Supported D (Composite.scope g b) d ctx q} := do
  let q ← identify D (Composite.scope g b) d ctx
  if ok : Supported D (Composite.scope g b) d ctx q then return ⟨q,ok⟩ else none

end HairyCairoChecker.Math.Sited
