import HairyCairoChecker.Math.LocalToken

/-! # Nominal input provenance for checked casts

Trace each demanded variable through every predecessor in the same
function. A producing edge must have a recognized specialized signature
and the exact result slot. All of its own operands become new demands.
An untouched variable keeps its own AP-shifted reference. Back edges,
unknown producers, disconnected entries and ambiguous parameters fail.
-/

namespace HairyCairoChecker.Math.NarrowSource

open HairyCairoSpec HairyCairoSpec.Refine V1

/-- One concrete type with its exact storage, use permissions and identity. -/
def Scalar (p : V1.Sierra) (id : Nat) (name : String) (copy : Bool) : Prop :=
  id < 2^64 ∧
    (p.types.filter fun (j,d) => j == id || d.generic == name).map Prod.fst = [id] ∧
    (p.types.lookup id).map (fun d => (d.generic,d.args.length)) = some (name,0) ∧
    p.sizes.filter (·.1 == id) = [(id,⟨1,true⟩)] ∧
    p.declared.filter (·.1 == id) = [(id,[true,copy,copy,false])]

instance (p : V1.Sierra) (id : Nat) (name : String) (copy : Bool) :
    Decidable (Scalar p id name copy) := by
  unfold Scalar
  infer_instance

/-- Unique nominal type IDs and their exact declarations. -/
def scalarId (p : V1.Sierra) (name : String) (copy : Bool) : Option Nat := do
  let (id,_) ← p.types.find? (fun (_,d) => d.generic == name)
  if Scalar p id name copy then return id else none

/-- Accept only type arguments without a competing discriminant. -/
def types (d : V1.Decl) : Option (List Nat) := do
  guard (d.args.all fun a => a.getObj?.toOption.any fun obj => obj.size == 1)
  d.args.mapM typeArg

/-- Exact producer and consumer signature at one concrete declaration. -/
structure Role where
  /-- Required implementation. -/
  op : Impl
  /-- Nominal argument IDs in order. -/
  inputs : List Nat
  /-- Nominal result IDs by branch and slot. -/
  outputs : List (List Nat)
  deriving DecidableEq

/-- A closed inventory of permitted producers for a particular use. -/
abbrev Producers := V1.Decl → Option Role

/-- A concrete branch entering the queried statement. -/
structure Edge where
  /-- Originating statement. -/
  index : Nat
  /-- Invoked libfunc. -/
  lf : Nat
  /-- Its operands. -/
  args : List Nat
  /-- All branches, to check arities and branch order. -/
  branches : List SBranch
  /-- Which branch enters this statement. -/
  number : Nat
  /-- Results on this branch. -/
  results : List Nat

private def leaving (i j : Nat) : SStmt → List Edge
  | .invoke lf args bs =>
    (List.range bs.length).filterMap fun n => do
      let b ← bs[n]?
      guard (b.target.getD (i+1) == j)
      return ⟨i,lf,args,bs,n,b.results⟩
  | .ret _ => []

/-- All incoming branches, including nonlocal jumps and both sides of a join. -/
def preceding (p : V1.Sierra) (j : Nat) : List Edge :=
  (List.range p.stmts.size).flatMap fun i => (p.stmts[i]?.map (leaving i j)).getD []

theorem included {p : V1.Sierra} {i j lf n : Nat} {args : List Nat} {bs : List SBranch}
    {br : SBranch} (st : p.stmts[i]? = some (.invoke lf args bs)) (edge : bs[n]? = some br)
    (target : br.target.getD (i+1) = j) :
    ⟨i,lf,args,bs,n,br.results⟩ ∈ preceding p j := by
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr (Array.getElem?_eq_some_iff.mp st).choose, ?_⟩
  simp only [st, Option.map_some, Option.getD_some, leaving]
  apply List.mem_filterMap.mpr
  refine ⟨n, List.mem_range.mpr (List.getElem?_eq_some_iff.mp edge).choose, ?_⟩
  simp [edge, target, guard]

/-- The verified environments are those of the current artifact. -/
structure Context where
  /-- Sierra program. -/
  p : V1.Sierra
  /-- Exact assembly. -/
  c : V1.Casm
  /-- Exact certificate. -/
  t : Cert
  /-- Metadata passed to registry dispatch. -/
  m : Meta
  /-- Physical reference environments from the complete replay. -/
  r : Report
  /-- Only these producers can introduce an operand. -/
  roles : Producers

/-- One unique physical cell at a live variable. -/
def cell (u : Context) (i x : Nat) : Option RefExpr := do
  let env ← envAt u.r.envs i
  let [(_, [z])] := env.filter (·.1 == x) | none
  return [z]

/-- Function parameters correspond in order to the certificate input frame. -/
def parameter (u : Context) (i x ty : Nat) : Bool :=
  (u.p.funcs.filter (·.entry == i)).length == 1 &&
    (u.p.funcs.zip u.t.params).any fun (f,rs) =>
      f.entry == i && f.params.filter (fun (y,_) => y == x) == [(x,ty)] &&
      rs.length == f.params.length && rs[(f.params.map Prod.fst).idxOf x]? == cell u i x

/-- Demands are pairs of a variable and its required nominal type. -/
abbrev Need := Nat × Nat

/-- A recognized producer must name this result slot at its exact type.
Its argument types are obligations at the preceding statement. -/
def transfer (u : Context) (edge : Edge) (br : CBranch) (ty x : Nat) (r : RefExpr) :
    Option (List Need) := do
  let d ← u.p.libfuncs.lookup edge.lf
  let k ← u.roles d
  guard (u.p.implFor d (implCtx u.m u.c u.t edge.index) == some k.op)
  guard (edge.args.length == k.inputs.length)
  guard (edge.branches.map (·.results.length) == k.outputs.map List.length)
  let slot := edge.results.idxOf x
  guard (edge.results[slot]? == some x && br.refsOut[slot]? == some r)
  guard ((← k.outputs[edge.number]?)[slot]? == some ty)
  return edge.args.zip k.inputs

/-- Either the same untouched cell at the shifted position, or the exact
declared source slot. Neither case can bypass an incoming branch. -/
def demands (u : Context) (j x ty : Nat) (edge : Edge) : Option (List Need) := do
  guard (edge.index < j && Messages.owner u.p edge.index == Messages.owner u.p j)
  guard (decide (edge.args.Nodup ∧ edge.results.Nodup))
  let r ← cell u j x
  let br ← (← u.t.stmts[edge.index]?).branches[edge.number]?
  if edge.results.contains x then return ← transfer u edge br ty x r
  guard (!edge.args.contains x)
  let ref ← cell u edge.index x
  let ap ← br.apChange
  guard (ref.shift ap == r)
  return [(x,ty)]

/-- A finite derivation rooted at matching parameters or independently
recognized zero-input producers. Every incoming branch must justify the type. -/
inductive Origin (u : Context) : Nat → Nat → Nat → Prop
  /-- A unique physical entry parameter with no competing incoming edge. -/
  | entry {i x ty : Nat} (valid : (cell u i x).isSome)
      (root : parameter u i x ty) (none : preceding u.p i = []) : Origin u i x ty
  /-- A non-entry position requires a proof at every predecessor. -/
  | via {i x ty : Nat} (internal : Messages.owner u.p i ≠ i)
      (incoming : preceding u.p i ≠ [])
      (resolved : ∀ e ∈ preceding u.p i, (demands u i x ty e).isSome)
      (earlier : ∀ e ∈ preceding u.p i, ∀ xs, demands u i x ty e = some xs →
        ∀ a ∈ xs, Origin u e.index a.1 a.2) : Origin u i x ty

/-- A backward scan, decreasing fuel on every edge. Exhaustion rejects. -/
def verify (u : Context) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, i, x, ty =>
    let prev := preceding u.p i
    if Messages.owner u.p i == i then
      (cell u i x).isSome && parameter u i x ty && prev.isEmpty
    else !prev.isEmpty && prev.all fun e =>
      (demands u i x ty e).any fun xs => xs.all fun a => verify u fuel e.index a.1 a.2

theorem verified {u : Context} {fuel i x ty : Nat} (h : verify u fuel i x ty) :
    Origin u i x ty := by
  induction fuel generalizing i x ty with
  | zero => contradiction
  | succ fuel ih =>
    simp only [verify] at h
    split at h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      exact .entry h.1.1 h.1.2 h.2
    next ne =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      refine .via (by simpa using ne) h.1 ?_ ?_
      · intro e he
        have ok := List.all_eq_true.mp h.2 e he
        cases hd : demands u i x ty e <;> simp [hd] at ok ⊢
      · intro e he xs hd a ha
        have ok := List.all_eq_true.mp h.2 e he
        simp only [hd, Option.any_some] at ok
        exact ih (List.all_eq_true.mp ok a ha)

end HairyCairoChecker.Math.NarrowSource
