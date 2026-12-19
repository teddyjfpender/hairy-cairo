import HairyCairoChecker.Math.CompositeEdges
import HairyCairoChecker.Math.CompositeRole
import HairyCairoChecker.Math.CursorOrigin

/-! # All incoming nominal sources of a packet

Demand the exact types of each transport input, following every reaching
edge. A backward search proposes marks. A separate checker validates each
mark independently, including every predecessor of every marked join.
Unknown producers, missing live slots, back edges and conflicting nominal
identities are refused. Calls and distinct typed producers are explicit
local boundaries. No recursive callee semantics are inferred.
-/

namespace HairyCairoChecker.Math.Composite

open HairyCairoSpec HairyCairoSpec.Refine V1
open NarrowSource (Edge)

/-- Concrete environment of the replayed fragment. -/
structure Scope (p : V1.Sierra) where
  /-- Immutable incoming edges. -/
  graph : Graph p
  /-- Original invocation. -/
  site : Site
  /-- Selected metadata. -/
  md : Meta
  /-- Verified reference environments. -/
  report : Report

variable {p : V1.Sierra}

/-- One demanded variable and nominal type. -/
abbrev Need := Nat × Nat

/-- A physical reference with one unambiguous variable binding. -/
def live (report : Report) (i x : Nat) : Option RefExpr := do
  let env ← envAt report.envs i
  let [(_,rs)] := env.filter (·.1 == x) | none
  return rs

/-- Check all named operands or outputs against actual physical widths. -/
def available (p : V1.Sierra) (r : Report) (i : Nat) (a : Need) : Bool :=
  (live r i a.1).any fun ref => p.typeSize a.2 == some ref.length

private def entry (u : Scope p) (i : Nat) (a : Need) : Bool :=
  (p.funcs.filter (·.entry == i)).length == 1 &&
    (p.funcs.zip u.site.cert.params).any fun (f,rs) =>
      f.entry == i && f.params.filter (fun (x,_) => x == a.1) == [a] &&
      rs.length == f.params.length && rs[(f.params.map Prod.fst).idxOf a.1]? == live u.report i a.1

/-- Actual dispatch and producer result slot. Check every argument width,
branch arity and selected result reference, even for local boundaries. -/
def producing (u : Scope p) (e : Edge) (br : CBranch) (a : Need) (ref : RefExpr) :
    Option (List Need) := do
  let d ← p.libfuncs.lookup e.lf
  let (label,params) ← key d
  guard (unique p.libfuncs label params == some e.lf)
  guard (label != "enum_match_v2" || u.site.cert.upstream == .cairo222)
  let k ← role p d (implCtx u.md u.site.image u.site.cert e.index)
  guard (e.args.length == k.inputs.length)
  let prior := e.args.zip k.inputs
  guard (prior.all (available p u.report e.index))
  guard (e.branches.map (·.results.length) == k.outputs.map List.length)
  let types ← k.outputs[e.number]?
  let pos := e.results.idxOf a.1
  guard (e.results[pos]? == some a.1 && br.refsOut[pos]? == some ref && types[pos]? == some a.2)
  return if k.transport then prior else []

/-- A producer proof names the exact watched argument, result slot and
corresponding live reference on this particular branch. -/
theorem producer_slot {u : Scope p} {e : Edge} {br : CBranch} {a : Need} {ref : RefExpr}
    {prior : List Need} (ok : producing u e br a ref = some prior) :
    let pos := e.results.idxOf a.1
    ∃ d k, p.libfuncs.lookup e.lf = some d ∧
      role p d (implCtx u.md u.site.image u.site.cert e.index) = some k ∧
      e.args.length = k.inputs.length ∧ e.branches.map (·.results.length) = k.outputs.map List.length ∧
      e.results[pos]? = some a.1 ∧ br.refsOut[pos]? = some ref ∧
      k.outputs[e.number]?.bind (fun xs => xs[pos]?) = some a.2 ∧
      prior = if k.transport then e.args.zip k.inputs else [] := by
  simp only [producing,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,hd,⟨_,_⟩,_,h⟩ := ok
  obtain ⟨_,_,_,_,k,hk,_,args,_,_,_,sizes,types,ht,_,slot,h⟩ := h
  simp only [guard] at args sizes slot
  split at args <;> try contradiction
  next argc =>
    split at sizes <;> try contradiction
    next arities =>
      split at slot <;> try contradiction
      next exactSlot =>
        cases h
        simp only [Bool.and_eq_true,beq_iff_eq] at exactSlot
        exact ⟨d,k,hd,hk,eq_of_beq argc,eq_of_beq arities,exactSlot.1.1,exactSlot.1.2,
          by rw [ht]; exact exactSlot.2,rfl⟩

/-- Every non-consuming edge keeps both the variable name and the shifted
physical expression. A result must come from its specified slot instead. -/
def demands (u : Scope p) (i : Nat) (a : Need) (e : Edge) : Option (List Need) := do
  guard (e.index < i && Messages.owner p e.index == Messages.owner p i)
  guard (decide (e.args.Nodup ∧ e.results.Nodup))
  let ref ← live u.report i a.1
  let br ← (← u.site.cert.stmts[e.index]?).branches[e.number]?
  guard (br.refsOut.length == e.results.length)
  if e.results.contains a.1 then return ← producing u e br a ref
  guard (!e.args.contains a.1)
  let old ← live u.report e.index a.1
  guard (StoreCursor.Origin.carry br.apChange old == some ref)
  return [a]

/-- Candidate demands indexed by their exact statement. -/
abbrev Marks := Array (List Need)

/-- A single reverse pass. No correctness property relies on search success. -/
def candidate (u : Scope p) (target : List Need) : Marks := Id.run do
  let n := min p.stmts.size (u.site.index + 1)
  let mut w := (Array.replicate n []).setIfInBounds u.site.index target
  for i in (List.range n).reverse do
    for a in w[i]?.getD [] do
      for e in incoming u.graph i do
        let some prior := demands u i a e | continue
        if !prior.isEmpty then
          w := w.modify e.index fun old => prior.foldl (fun acc b =>
            if acc.contains b then acc else b :: acc) old
  return w

/-- Containment of all required demands, checked independently of search. -/
def covers (w : Marks) (i : Nat) (required : List Need) : Bool :=
  required.all fun a => (w[i]?.getD []).contains a

private def approved (u : Scope p) (w : Marks) (i : Nat) (a : Need) : Bool :=
  let prev := incoming u.graph i
  available p u.report i a &&
    if Messages.owner p i == i then entry u i a && prev.isEmpty
    else !prev.isEmpty && prev.all fun e =>
      e.index < i && (demands u i a e).any (covers w e.index)

/-- Check the proposed closure and all its edges, including predecessor
branches not taken in the concrete run. -/
def Verified (u : Scope p) (w : Marks) (target : List Need) : Prop :=
  covers w u.site.index target ∧
    (List.range w.size).all fun i =>
      let row := w[i]?.getD []
      decide (row.map Prod.fst).Nodup && row.all (approved u w i)

instance (u : Scope p) (w : Marks) (target : List Need) : Decidable (Verified u w target) := by
  unfold Verified
  infer_instance

/-- A finite proof from a physical entry parameter or a declared output
of a recognized producer. Every intermediate transport is followed. -/
inductive Origin (u : Scope p) : Nat → Need → Prop
  /-- Unique parameter in the actual frame, with no other incoming edge. -/
  | parameter {i : Nat} {a : Need} (present : available p u.report i a)
      (root : entry u i a) (none : incoming u.graph i = []) : Origin u i a
  /-- Each predecessor independently justifies the same nominal value. -/
  | join {i : Nat} {a : Need} (present : available p u.report i a)
      (internal : Messages.owner p i ≠ i) (existsEdge : incoming u.graph i ≠ [])
      (found : ∀ e ∈ incoming u.graph i, (demands u i a e).isSome)
      (prior : ∀ e ∈ incoming u.graph i, ∀ xs, demands u i a e = some xs →
        ∀ b ∈ xs, Origin u e.index b) : Origin u i a

/-- Independent of how the marks were found. -/
theorem origin {u : Scope p} {w : Marks} {target : List Need} (h : Verified u w target)
    {i : Nat} {a : Need} (demand : a ∈ w[i]?.getD []) : Origin u i a := by
  induction i using Nat.strongRecOn generalizing a with
  | ind i ih =>
    have hi : i < w.size := by
      by_cases hn : i < w.size
      · exact hn
      simp [Array.getElem?_eq_none (Nat.le_of_not_gt hn)] at demand
    have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi))
    have ok := List.all_eq_true.mp row.2 a demand
    simp only [approved,Bool.and_eq_true] at ok
    obtain ⟨ready,ok⟩ := ok
    split at ok
    · simp only [Bool.and_eq_true,List.isEmpty_iff] at ok
      exact .parameter ready ok.1 ok.2
    next ne =>
      simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
      refine .join ready (by simpa using ne) ok.1 ?_ ?_
      · intro e he
        have prior := List.all_eq_true.mp ok.2 e he
        cases hd : demands u i a e <;> simp [hd] at prior ⊢
      · intro e he xs hd b hb
        have prior := List.all_eq_true.mp ok.2 e he
        simp only [Bool.and_eq_true,decide_eq_true_eq,hd,Option.any_some] at prior
        exact ih e.index prior.1 (List.contains_iff_mem.mp (List.all_eq_true.mp prior.2 b hb))

theorem rooted {u : Scope p} {w : Marks} {target : List Need} (ok : Verified u w target)
    {a : Need} (ha : a ∈ target) : Origin u u.site.index a :=
  origin ok (List.contains_iff_mem.mp (List.all_eq_true.mp ok.1 a ha))

/-- Even a predecessor omitted by search must have an exact source derivation. -/
theorem before {u : Scope p} {i j lf n : Nat} {a : Need} {args : List Nat} {bs : List SBranch}
    {b : SBranch} (h : Origin u j a) (inv : p.stmts[i]? = some (.invoke lf args bs))
    (arm : bs[n]? = some b) (dst : b.target.getD (i+1) = j) :
    ∃ xs, demands u j a ⟨i,lf,args,bs,n,b.results⟩ = some xs ∧ ∀ y ∈ xs, Origin u i y := by
  have member := included u.graph inv arm dst
  cases h with
  | parameter _ _ root => simp [root] at member
  | join _ _ _ found prior =>
    obtain ⟨xs,hx⟩ := Option.isSome_iff_exists.mp (found _ member)
    exact ⟨xs,hx,prior _ member xs hx⟩

end HairyCairoChecker.Math.Composite
