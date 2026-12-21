import HairyCairoChecker.SierraCasm.OutcomeRun
import HairyCairoChecker.LirSierra

/-! # A common semantic typing contract for the two whole-program policies

Both policies must supply a typed return family on every legal argument
at every function. Raw deterministic results use a singleton family.
Terminal allocation can change the rendered pointer, never the outcome.
The program, solved metadata, evidence and report are common to all uses.
-/

namespace HairyCairoChecker.V1.Semantic

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

/-- Which of the two proofs was constructed for every function. -/
inductive Mode where
  /-- One grouped return, independent of memory and the rendering pointer. -/
  | deterministic
  /-- Exactly one typed outcome, possibly with different allocation addresses. -/
  | family
  deriving DecidableEq

/-- Proof-bearing selection. A failure of both analyses is always a refusal. -/
inductive Accepted (p : Sierra) (c : Casm) (t : Cert) (md : Meta) (r : Report) : Mode → Prop where
  /-- No raw output ambiguity. -/
  | deterministic (ok : Automatic.check p c t md = .ok r) : Accepted p c t md r .deterministic
  /-- Retain the exact postcondition and free address. -/
  | family (ok : AutomaticOutcome.check p c t md = .ok r) : Accepted p c t md r .family

/-- Keep the stronger raw uniqueness guarantee whenever it is available.
There is no fallback to a mere backend receipt. -/
def check (p : Sierra) (c : Casm) (t : Cert) (md : Meta) :
    Except String {x : Mode × Report // Accepted p c t md x.2 x.1} := do
  match h : Automatic.check p c t md with
  | .ok r => return ⟨(.deterministic,r),.deterministic h⟩
  | .error unique =>
    match g : AutomaticOutcome.check p c t md with
    | .ok r => return ⟨(.family,r),.family g⟩
    | .error family =>
      -- When no named policy describes the program, report how far the
      -- type-driven layout gets. It never accepts here.
      let family := if !family.endsWith "unsupported result layout" then family else
        match AutomaticOutcome.checkGeneric p c t md with
        | .error e => if e.startsWith "OBL-AUTO-OUTCOME: " then e else s!"OBL-AUTO-OUTCOME: {e}"
        | .ok _ => "OBL-AUTO-OUTCOME: the type-driven layout types every function; not a semantic policy yet"
      throw s!"OBL-SEMANTIC: {unique} / {family}"

variable {p : Sierra} {c : Casm} {t : Cert} {md : Meta} {r : Report} {mode : Mode}
  {f : SFunc} {args : List Sierra.Value} {o : Outcome}

/-- Every accepted entry has an inhabited domain in a complete program. -/
theorem Accepted.complete (h : Accepted p c t md r mode) :
    checkComplete p c t md = .ok r ∧ p.funcs ≠ [] ∧
    ∀ g ∈ p.funcs, ∃ xs, Automatic.Admissible p g xs := by
  cases h with
  | deterministic ok => exact ⟨Automatic.complete ok,Automatic.nonvacuous ok⟩
  | family ok => exact ⟨AutomaticOutcome.complete ok,AutomaticOutcome.nonvacuous ok⟩

/-- The type of an observable result is read from the checked declaration. -/
def Allowed (p : Sierra) (f : SFunc) (o : Outcome) : Mode → Prop
  | .deterministic =>
    ∃ vs types, o = .success vs ∧ Automatic.outputDomains p f = some types ∧ Typed types vs
  | .family => ∃ goal, AutomaticOutcome.post p f = some goal ∧ goal.Admit o

/-- Grouped raw cells uniquely select the admitted outcome. -/
theorem Allowed.unique {z : Outcome} {x y : Felt} (a : Allowed p f o mode)
    (b : Allowed p f z mode) (same : o.render x = z.render y) : o = z := by
  cases mode with
  | deterministic =>
    obtain ⟨_,_,rfl,_⟩ := a
    obtain ⟨_,_,rfl,_⟩ := b
    exact congrArg _ same
  | family =>
    obtain ⟨g,hg,ao⟩ := a
    obtain ⟨k,hk,bz⟩ := b
    cases Option.some.inj (hg.symm.trans hk)
    exact AutomaticOutcome.unambiguous ao bz same

/-- All contexts share exactly this set of raw returns. No instruction
on an alternative arm may be ill-typed. -/
def Exact (p : Sierra) (md : Meta) (f : SFunc) (args : List Sierra.Value) (o : Outcome) : Prop :=
  let P := strictMeaning p md
  let V := Refine.Env.ofList (f.params.map Prod.fst) args
  ∀ H, ¬ IllTyped P H f.entry V ∧ ∀ ys, Returns P H f.entry V ys ↔ ∃ x, ys = o.render x

/-- All qualifying machine returns select a member of the same family.
The existence of a machine run requires its own witness. -/
def Machine (p : Sierra) (c : Casm) (t : Cert) (md : Meta) (r : Report) (f : SFunc)
    (args : List Sierra.Value) (o : Outcome) : Prop :=
  ∀ m b s u, Automatic.Run p c t md r f args m b s u →
    ∃ ptr, (stackRef (o.render ptr).flatten.length).eval m u = some (o.render ptr).flatten ∧
      u.fp = s.fp

/-- No ill-typed alternative, no uninhabited function, no weakening the
postcondition to accept a convenient machine result. -/
theorem Accepted.sound (h : Accepted p c t md r mode)
    (hf : f ∈ p.funcs) (ha : Automatic.Admissible p f args) :
    p.sizesOf (f.params.map Prod.snd) = .ok (args.map List.length) ∧
    ∃ o, Allowed p f o mode ∧ Exact p md f args o ∧ Machine p c t md r f args o := by
  cases h with
  | deterministic ok =>
    obtain ⟨vs,ev⟩ := Automatic.evaluate_total ok hf ha
    obtain ⟨types,outs,good⟩ := (Automatic.evaluate_sound ev ⟨fun _ => none,0⟩).2.1
    refine ⟨(Automatic.progress ok hf ha ⟨fun _ => none,0⟩).1,
      .success vs,⟨vs,types,rfl,outs,good⟩,?_,?_⟩
    · intro H
      obtain ⟨_,_,safe,run,unique⟩ := Automatic.evaluate_sound ev H
      refine ⟨safe, fun ys => ⟨fun ret => ⟨0,unique ys ret⟩,?_⟩⟩
      rintro ⟨_,rfl⟩
      exact run
    · exact fun _ _ _ _ run => ⟨0,Automatic.check_evaluated_sound ok ev run⟩
  | family ok =>
    obtain ⟨sizes,_,out,ev,allowed,_⟩ := AutomaticOutcome.progress ok hf ha ⟨fun _ => none,0⟩
    refine ⟨sizes,out,allowed,?_,?_⟩
    · intro H
      have fam := (AutomaticOutcome.evaluate_sound ev H).2.2
      exact ⟨fam.safe,fam.exact⟩
    · intro m b s u run
      obtain ⟨z,ptr,eq,_,result⟩ := AutomaticOutcome.check_sound ok ha run
      cases Except.ok.inj (ev.symm.trans eq)
      exact ⟨ptr,result⟩

-- Project the frame invariant directly from each accepted backend.
-- This keeps downstream proofs independent of the metadata projection.
private theorem Accepted.frames (h : Accepted p c t md r mode) : Linear.verify p md r.envs := by
  cases h with
  | deterministic typed =>
    obtain ⟨ok,full⟩ := checkComplete_ok (Automatic.complete typed)
    exact check_linear ok full
  | family typed =>
    obtain ⟨ok,full⟩ := checkComplete_ok (AutomaticOutcome.complete typed)
    exact check_linear ok full

/-- Every admitted outcome is realized with exact variable consumption
at each activation. Conversely, such a derivation must belong to the
checked family. Nothing here assumes a particular heap assignment. -/
theorem Accepted.linear (h : Accepted p c t md r mode)
    (hf : f ∈ p.funcs) (ha : Automatic.Admissible p f args) :
    ∃ o, Allowed p f o mode ∧ Machine p c t md r f args o ∧
      ∀ H, let P := strictMeaning p md
           let V := Refine.Env.ofList (f.params.map Prod.fst) args
           ¬ IllTyped P H f.entry V ∧
           ∀ vs, Linear.Execution P H f.entry V vs ↔ ∃ ptr, vs = o.render ptr := by
  obtain ⟨_,o,allowed,exactness,machine⟩ := h.sound hf ha
  obtain ⟨ins,params,typed⟩ := ha
  have n := congrArg List.length typed.sizes
  have k := mapM_length params
  simp only [List.length_map] at n k
  refine ⟨o,allowed,machine,fun H => ⟨(exactness H).1,fun vs => ⟨?_,?_⟩⟩⟩
  · exact fun run => ((exactness H).2 vs).mp run.returns
  · exact fun ret => Linear.at_entry h.frames hf (by omega)
      (((exactness H).2 vs).mpr ret)

/-- Each reachable invocation has a complete, nonrepeated operand vector
and satisfies its actual libfunc precondition. Even paths through nested
calls are covered, without assuming a later return. -/
theorem Accepted.ready {H : RunContext} {i : Nat} {V : Refine.Env Refine.Value}
    {sem : ExecSem} {xs : List Nat} {brs : List (Nat × List Nat)}
    (h : Accepted p c t md r mode) (hf : f ∈ p.funcs) (ha : Automatic.Admissible p f args)
    (path : Linear.Prefix (strictMeaning p md) H f.entry
      (Refine.Env.ofList (f.params.map Prod.fst) args) i V)
    (code : strictMeaning p md i = some (.invoke sem xs brs)) :
    xs.Nodup ∧ ∃ vals, V.get xs = some vals ∧ (sem H).pre vals := by
  obtain ⟨_,_,_,runs⟩ := h.linear hf ha
  obtain ⟨ins,params,typed⟩ := ha
  have n := congrArg List.length typed.sizes
  have k := mapM_length params
  simp only [List.length_map] at n k
  obtain ⟨st,vals,atSite,get,_,nd,_⟩ := path.ready h.frames hf (by omega)
  cases Option.some.inj (atSite.symm.trans code)
  refine ⟨nd,vals,get,?_⟩
  exact Classical.byContradiction fun bad => path.safe (runs H).1 (.here code get bad)

/-- Every typed explanation of any legal return has to be the same one,
even for different execution contexts and different choices of address. -/
theorem Exact.unique {z : Outcome} {H : RunContext} {x : Felt}
    (eq : Exact p md f args o) (a : Allowed p f o mode) (b : Allowed p f z mode)
    (ret : Returns (strictMeaning p md) H f.entry
      (Refine.Env.ofList (f.params.map Prod.fst) args) (z.render x)) : z = o := by
  obtain ⟨_,same⟩ := ((eq H).2 _).mp ret
  exact b.unique a same

/-- The same family is exact in the placed blocks, through every Sierra
context and every admitted machine execution. Placement and backend must
have the identical target. This statement starts after source elaboration. -/
theorem Accepted.placed {lir s w : Lean.Json} {lh sh : String} {tr : LirSierra.Translation}
    (replay : LirSierra.check lir s w lh sh = .ok tr)
    (h : Accepted tr.target c t md r mode) (hf : f ∈ tr.target.funcs)
    (ha : Automatic.Admissible tr.target f args) :
    let layout := tr.source.layout
    let g := layout.scope f.entry
    let V := Core.Lir.parameters (Core.Lir.names g (f.params.map Prod.fst)) args
    ∃ o, Allowed tr.target f o mode ∧ Exact tr.target md f args o ∧
      Machine tr.target c t md r f args o ∧
      ∀ H, ¬ Core.Lir.IllTyped (tr.code md) H g (layout.point f.entry) V ∧
        ∀ ys, Core.Lir.Returns (tr.code md) H g (layout.point f.entry) V ys ↔
          ∃ x, ys = o.render x := by
  obtain ⟨_,o,allowed,eq,machine⟩ := h.sound hf ha
  refine ⟨o,allowed,eq,machine,fun H => ⟨?_,fun ys => ⟨?_,?_⟩⟩⟩
  · intro bad
    apply (eq H).1
    simp only [LirSierra.Translation.code, LirSierra.exact_image replay] at bad
    exact Core.Lir.forward_ill bad (Core.Lir.parameters_related _ (f.params.map Prod.fst) args)
  · intro ret
    apply ((eq H).2 ys).mp
    simp only [LirSierra.Translation.code, LirSierra.exact_image replay] at ret
    exact Core.Lir.forward ret (Core.Lir.parameters_related _ (f.params.map Prod.fst) args)
  · intro possible
    exact LirSierra.backward replay (md := md) (entry := f.entry)
      (params := f.params.map Prod.fst) (args := args) (((eq H).2 ys).mpr possible)

end HairyCairoChecker.V1.Semantic
