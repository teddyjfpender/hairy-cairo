import HairyCairoChecker.SierraCasm.CallReceipt
import HairyCairoChecker.SierraCasm.Progress

/-! # Direct calls that are proved to return

`CallReceipt` says what holds IF a call returns. This module adds the missing half for the programs
that a typing policy of `Semantic.check` accepts: on arguments of the declared types, every Sierra
execution of the callee ends in a return, none is ill-typed, and the returns are the forms of one
outcome (`Evidence.sound`). The same holds at every call that a legal execution reaches, whatever
its arguments are (`Evidence.reached`).

The release gate may count exactly these calls. The existence is that of a Sierra execution. No
machine run is constructed: a CASM run that returns delivers this outcome (`Evidence.machine`).
Nothing here relates the call to the Cairo source.
-/

namespace HairyCairoChecker.V1.CallCounted

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow
open Lean (Json)

/-- Version of the counted claim, separate from `CallSites.version` and from every local rule. -/
def version : String := "hc-call/terminating/v1"

variable {p : Sierra} {c : Casm} {cert : Cert} {md : Meta} {r : Report} {mode : Semantic.Mode}
  {s : CallReceipt.Site p c cert md r}

/-- The number of results that the typed outcomes of `f` have. -/
def width (p : Sierra) (f : SFunc) : Semantic.Mode → Option Nat
  | .deterministic => (Automatic.outputDomains p f).map List.length
  | .family => (AutomaticOutcome.post p f).map Post.arity

/-- What the checker establishes before a call may count. -/
structure Evidence (s : CallReceipt.Site p c cert md r) (mode : Semantic.Mode) : Prop where
  /-- A typing policy accepts the whole program, so the callee and all it calls. -/
  policy : Semantic.Accepted p c cert md r mode
  /-- The statement has no local meaning in the strict semantics. -/
  plain : sourceAt p md s.index = none
  /-- The typed outcomes have one value for each result variable of the call. -/
  arity : width p s.callee mode = some s.results.length

/-- The callee on the arguments `vals`: every execution ends, one returns, and every return has a
value for each result variable. -/
structure Ends (P : Nat → Option PStmt) (H : RunContext) (f : SFunc) (results : List Nat)
    (vals : List Sierra.Value) : Prop where
  /-- No execution is stuck, ill-typed or endless. -/
  paths : AllPaths P H f.entry (Refine.Env.ofList (f.params.map Prod.fst) vals)
  /-- A return exists. -/
  returns : ∃ rets, Returns P H f.entry (Refine.Env.ofList (f.params.map Prod.fst) vals) rets
  /-- The caller can bind each of them. -/
  binds : ∀ rets, Returns P H f.entry (Refine.Env.ofList (f.params.map Prod.fst) vals) rets →
    rets.length = results.length

theorem rendered {f : SFunc} {o : Outcome} {n : Nat} (allowed : Semantic.Allowed p f o mode)
    (count : width p f mode = some n) (ptr : Felt) : (o.render ptr).length = n := by
  cases mode with
  | deterministic =>
    obtain ⟨vs, types, rfl, outs, typed⟩ := allowed
    simp only [width, outs, Option.map_some, Option.some.injEq] at count
    exact typed.length.trans count
  | family =>
    obtain ⟨goal, post, fits⟩ := allowed
    simp only [width, post, Option.map_some, Option.some.injEq] at count
    exact (fits.length ptr).trans count

/-- A reachable state inherits the complete tree, also inside callees that have not returned. -/
theorem along {P : Nat → Option PStmt} {H : RunContext} {root i : Nat}
    {initial V : Refine.Env Refine.Value} (path : Linear.Prefix P H root initial i V)
    (tree : AllPaths P H root initial) : AllPaths P H i V := by
  induction path with
  | start => exact tree
  | invoke _ code get _ rel target _ ih =>
    cases ih with
    | invoke step got _ _ _ next =>
      cases Option.some.inj (step.symm.trans code)
      cases Option.some.inj (got.symm.trans get)
      exact next _ _ _ _ rel target
    | _ => simp_all
  | enter _ code get ih =>
    cases ih with
    | call step got callee _ _ =>
      cases Option.some.inj (step.symm.trans code)
      cases Option.some.inj (got.symm.trans get)
      exact callee
    | _ => simp_all
  | resume _ code get back _ ih =>
    cases ih with
    | call step got _ _ next =>
      cases Option.some.inj (step.symm.trans code)
      cases Option.some.inj (got.symm.trans get)
      exact next _ back
    | _ => simp_all

namespace Evidence

/-- The statement is the call of `s.callee` in the strict semantics. -/
theorem code (h : Evidence s mode) : strictMeaning p md s.index =
    some (.call s.callee.entry (s.callee.params.map Prod.fst) s.args s.results) :=
  Automatic.direct h.plain s.evidence.target

/-- **A counted call.** The callee has legal arguments. On all of them, in every context, each of its
executions ends in a return, and the returns are exactly the forms of one typed outcome. -/
theorem sound (h : Evidence s mode) :
    (∃ vals, Automatic.Admissible p s.callee vals) ∧
    ∀ vals, Automatic.Admissible p s.callee vals → ∃ o, Semantic.Allowed p s.callee o mode ∧
      Semantic.Exact p md s.callee vals o ∧
      ∀ H, Ends (strictMeaning p md) H s.callee s.results vals := by
  refine ⟨h.policy.complete.2.2 _ s.evidence.member, fun vals good => ?_⟩
  obtain ⟨-, o, allowed, exactness, -⟩ := h.policy.sound s.evidence.member good
  refine ⟨o, allowed, exactness, fun H => ⟨h.policy.tree s.evidence.member good H,
    ⟨o.render 0, ((exactness H).2 _).mpr ⟨0, rfl⟩⟩, fun rets back => ?_⟩⟩
  obtain ⟨ptr, rfl⟩ := ((exactness H).2 rets).mp back
  exact rendered allowed h.arity ptr

/-- **A counted call that is reached.** Start any declared function on legal arguments and follow any
path to this statement. The arguments are bound, the callee ends on them, and the caller continues
after each of its returns with an execution that ends too. No premise about the arguments is left. -/
theorem reached {g : SFunc} {start : List Sierra.Value} {H : RunContext}
    {V : Refine.Env Refine.Value} (h : Evidence s mode) (member : g ∈ p.funcs)
    (good : Automatic.Admissible p g start)
    (path : Linear.Prefix (strictMeaning p md) H g.entry
      (Refine.Env.ofList (g.params.map Prod.fst) start) s.index V) :
    ∃ vals, V.get s.args = some vals ∧ Ends (strictMeaning p md) H s.callee s.results vals ∧
      ∀ rets, Returns (strictMeaning p md) H s.callee.entry
          (Refine.Env.ofList (s.callee.params.map Prod.fst) vals) rets →
        AllPaths (strictMeaning p md) H (s.index + 1) ((V.drop s.args).setAll s.results rets) := by
  have here := along path (h.policy.tree member good H)
  have code := h.code
  cases here with
  | call step get callee binds next =>
    cases Option.some.inj (step.symm.trans code)
    exact ⟨_, get, ⟨callee, callee.returns, binds⟩, next⟩
  | _ => simp_all

/-- **On the machine.** A CASM run of this call that returns delivers the outcome of `sound` to the
caller. That the machine run exists and returns is a premise (`Annot.Window`), not a conclusion. -/
theorem machine {mem : Memory} {enabled : Bool} {base N : Nat} {u a w v : Registers}
    {vals : List Sierra.Value} (h : Evidence s mode)
    (load : Loaded mem base c.bytecode.toList) (bound : base + c.bytecode.size < 2 ^ 64)
    (total : ∀ x, (mem x).isSome)
    (W : (CallSites.annot p c cert md r).Window mem enabled base s.index N u a w v)
    (B : (CallSites.annot p c cert md r).Bounds mem enabled base a)
    (good : Automatic.Admissible p s.callee vals)
    (stack : (stackRef vals.flatten.length).eval mem u = some vals.flatten) :
    ∃ fe o ptr, frmAt (frmsOf p c cert md r.envs) s.callee.entry = some fe ∧
      Semantic.Allowed p s.callee o mode ∧ Semantic.Exact p md s.callee vals o ∧
      (CallSites.annot p c cert md r).Linked mem base s.index s.callee.entry u a w v ∧
      (CallSites.annot p c cert md r).Delivered mem s.index u v fe s.args s.results (o.render ptr) :=
  s.evidence.typed h.policy load bound total W B good stack

end Evidence

/-! ## The receipt field -/

/-- A call with the evidence that lets it count. -/
structure Counted (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (r : Report)
    (mode : Semantic.Mode) where
  /-- The call. -/
  site : CallReceipt.Site p c cert md r
  /-- The proof for exactly this call and policy. -/
  evidence : Evidence site mode

/-- Decide the evidence for one listed call. Without a typing policy this function is never called. -/
def count? (policy : Semantic.Accepted p c cert md r mode) (s : CallReceipt.Site p c cert md r) :
    Option (Counted p c cert md r mode) :=
  if h : (sourceAt p md s.index).isNone = true ∧ width p s.callee mode = some s.results.length then
    some ⟨s, policy, Option.isNone_iff_eq_none.mp h.1, h.2⟩
  else none

/-- The calls that may count under the policy of the receipt. -/
def counted (R : CallReceipt.Receipt p c cert md r) :
    Option ((mode : Semantic.Mode) × List (Counted p c cert md r mode)) :=
  R.typing.map fun T => ⟨T.val, R.sites.filterMap (count? T.property)⟩

/-- Without a typing policy no call counts. -/
theorem counted_none {R : CallReceipt.Receipt p c cert md r} (open_ : R.typing = none) :
    counted R = none := by simp [counted, open_]

/-- What a user of the machine statement must still establish. The Sierra statement needs none of it. -/
def machinePremises : List String := CallReceipt.premises

/-- The published field, next to `returned_calls` and never merged with it. -/
def json (R : CallReceipt.Receipt p c cert md r) : Json :=
  let sites := match counted R with
    | none => []
    | some ⟨_, xs⟩ => xs.map fun (x : Counted ..) => Json.arr #[.num x.site.index, .num x.site.callee.entry]
  let mode := R.typing.map fun T => match T.val with
    | .deterministic => "unique-raw"
    | .family => "exact-family"
  Json.mkObj [
    ("claim", .str version),
    ("status", .str (if mode.isSome then "proved-to-return" else "open")),
    ("sites", .arr sites.toArray),
    ("typing", mode.elim .null .str),
    ("theorem", if mode.isSome then .str (toString ``Evidence.sound) else .null),
    ("reached_theorem", if mode.isSome then .str (toString ``Evidence.reached) else .null),
    ("machine_theorem", if mode.isSome then .str (toString ``Evidence.machine) else .null),
    ("premises", .arr #[.str "arguments-of-the-declared-types", .str "gas-amounts-of-the-bound-metadata"]),
    ("machine_premises", .arr (machinePremises.map Json.str).toArray),
    ("termination", if mode.isSome then .str "every-sierra-execution-of-the-callee" else .null),
    ("machine_existence", .bool false), ("source_preservation", .bool false)]

end HairyCairoChecker.V1.CallCounted
