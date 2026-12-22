import HairyCairoSpec.Refine.Automatic

/-! # Relational semantic typing: safe, typed returns without determinism

`Rule.valid` and `Total` require every step to be forced by its relation. An
allocation (`array_new`, `alloc_local`, `into_box`) or a system call is a
relation with many outcomes, so no program that can reach one can have the
deterministic contract.

This file states a strictly weaker contract, `SafeTypedReturns`: every
execution from a typed entry avoids ill-typed invocations, and every return it
can produce, through any choice of the relations, meets the declared return
predicate. Nothing claims that a return exists or that it is unique.

The invariant is checked per statement with a summary per function. A call is
discharged against the callee's return predicate alone, by induction on
`Returns`, so recursion needs no measure and no inlining. No statement here
is applied by the checker yet; it is the specification a relational mode must
meet, and it is opt-in and reported separately (docs/spec/02-trust-base.md).
-/

namespace HairyCairoSpec.Refine.TypedFlow

open HairyCairoSpec.Sierra

/-- Per-statement invariants with one return predicate per function entry.
No field mentions `Deterministic`. -/
structure RTyping (P : Nat → Option PStmt) (H : RunContext) where
  /-- Invariant at the entry of each statement. -/
  holds : Nat → Env Value → Prop
  /-- The entry of the function that a statement belongs to. -/
  owner : Nat → Nat
  /-- Admitted returns of the function with this entry. -/
  out : Nat → List Value → Prop
  /-- Every enabled instruction receives admissible inputs. -/
  inputs : ∀ {i V sem args brs vals}, holds i V →
    P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals
  /-- Every outcome the relation permits, on any branch, preserves the invariant. -/
  next : ∀ {i V sem args brs vals b outs t xs}, holds i V →
    P i = some (.invoke sem args brs) → V.get args = some vals →
    (sem H).pre vals → (sem H).rel b vals outs → brs[b]? = some (t, xs) →
    outs.length = xs.length → holds t ((V.drop args).setAll xs outs)
  /-- A branch stays in its function. -/
  stay : ∀ {i V sem args brs vals b outs t xs}, holds i V →
    P i = some (.invoke sem args brs) → V.get args = some vals →
    (sem H).pre vals → (sem H).rel b vals outs → brs[b]? = some (t, xs) → owner t = owner i
  /-- The callee is entered with its own invariant. -/
  enter : ∀ {i V entry ps args xs vals}, holds i V →
    P i = some (.call entry ps args xs) → V.get args = some vals →
    holds entry (Env.ofList ps vals)
  /-- A call target is the entry of its own function. -/
  entry_owner : ∀ {i V entry ps args xs}, holds i V →
    P i = some (.call entry ps args xs) → owner entry = entry
  /-- The caller resumes for every return admitted by the callee's summary. -/
  resume : ∀ {i V entry ps args xs vals rets}, holds i V →
    P i = some (.call entry ps args xs) → V.get args = some vals →
    out entry rets → rets.length = xs.length →
    holds (i + 1) ((V.drop args).setAll xs rets)
  /-- The continuation after a call stays in the caller. -/
  call_owner : ∀ {i V entry ps args xs}, holds i V →
    P i = some (.call entry ps args xs) → owner (i + 1) = owner i
  /-- Every return meets the summary of its function. -/
  ret : ∀ {i V args vs}, holds i V → P i = some (.ret args) → V.get args = some vs →
    out (owner i) vs

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value} {vs : List Value}

/-- Every return, through any choice of every relation and every nested
call, meets the summary of the function it started in. -/
theorem RTyping.returns (τ : RTyping P H) (h : τ.holds i V) (r : Returns P H i V vs) :
    τ.out (τ.owner i) vs := by
  induction r with
  | ret hp hv => exact τ.ret h hp hv
  | invoke hp hv pre rel br len _ ih =>
    rw [← τ.stay h hp hv pre rel br]
    exact ih (τ.next h hp hv pre rel br len)
  | call hp hv _ len _ callee resume =>
    have c := callee (τ.enter h hp hv)
    rw [τ.entry_owner h hp] at c
    rw [← τ.call_owner h hp]
    exact resume (τ.resume h hp hv c len)

/-- The relational invariant is an ordinary semantic typing certificate. -/
def RTyping.typing (τ : RTyping P H) : Typing P H where
  holds := τ.holds
  inputs := τ.inputs
  next := τ.next
  enter := τ.enter
  resume h hp hv ret len := by
    have c := τ.returns (τ.enter h hp hv) ret
    rw [τ.entry_owner h hp] at c
    exact τ.resume h hp hv c len

/-- The relational contract of one function at one argument environment. -/
def SafeTypedReturns (P : Nat → Option PStmt) (entry : Nat) (V : Env Value)
    (out : List Value → Prop) : Prop :=
  ∀ H, ¬ IllTyped P H entry V ∧ ∀ vs, Returns P H entry V vs → out vs

/-- An invariant that holds at a function entry in every context gives the contract. -/
theorem RTyping.sound {entry : Nat} {out : List Value → Prop}
    (τ : ∀ H, RTyping P H) (own : ∀ H, (τ H).owner entry = entry)
    (summary : ∀ H, (τ H).out entry = out) (h : ∀ H, (τ H).holds entry V) :
    SafeTypedReturns P entry V out := by
  intro H
  refine ⟨(τ H).typing.safe (h H), fun vs r => ?_⟩
  have c := (τ H).returns (h H) r
  rw [own, summary] at c
  exact c

/-- The deterministic contract implies the relational one, so a relational
acceptance is never a stronger claim than a deterministic acceptance. -/
theorem SafeTypedReturns.of_total {entry : Nat} {out : List Value → Prop}
    (run : List Value) (total : ∀ H, Total P H entry V run) (typed : out run) :
    SafeTypedReturns P entry V out := by
  intro H
  refine ⟨(total H).safe, fun vs r => ?_⟩
  rw [(total H).unique r]
  exact typed

/-! ## Relational rules

A relational rule admits every outcome of the relation. Its obligation reads
the relation alone, so an allocating libfunc can be typed by the pointers it
may return, with no choice among them. -/

/-- Typed inputs meet the precondition, and every permitted outcome is typed. -/
structure RRule (sem : ExecSem) where
  /-- Admissible types. -/
  inputs : List Ty
  /-- Types produced on each branch, in order. -/
  outputs : List (List Ty)
  /-- No outcome of the relation escapes the declared branch types. -/
  valid : ∀ vs H, Typed inputs vs → (sem H).pre vs ∧
    ∀ b outs, (sem H).rel b vs outs → ∃ ts, outputs[b]? = some ts ∧ Typed ts outs

/-- Every deterministic rule is also a relational rule. -/
def Rule.relational {sem : ExecSem} (r : Rule sem) : RRule sem where
  inputs := r.inputs
  outputs := r.outputs
  valid vs H typed := by
    obtain ⟨ts, br, good, forced⟩ := r.valid vs typed
    obtain ⟨pre, det, rel⟩ := forced H
    refine ⟨pre, fun b outs other => ?_⟩
    obtain ⟨rfl, rfl⟩ := det _ _ _ _ _ pre other rel
    exact ⟨ts, br, good⟩

/-- A binding environment is contained in another one. -/
def Env.Within (T U : Env Ty) : Prop := ∀ x t, T.find? x = some t → U.find? x = some t

theorem Fits.within {T U : Env Ty} (h : Fits U V) (w : Env.Within T U) : Fits T V :=
  fun x t ht => h x t (w x t ht)

/-- One relational step under static types: the successor environment fits
whatever static environment it contains. -/
theorem RRule.next {sem : ExecSem} (r : RRule sem) {T U : Env Ty} {args xs : List Nat}
    {vals outs : List Value} {b : Nat} {ts : List Ty}
    (fits : Fits T V) (types : T.get args = some r.inputs) (get : V.get args = some vals)
    (rel : (sem H).rel b vals outs) (branch : r.outputs[b]? = some ts)
    (into : Env.Within U ((T.drop args).setAll xs ts)) :
    Fits U ((V.drop args).setAll xs outs) := by
  obtain ⟨vals', get', typed⟩ := fits.get types
  cases Option.some.inj (get.symm.trans get')
  obtain ⟨ts', br', good⟩ := (r.valid vals H typed).2 b outs rel
  cases Option.some.inj (branch.symm.trans br')
  exact ((fits.drop args).setAll xs good).within into

/-- Typed inputs always meet the precondition of a relational rule. -/
theorem RRule.pre {sem : ExecSem} (r : RRule sem) {T : Env Ty} {args : List Nat}
    {vals : List Value} (fits : Fits T V) (types : T.get args = some r.inputs)
    (get : V.get args = some vals) : (sem H).pre vals := by
  obtain ⟨vals', get', typed⟩ := fits.get types
  cases Option.some.inj (get.symm.trans get')
  exact (r.valid vals H typed).1

end HairyCairoSpec.Refine.TypedFlow
