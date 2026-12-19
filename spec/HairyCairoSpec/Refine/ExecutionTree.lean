import HairyCairoSpec.Refine.AllPaths

/-! # Small-step progress under every permitted Sierra result

The call stack retains each suspended caller. Selecting an invocation
result and delivering a return are explicit states. A missing branch or
a wrong result arity therefore leaves a stuck state. The step relation
cannot make such a choice disappear by requiring a successful continuation.
-/

namespace HairyCairoSpec.Refine.SierraSteps

open Sierra

/-- A caller suspends *after* consuming the arguments. -/
structure Frame where
  /-- Counter to resume after the call. -/
  pc : Nat
  /-- Environment after consuming the original arguments. -/
  saved : Env Value
  /-- Variables bound on return. -/
  results : List Nat

/-- Configurations, including intermediate routing and stack operations. -/
inductive State where
  /-- Execute the next statement. -/
  | running (pc : Nat) (env : Env Value) (stack : List Frame)
  /-- Route a permitted libfunc result to its branch. -/
  | select (branches : List (Nat × List Nat)) (branch : Nat) (saved : Env Value)
      (outputs : List Value) (stack : List Frame)
  /-- Deliver raw return values to the caller, or finish at the empty stack. -/
  | reply (values : List Value) (stack : List Frame)

/-- One action, independent of termination and the expected observable result. -/
inductive Step (P : Nat → Option PStmt) (H : RunContext) : State → State → Prop where
  /-- Read the named variables. -/
  | ret {pc V args vs stack} :
      P pc = some (.ret args) → Env.get V args = some vs →
      Step P H (.running pc V stack) (.reply vs stack)
  /-- Choose any permitted result before inspecting the branch table. -/
  | invoke {pc V sem args brs vals b outs stack} :
      P pc = some (.invoke sem args brs) → Env.get V args = some vals →
      (sem H).pre vals → (sem H).rel b vals outs →
      Step P H (.running pc V stack) (.select brs b (V.drop args) outs stack)
  /-- Resolve a branch and bind exactly its result list. -/
  | select {brs : List (Nat × List Nat)} {b : Nat} {t xs V outs stack} :
      brs[b]? = some (t,xs) → List.length outs = xs.length →
      Step P H (.select brs b V outs stack) (.running t (V.setAll xs outs) stack)
  /-- Enter a fresh callee and suspend the caller. -/
  | call {pc V entry ps args xs vals stack} :
      P pc = some (.call entry ps args xs) → Env.get V args = some vals →
      Step P H (.running pc V stack)
        (.running entry (Env.ofList ps vals) (⟨pc+1,V.drop args,xs⟩ :: stack))
  /-- Consume one caller frame after checking the returned arity. -/
  | resume {vs stack} {f : Frame} :
      List.length vs = f.results.length →
      Step P H (.reply vs (f :: stack)) (.running f.pc (f.saved.setAll f.results vs) stack)

/-- A finite trace, also allowing the empty prefix. -/
inductive Reaches (P : Nat → Option PStmt) (H : RunContext) : State → State → Prop where
  /-- The empty trace. -/
  | refl {s} : Reaches P H s s
  /-- Prepend one legal transition. -/
  | cons {s t u} : Step P H s t → Reaches P H t u → Reaches P H s u

/-- An inductive tree rules out divergence. At every nonterminal node there
is a successor and the entire set of successors satisfies the postcondition. -/
inductive Finishes (P : Nat → Option PStmt) (H : RunContext) (Q : List Value → Prop) :
    State → Prop where
  /-- Only a reply with no suspended frames can finish. -/
  | done {vs} : Q vs → Finishes P H Q (.reply vs [])
  /-- The machine can make progress and every such transition terminates. -/
  | more {s} : (∃ t, Step P H s t) → (∀ t, Step P H s t → Finishes P H Q t) →
      Finishes P H Q s

variable {P : Nat → Option PStmt} {H : RunContext} {Q : List Value → Prop}
  {i : Nat} {V : Env Value} {s t u : State} {vs : List Value}

theorem Reaches.trans (h : Reaches P H s t) (k : Reaches P H t u) : Reaches P H s u := by
  induction h with
  | refl => exact k
  | cons a _ ih => exact .cons a (ih k)

/-- Every big-step derivation executes with any caller stack. -/
theorem realize (h : Returns P H i V vs) (stack : List Frame) :
    Reaches P H (.running i V stack) (.reply vs stack) := by
  induction h generalizing stack with
  | ret hp hv => exact .cons (.ret hp hv) .refl
  | invoke hp hv pre rel br len _ ih =>
    exact .cons (.invoke hp hv pre rel) (.cons (.select br len) (ih _))
  | call hp hv _ len _ inside resume =>
    refine .cons (.call hp hv) ((inside _).trans ?_)
    exact .cons (.resume len) (resume _)

theorem Finishes.after (h : Finishes P H Q s) (path : Reaches P H s t) : Finishes P H Q t := by
  induction path with
  | refl => exact h
  | cons a _ ih =>
    cases h with
    | done => cases a
    | more _ next => exact ih (next _ a)

theorem Finishes.output (h : Finishes P H Q (.reply vs [])) : Q vs := by
  cases h with
  | done q => exact q
  | more available _ =>
    obtain ⟨_,a⟩ := available
    cases a

/-- A finite prefix may only stop with an allowed result. -/
theorem Finishes.progress (h : Finishes P H Q s) (path : Reaches P H s t) :
    (∃ vs, t = .reply vs [] ∧ Q vs) ∨ ∃ u, Step P H t u := by
  cases h.after path with
  | done q => exact .inl ⟨_,rfl,q⟩
  | more available _ => exact .inr available

/-- No infinite choices of valid transitions, even through nested calls. -/
theorem Finishes.noInfinite (h : Finishes P H Q s) (run : Nat → State) (start : run 0 = s) :
    ¬ ∀ n, Step P H (run n) (run (n+1)) := by
  intro steps
  induction h generalizing run with
  | done =>
    have step := steps 0
    rw [start] at step
    cases step
  | more _ _ ih =>
    have step := steps 0
    rw [start] at step
    exact ih _ step (fun n => run (n+1)) rfl (fun n => steps (n+1))

/-- Induction over the branching derivation keeps the current caller
continuation, including its return arity and every possible reply. -/
theorem execute (tree : AllPaths P H i V) (stack : List Frame)
    (k : ∀ vs, Returns P H i V vs → Finishes P H Q (.reply vs stack)) :
    Finishes P H Q (.running i V stack) := by
  induction tree generalizing stack with
  | ret hp hv =>
    refine .more ⟨_,.ret hp hv⟩ ?_
    intro _ step
    cases step with
    | ret p v =>
      cases Option.some.inj (p.symm.trans hp)
      cases Option.some.inj (v.symm.trans hv)
      exact k _ (.ret hp hv)
    | _ => simp [hp] at *
  | invoke hp hv pre available arity _ ih =>
    obtain ⟨_,_,rel⟩ := available
    refine .more ⟨_,.invoke hp hv pre rel⟩ ?_
    intro _ step
    cases step with
    | invoke p v _ permitted =>
      cases Option.some.inj (p.symm.trans hp)
      cases Option.some.inj (v.symm.trans hv)
      obtain ⟨_,_,br,len⟩ := arity _ _ permitted
      refine .more ⟨_,.select br len⟩ ?_
      intro _ selected
      cases selected with
      | select branch size =>
        apply ih _ _ _ _ permitted branch stack
        exact fun _ done => k _ (.invoke hp hv pre permitted branch size done)
    | _ => simp [hp] at *
  | call hp hv _ arity _ inside resume =>
    refine .more ⟨_,.call hp hv⟩ ?_
    intro _ step
    cases step with
    | call p v =>
      cases Option.some.inj (p.symm.trans hp)
      cases Option.some.inj (v.symm.trans hv)
      apply inside
      intro _ called
      refine .more ⟨_,.resume (arity _ called)⟩ ?_
      intro _ returned
      cases returned with
      | resume size =>
        apply resume _ called stack
        exact fun _ done => k _ (.call hp hv called size done)
    | _ => simp [hp] at *

/-- Termination at the top level for the specified set of outputs. -/
theorem finishes (tree : AllPaths P H i V) (ok : ∀ vs, Returns P H i V vs → Q vs) :
    Finishes P H Q (.running i V []) :=
  execute tree [] fun vs r => .done (ok vs r)

/-- On covered programs the operational endpoints are precisely the
original Sierra returns. In particular no terminal answer is invented. -/
theorem replies (tree : AllPaths P H i V) :
    Reaches P H (.running i V []) (.reply vs []) ↔ Returns P H i V vs :=
  ⟨fun path => ((finishes (Q := Returns P H i V) tree (fun _ r => r)).after path).output,
    fun returned => realize returned []⟩

/-- Joint contract for one input and context. The step semantics must
terminate on every path and must realize the whole stated output set. -/
structure Certified (P : Nat → Option PStmt) (H : RunContext) (i : Nat) (V : Env Value)
    (Q : List Value → Prop) : Prop where
  /-- No path reaches a failed precondition. -/
  safe : ¬ IllTyped P H i V
  /-- Every maximal computation terminates with an allowed result. -/
  terminates : Finishes P H Q (.running i V [])
  /-- Conversely every admitted result has a finite trace. -/
  endpoints : ∀ ys, Reaches P H (.running i V []) (.reply ys []) ↔ Q ys

theorem certified (tree : AllPaths P H i V) (exact : ∀ ys, Returns P H i V ys ↔ Q ys) :
    Certified P H i V Q :=
  ⟨tree.safe,finishes tree (fun _ r => (exact _).mp r),fun ys => (replies tree).trans (exact ys)⟩

/-- Even a prefix that made a different internal choice has a completing trace. -/
theorem Finishes.completion (h : Finishes P H Q s) (path : Reaches P H s t) :
    ∃ ys, Reaches P H t (.reply ys []) ∧ Q ys := by
  have tail := h.after path
  clear path h
  induction tail with
  | done q => exact ⟨_,.refl,q⟩
  | more choice _ ih =>
    obtain ⟨_,a⟩ := choice
    obtain ⟨_,rest,q⟩ := ih _ a
    exact ⟨_,.cons a rest,q⟩

end HairyCairoSpec.Refine.SierraSteps
