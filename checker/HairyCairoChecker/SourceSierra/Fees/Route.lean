import HairyCairoChecker.SourceSierra.Transfer.Runs

/-!
# Build a run and pin its range-check stop for all returning runs

The checked arithmetic and structural instructions have deterministic
branches. A panic helper may allocate at an arbitrary address. For that
call, prove the rest of the caller preserves the stop for *every* possible
value of the returned array.
-/

namespace HairyCairoChecker.V1.SourceSierra.Fees

open HairyCairoSpec
open HairyCairoSpec.Refine (Returns PStmt)
open HairyCairoSpec.Sierra

/-- The checked payment entry returns a range-check stop and a panic result.
Existence fixes one convenient heap. The stop is forced independently of it. -/
structure Route (P : Nat → Option PStmt) (H : RunContext) (i : Nat) (V : Refine.Env Value)
    (stop : Felt) (out : Value) : Prop where
  /-- One execution including its data. -/
  run : Returns P H i V [[stop],out]
  /-- The actual first result of every returning run. -/
  forced : ∀ H' vs, Returns P H' i V vs → vs.head? = some [stop]

/-- A heap-independent, deterministic branch of an arithmetic or structural instruction. -/
structure Step (sem : LibfuncSem) (ins : List Value) (branch : Nat) (outs : List Value) : Prop where
  /-- The semantics determines this branch and the output values. -/
  det : sem.Deterministic
  /-- The actual inputs meet the typing precondition. -/
  typed : sem.pre ins
  /-- The selected branch produces these values. -/
  rel : sem.rel branch ins outs

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Refine.Env Value} {stop : Felt}
    {out : Value} {args : List Nat}

/-- Terminate a route using the actual variables in the return. -/
theorem Route.ret (pc : P i = some (.ret args)) (data : V.get args = some [[stop],out]) :
    Route P H i V stop out := by
  refine ⟨.ret pc data,?_⟩
  intro H' vs run
  cases run with
  | ret p r => cases Option.some.inj (p.symm.trans pc); rw [Option.some.inj (r.symm.trans data)]; rfl
  | invoke p => rw [pc] at p; cases p
  | call p => rw [pc] at p; cases p

/-- Prefix a route by one typed deterministic operation. -/
theorem Route.step {sem : LibfuncSem} {ins outs : List Value} {b t : Nat}
    {xs : List Nat} {brs : List (Nat × List Nat)} (op : Step sem ins b outs)
    (pc : P i = some (.invoke (fun _ => sem) args brs)) (inputs : V.get args = some ins)
    (branch : brs[b]? = some (t,xs)) (arity : outs.length = xs.length)
    (next : Route P H t ((V.drop args).setAll xs outs) stop out) : Route P H i V stop out := by
  refine ⟨.invoke pc inputs op.typed op.rel branch arity next.run,?_⟩
  intro H' vs run
  cases run with
  | ret p => rw [pc] at p; cases p
  | call p => rw [pc] at p; cases p
  | invoke p r _ choice br _ rest =>
    cases Option.some.inj (p.symm.trans pc)
    cases Option.some.inj (r.symm.trans inputs)
    obtain ⟨rfl,rfl⟩ := op.det _ _ _ _ _ op.typed choice op.rel
    cases Option.some.inj (br.symm.trans branch)
    exact next.forced _ _ rest

/-- A call returning one value. Only the witness uses the chosen heap.
The continuation proves the same stop for any result of this call. -/
theorem Route.call {entry x : Nat} {payload : Value} (pack : Value → Value)
    (helper : Returns P H entry [] [payload])
    (pc : P i = some (.call entry [] [] [x]))
    (next : ∀ v, Route P H (i+1) ((V.drop []).setAll [x] [v]) stop (pack v)) :
    Route P H i V stop (pack payload) := by
  refine ⟨.call pc rfl helper rfl (next payload).run,?_⟩
  intro H' vs run
  cases run with
  | ret p => rw [pc] at p; cases p
  | invoke p => rw [pc] at p; cases p
  | @call _ _ _ _ _ _ _ rets _ p _ _ len rest =>
    cases Option.some.inj (p.symm.trans pc)
    rcases rets with _ | ⟨v,_ | tail⟩ <;> first | exact (next v).forced H' vs rest | cases len

/-- Take these steps, one after the other. After each one the environment is
again a plain list of variables, so the lookups of the next step stay cheap. -/
syntax "follow" "[" term,+ "]" : tactic

macro_rules
  | `(tactic| follow [$op]) => `(tactic| (
      refine .step $op rfl rfl rfl rfl ?_
      simp only [Refine.Env.drop, Refine.Env.setAll, Refine.Env.set, List.filter_cons, List.filter_nil,
        List.contains_cons, List.contains_nil, Nat.reduceBEq, Bool.or_false, Bool.false_or, Bool.not_true,
        Bool.not_false, Bool.false_eq_true, ite_true, ite_false]))
  | `(tactic| follow [$op, $ops,*]) => `(tactic| (follow [$op]; follow [$ops,*]))

end HairyCairoChecker.V1.SourceSierra.Fees
