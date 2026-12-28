import HairyCairoSpec.Refine.OutcomeSteps

/-! # Cut a strict Sierra execution at a forced continuation

One result must exist and every allowed result of the current invocation must
agree. The relation need only be single-valued at the actual arguments. This
also works for a System operation under an explicit heap contract. -/

namespace HairyCairoChecker.V1.MeteredRead

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

/-- The prefix before an allocation preserves ordinary returns both ways,
progress backwards and recorded executions forwards. -/
structure Forced (P : Nat → Option PStmt) (H : RunContext) (i : Nat) (V : Env Sierra.Value)
    (j : Nat) (W : Env Sierra.Value) : Prop where
  /-- No alternative result or hidden failure in the prefix. -/
  paths : AllPaths P H j W → AllPaths P H i V
  /-- Full return correspondence. -/
  raw : ∀ vs, Returns P H i V vs ↔ Returns P H j W vs
  /-- Retain the placement facts of every later append. -/
  placed : ∀ {append vs}, Returns (Placed append P) H i V vs → Returns (Placed append P) H j W vs

variable {P : Nat → Option PStmt} {H : RunContext} {i j k : Nat} {V W Z : Env Sierra.Value}

/-- Compose adjacent forced stages. -/
theorem Forced.trans (a : Forced P H i V j W) (b : Forced P H j W k Z) :
    Forced P H i V k Z :=
  ⟨fun p => a.paths (b.paths p), fun vs => (a.raw vs).trans (b.raw vs),
   fun run => b.placed (a.placed run)⟩

/-- One result exists and forces this continuation for the actual operands. -/
theorem Forced.one {s : ExecSem} {args xs : List Nat} {ins ys : List Sierra.Value}
    {brs : List (Nat × List Nat)} {b : Nat}
    (hp : P i = some (.invoke s args brs)) (get : V.get args = some ins)
    (pre : (s H).pre ins) (rel : (s H).rel b ins ys)
    (only : ∀ b' ys', (s H).rel b' ins ys' → b' = b ∧ ys' = ys)
    (br : brs[b]? = some (j,xs)) (len : ys.length = xs.length) :
    Forced P H i V j ((V.drop args).setAll xs ys) := by
  constructor
  · intro tail
    refine .invoke hp get pre ⟨_,_,rel⟩ ?_ ?_
    · intro b' ys' allowed
      obtain ⟨rfl,rfl⟩ := only b' ys' allowed
      exact ⟨_,_,br,len⟩
    · intro _ _ _ _ allowed branch
      obtain ⟨rfl,rfl⟩ := only _ _ allowed
      cases Option.some.inj (branch.symm.trans br)
      exact tail
  · intro vs
    constructor
    · intro run
      cases run with
      | invoke step vals _ allowed branch _ done =>
        cases Option.some.inj (step.symm.trans hp)
        cases Option.some.inj (vals.symm.trans get)
        obtain ⟨rfl,rfl⟩ := only _ _ allowed
        cases Option.some.inj (branch.symm.trans br)
        exact done
      | _ => simp [hp] at *
    · exact .invoke hp get pre rel br len
  · intro _ _ run
    obtain ⟨_,_,_,_,_,vals,_,allowed,_,branch,_,done⟩ := run.invoked hp
    cases Option.some.inj (vals.symm.trans get)
    obtain ⟨rfl,rfl⟩ := only _ _ allowed
    cases Option.some.inj (branch.symm.trans br)
    exact done

/-- One deterministic invocation at a known branch. -/
theorem advance {s : LibfuncSem} {args xs : List Nat} {ins ys : List Sierra.Value}
    {brs : List (Nat × List Nat)} {b t : Nat}
    (hp : P i = some (.invoke (fun _ => s) args brs)) (get : V.get args = some ins)
    (pre : s.pre ins) (det : s.Deterministic) (rel : s.rel b ins ys)
    (br : brs[b]? = some (t,xs)) (len : ys.length = xs.length) :
    Forced P H i V t ((V.drop args).setAll xs ys) :=
  .one hp get pre rel (fun _ _ h => det _ _ _ _ _ pre h rel) br len

/-- A deterministic fallthrough. -/
theorem next {s : LibfuncSem} {args xs : List Nat} {ins ys : List Sierra.Value}
    (hp : OutcomeSteps.Next P i s args xs) (get : V.get args = some ins)
    (pre : s.pre ins) (det : s.Deterministic) (rel : s.rel 0 ins ys)
    (len : ys.length = xs.length) :
    Forced P H i V (i+1) ((V.drop args).setAll xs ys) :=
  advance (b := 0) hp get pre det rel rfl len

/-- Move one value without changing its cells. -/
theorem keep {x y : Nat} (v : Sierra.Value) (hp : OutcomeSteps.Next P i identity [x] [y])
    (get : V.get [x] = some [v]) :
    Forced P H i V (i+1) ((V.drop [x]).set y v) :=
  next (ys := [v]) hp get ⟨v,rfl⟩ identity_det ⟨rfl,v,rfl,rfl⟩ rfl

/-- `next` before a run whose every outcome is known. -/
theorem total_next {s : LibfuncSem} {args xs : List Nat} {ins ys vs : List Sierra.Value}
    (hp : OutcomeSteps.Next P i s args xs) (get : V.get args = some ins)
    (pre : s.pre ins) (det : s.Deterministic) (rel : s.rel 0 ins ys) (len : ys.length = xs.length)
    (tail : Total P H (i+1) ((V.drop args).setAll xs ys) vs) : Total P H i V vs :=
  .invoke hp get pre det rel rfl len tail

/-- `keep` under the same name, before a run whose every outcome is known. -/
theorem total_keep {x : Nat} {vs : List Sierra.Value} (v : Sierra.Value) (hp : Bind P i identity [x] x)
    (get : V.get [x] = some [v]) (tail : Total P H (i+1) ((V.drop [x]).set x v) vs) :
    Total P H i V vs :=
  total_next (ys := [v]) hp get ⟨v,rfl⟩ identity_det ⟨rfl,v,rfl,rfl⟩ rfl tail

end HairyCairoChecker.V1.MeteredRead
