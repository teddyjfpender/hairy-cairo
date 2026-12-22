import HairyCairoSpec.Refine.Automatic

/-! # Universal progress of strict Sierra programs

A successful finite derivation alone says nothing about another permitted
choice of output. Here each node has a next action and *every* allowed
result has the right destination, arity and a well-founded continuation.
The call rule checks the callee even before it returns.
-/

namespace HairyCairoSpec.Refine

open Sierra

/-- A complete execution tree. Every invocation must have an outcome,
including when it is nondeterministic. No legal outcome can get stuck. -/
inductive AllPaths (P : Nat → Option PStmt) (H : RunContext) : Nat → Env Value → Prop where
  /-- An actual return with all arguments present. -/
  | ret {i : Nat} {V : Env Value} {args : List Nat} {vs : List Value} :
      P i = some (.ret args) → V.get args = some vs → AllPaths P H i V
  /-- A result exists. Every permitted result resumes a valid computation. -/
  | invoke {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {vals : List Value} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (∃ b outs, (sem H).rel b vals outs) →
      (∀ b outs, (sem H).rel b vals outs →
        ∃ t xs, brs[b]? = some (t,xs) ∧ outs.length = xs.length) →
      (∀ b outs t xs, (sem H).rel b vals outs → brs[b]? = some (t,xs) →
        AllPaths P H t ((V.drop args).setAll xs outs)) →
      AllPaths P H i V
  /-- A terminating callee and a terminating continuation for each raw answer. -/
  | call {i entry : Nat} {V : Env Value} {ps args xs : List Nat} {vals : List Value} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      AllPaths P H entry (Env.ofList ps vals) →
      (∀ rets, Returns P H entry (Env.ofList ps vals) rets → rets.length = xs.length) →
      (∀ rets, Returns P H entry (Env.ofList ps vals) rets →
        AllPaths P H (i+1) ((V.drop args).setAll xs rets)) →
      AllPaths P H i V

variable {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Env Value}
  {args xs : List Nat} {vals vs : List Value}

/-- The complete tree rules out ill-typed paths, including paths inside a call. -/
theorem AllPaths.safe (h : AllPaths P H i V) : ¬ IllTyped P H i V := by
  induction h with
  | ret hp _ => intro bad; cases bad <;> simp [hp] at *
  | invoke hp hv pre _ _ _ ih =>
    intro bad
    cases bad with
    | here step get fail =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      exact fail pre
    | invoke step get _ allowed target _ next =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      exact ih _ _ _ _ allowed target next
    | _ => simp [hp] at *
  | call hp hv _ _ _ inside resume =>
    intro bad
    cases bad with
    | callIn step get fail =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      exact inside fail
    | callRet step get done _ next =>
      cases Option.some.inj (step.symm.trans hp)
      cases Option.some.inj (get.symm.trans hv)
      exact resume _ done next
    | _ => simp [hp] at *

/-- One path can always be extracted without an external fuel bound. -/
theorem AllPaths.returns (h : AllPaths P H i V) : ∃ vs, Returns P H i V vs := by
  induction h with
  | ret hp hv => exact ⟨_,.ret hp hv⟩
  | invoke hp hv pre available arity _ ih =>
    obtain ⟨b,outs,rel⟩ := available
    obtain ⟨t,xs,br,len⟩ := arity _ _ rel
    obtain ⟨_,tail⟩ := ih _ _ _ _ rel br
    exact ⟨_,.invoke hp hv pre rel br len tail⟩
  | call hp hv _ arity _ inside resume =>
    obtain ⟨_,done⟩ := inside
    obtain ⟨_,tail⟩ := resume _ done
    exact ⟨_,.call hp hv done (arity _ done) tail⟩

/-- A deterministic step needs only its forced continuation. -/
theorem AllPaths.deterministic {sem : ExecSem} {brs : List (Nat × List Nat)} {b t : Nat}
    {ys : List Value} (hp : P i = some (.invoke sem args brs)) (hv : V.get args = some vals)
    (pre : (sem H).pre vals) (det : (sem H).Deterministic) (rel : (sem H).rel b vals ys)
    (br : brs[b]? = some (t,xs)) (len : ys.length = xs.length)
    (tail : AllPaths P H t ((V.drop args).setAll xs ys)) : AllPaths P H i V := by
  refine .invoke hp hv pre ⟨_,_,rel⟩ ?_ ?_
  · intro _ _ allowed
    obtain ⟨rfl,rfl⟩ := det _ _ _ _ _ pre rel allowed
    exact ⟨_,_,br,len⟩
  · intro _ _ _ _ allowed target
    obtain ⟨rfl,rfl⟩ := det _ _ _ _ _ pre rel allowed
    cases Option.some.inj (target.symm.trans br)
    exact tail

/-- Reuse the derivation of a unique return, including its harmless choices. -/
theorem TypedFlow.Total.allPaths (h : TypedFlow.Total P H i V vs) : AllPaths P H i V := by
  induction h with
  | ret hp hv => exact .ret hp hv
  | invoke hp hv pre det rel br len _ ih => exact .deterministic hp hv pre det rel br len ih
  | choose hp hv pre some shape _ ih => exact .invoke hp hv pre some shape ih
  | call hp hv callee len _ inside resume =>
    refine .call hp hv inside ?_ ?_
    · intro _ done
      cases callee.unique done
      exact len
    · intro _ done
      cases callee.unique done
      exact resume

end HairyCairoSpec.Refine
