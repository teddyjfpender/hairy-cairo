import HairyCairoSpec.Refine.Soundness

/-! # Finite prefixes of Sierra executions

`Returns` describes executions that reach a `return` of the function they start in. A property
of every *reachable* state, on runs that panic, diverge or are cut short, needs the finite
prefixes of executions instead. `Prefix P H i V j W` says that some execution started at
statement `i` in environment `V` reaches statement `j` in environment `W` after finitely many
steps. It has the shape of `IllTyped`: a prefix either stops here, takes one well-typed
invocation, enters a callee, or completes a call (with a `Returns` derivation for the callee)
and continues in the caller.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Sierra

/-- A finite prefix of a Sierra execution from `(i, V)` that stands at `(j, W)`. -/
inductive Prefix (P : Nat → Option PStmt) (H : RunContext) :
    Nat → Env Value → Nat → Env Value → Prop where
  /-- The empty prefix. -/
  | here {i : Nat} {V : Env Value} : Prefix P H i V i V
  /-- A well-typed invocation taking branch `b`, then a prefix from its target. -/
  | invoke {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat}
      {xs : List Nat} {j : Nat} {W : Env Value} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      Prefix P H t ((V.drop args).setAll xs outs) j W → Prefix P H i V j W
  /-- Enter a callee and stop somewhere inside it. -/
  | callIn {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat} {vals : List Value}
      {j : Nat} {W : Env Value} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Prefix P H entry (Env.ofList ps vals) j W → Prefix P H i V j W
  /-- A call that returns, then a prefix of the rest of the caller. -/
  | callRet {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat}
      {vals rets : List Value} {j : Nat} {W : Env Value} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Returns P H entry (Env.ofList ps vals) rets → rets.length = xs.length →
      Prefix P H (i + 1) ((V.drop args).setAll xs rets) j W → Prefix P H i V j W

variable {P : Nat → Option PStmt} {H : RunContext}

/-- Prefixes compose. -/
theorem Prefix.trans {i j k : Nat} {V W U : Env Value} (h : Prefix P H i V j W)
    (g : Prefix P H j W k U) : Prefix P H i V k U := by
  induction h with
  | here => exact g
  | invoke hp hv pre rel br len _ ih => exact .invoke hp hv pre rel br len (ih g)
  | callIn hp hv _ ih => exact .callIn hp hv (ih g)
  | callRet hp hv ret len _ ih => exact .callRet hp hv ret len (ih g)

/-- One invocation step is a prefix. -/
theorem Prefix.step {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
    {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat} {xs : List Nat}
    (hp : P i = some (.invoke sem args brs)) (hv : V.get args = some vals) (pre : (sem H).pre vals)
    (rel : (sem H).rel b vals outs) (br : brs[b]? = some (t, xs)) (len : outs.length = xs.length) :
    Prefix P H i V t ((V.drop args).setAll xs outs) :=
  .invoke hp hv pre rel br len .here

/-- Every statement an ill-typed execution passes through is reached by a prefix; in
particular, the ill-typed invocation itself is reached. -/
theorem IllTyped.prefix {i : Nat} {V : Env Value} (h : IllTyped P H i V) :
    ∃ j W sem args brs vals, Prefix P H i V j W ∧ P j = some (.invoke sem args brs) ∧
      W.get args = some vals ∧ ¬ (sem H).pre vals := by
  induction h with
  | here hp hv bad => exact ⟨_, _, _, _, _, _, .here, hp, hv, bad⟩
  | invoke hp hv pre rel br len _ ih =>
    obtain ⟨j, W, sem, args, brs, vals, pf, rest⟩ := ih
    exact ⟨j, W, sem, args, brs, vals, .invoke hp hv pre rel br len pf, rest⟩
  | callIn hp hv _ ih =>
    obtain ⟨j, W, sem, args, brs, vals, pf, rest⟩ := ih
    exact ⟨j, W, sem, args, brs, vals, .callIn hp hv pf, rest⟩
  | callRet hp hv ret len _ ih =>
    obtain ⟨j, W, sem, args, brs, vals, pf, rest⟩ := ih
    exact ⟨j, W, sem, args, brs, vals, .callRet hp hv ret len pf, rest⟩

end HairyCairoSpec.Refine
