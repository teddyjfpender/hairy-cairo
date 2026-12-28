import HairyCairoSpec.Refine.Inversion

/-! # Typing certificates

A semantic typing certificate is an invariant per program point. Its obligations
are local, including the two edges of each call. It need not establish termination.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Sierra

/-- Predicates may constrain values, including ranges and heap contents, beyond cell counts. -/
structure Typing (P : Nat → Option PStmt) (H : RunContext) where
  /-- Invariant at the entry of each statement. -/
  holds : Nat → Env Value → Prop
  /-- Every enabled instruction receives admissible inputs. -/
  inputs : ∀ {i V sem args brs vals}, holds i V →
    P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals
  /-- Every permitted result satisfies the successor invariant. -/
  next : ∀ {i V sem args brs vals b outs t xs}, holds i V →
    P i = some (.invoke sem args brs) → V.get args = some vals →
    (sem H).pre vals → (sem H).rel b vals outs → brs[b]? = some (t, xs) →
    outs.length = xs.length → holds t ((V.drop args).setAll xs outs)
  /-- Check the callee even if it never returns. -/
  enter : ∀ {i V entry ps args xs vals}, holds i V →
    P i = some (.call entry ps args xs) → V.get args = some vals →
    holds entry (Env.ofList ps vals)
  /-- Check the continuation for every possible return. -/
  resume : ∀ {i V entry ps args xs vals rets}, holds i V →
    P i = some (.call entry ps args xs) → V.get args = some vals →
    Returns P H entry (Env.ofList ps vals) rets → rets.length = xs.length →
    holds (i + 1) ((V.drop args).setAll xs rets)

/-- A finite counterexample to typing contradicts preservation, including across recursion. -/
theorem Typing.safe {P : Nat → Option PStmt} {H : RunContext} (τ : Typing P H)
    {i : Nat} {V : Env Value} (h : τ.holds i V) : ¬ IllTyped P H i V := by
  intro bad
  induction bad with
  | here hp hv hn => exact hn (τ.inputs h hp hv)
  | invoke hp hv pre rel br len _ ih => exact ih (τ.next h hp hv pre rel br len)
  | callIn hp hv _ ih => exact ih (τ.enter h hp hv)
  | callRet hp hv ret len _ ih => exact ih (τ.resume h hp hv ret len)

end HairyCairoSpec.Refine
