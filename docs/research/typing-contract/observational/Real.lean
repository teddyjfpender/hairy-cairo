import Contents
import HairyCairoChecker.SierraCasm.ArrayContents
import HairyCairoChecker.Target.Reflect
/-! # The contract on the project's compiled programs: accepted machine memory to source content -/
namespace Obs.Real
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoChecker.V1 HairyCairoChecker.V1.Target HairyCairoSpec.Target HairyCairoChecker

theorem traced_returns {P : Nat → Option PStmt} {H : RunContext} {i : Nat} {V : Refine.Env Sierra.Value}
    {vs : List Sierra.Value} {es} (h : ArrayFlow.Traced P H i V vs es) : Returns P H i V vs := by
  induction h with
  | ret a b => exact .ret a b
  | invoke a b c d e f _ ih => exact .invoke a b c d e f ih
  | call a b _ c _ l r => exact .call a b l c r

/-- **Every memory that the verifier accepts reads as the source value.** The machine, the class, the
acceptance and the recorded program are the project's own. The new premise is `Observes`, a fact about
Sierra alone. Neither allocation contract occurs. -/
theorem accepted_reads {p : V1.Sierra} {A : Artifact} {i : Input p} {l : Layout} {e n : Nat} {m : Memory}
    {z : Registers} {cap : Nat} {t : Ty} {spec : t.den} (h : Contained p A)
    (ok : ArrayContents.verify p A.casm A.cert A.md A.report.envs = true)
    (sizes : p.sizesOf (i.f.params.map Prod.snd) = .ok (i.args.map List.length))
    (obs : Observes cap (ArrayContents.program p A.casm A.cert A.md A.report.envs) i.f.entry
      (Refine.Env.ofList (i.f.params.map Prod.fst) i.args) t spec)
    (safe : ∀ H, Enforced H → ¬ IllTyped (strictMeaning p A.md) H i.f.entry
      (Refine.Env.ofList (i.f.params.map Prod.fst) i.args))
    (acc : Target.Accepts (abi p) A i l e m n z) (entry : (abi p).entry A i e)
    (total : ∀ a, (m a).isSome) (field : FieldMemory m) :
    ∃ cells, (stackRef cells.length).eval m z = some cells ∧ read cap m t cells = some spec := by
  obtain ⟨u, run, rfl⟩ := h.backend acc entry total sizes
  rcases ArrayContents.run_sound h.checked ok i.declared sizes field run with
    ⟨vs, es, traced, _, stack, _⟩ | bad
  · exact ⟨vs.flatten, by rw [stackRef_eval_ap (s := u) (t := ⟨l.fin, u.ap, l.old⟩) rfl]; exact stack,
      obs.shows _ ⟨total, field⟩ _ (traced_returns traced)⟩
  · exact absurd bad (safe _ ⟨total, field⟩)
#print axioms accepted_reads
end Obs.Real
