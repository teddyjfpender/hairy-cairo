import HairyCairoChecker.SierraCasm.Semantic
import HairyCairoChecker.SierraCasm.Funded
import HairyCairoSpec.Refine.ExecutionTree

/-! # All-path Sierra termination at the two semantic gates

No fuel parameter or premise that a machine execution has succeeded
is needed for the Sierra direction. The CASM conclusion remains tied to
the same grouped results and retains the explicit machine hypotheses.
-/

namespace HairyCairoChecker.V1

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow

variable {p : Sierra} {c : Casm} {t : Cert} {md : Meta} {r : Report}
  {mode : Semantic.Mode} {f : SFunc} {args : List Sierra.Value}

/-- A strict computation at every heap, with exactly the outcomes to
which returning machine runs must conform. -/
def Terminating (p : Sierra) (md : Meta) (f : SFunc) (args : List Sierra.Value)
    (render : Felt → List Sierra.Value) : Prop :=
  ∀ H, SierraSteps.Certified (strictMeaning p md) H f.entry
    (Refine.Env.ofList (f.params.map Prod.fst) args) (fun ys => ∃ ptr, ys = render ptr)

namespace Semantic

/-- Derive the complete tree for both kinds of accepted program. -/
theorem Accepted.tree (h : Accepted p c t md r mode) (hf : f ∈ p.funcs)
    (ha : Automatic.Admissible p f args) (H : RunContext) :
    AllPaths (strictMeaning p md) H f.entry (Refine.Env.ofList (f.params.map Prod.fst) args) := by
  cases h with
  | deterministic ok =>
    obtain ⟨_,_,_,_,run,_⟩ := Automatic.progress ok hf ha H
    exact run.allPaths
  | family ok =>
    obtain ⟨_,_,_,ev,_⟩ := AutomaticOutcome.progress ok hf ha H
    exact (AutomaticOutcome.evaluate_sound ev H).2.2.allPaths

/-- All declared functions, all admissible inputs, every permitted choice. -/
theorem Accepted.progress (h : Accepted p c t md r mode) (hf : f ∈ p.funcs)
    (ha : Automatic.Admissible p f args) :
    ∃ o, Allowed p f o mode ∧ Terminating p md f args o.render ∧ Machine p c t md r f args o := by
  obtain ⟨_,o,allowed,exact,machine⟩ := h.sound hf ha
  exact ⟨o,allowed,fun H => SierraSteps.certified (h.tree hf ha H) (exact H).2,machine⟩

end Semantic

namespace Funded

open HairyCairoSpec.Refine.Charged HairyCairoSpec.Math.Charged
open Charged (Pricing)

/-- The guarded gate quantifies over exactly the same counter bound
as the checked entry ledger. Gas exhaustion is a result, too. -/
theorem Checked.progress {rates : Pricing p md} (a : Checked rates c t r) (hf : f ∈ p.funcs)
    (typed : Automatic.Admissible p f args)
    (space : Admits (a.limit f).headroom (counter args)) :
    ∃ g o, a.post f = some g ∧ g.valid (counter args) o ∧ a.eval f args = .ok o ∧
      Terminating p md f args o.render ∧ Machine p c t md r f args o := by
  obtain ⟨g,o,found,valid,ev,exact,machine⟩ := a.sound hf typed space
  exact ⟨g,o,found,valid,ev,fun H =>
    SierraSteps.certified (exact.allPaths H) (exact.exact H),machine⟩

end Funded
end HairyCairoChecker.V1
