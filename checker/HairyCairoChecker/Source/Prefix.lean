import HairyCairoChecker.SierraCasm.AutomaticRun

/-! # Every run from the start of a checked run is a prefix of it

A validator checks one live run up to a stopping state. The machine is
deterministic, so any other live run from the same start visits only states of
the checked run.
-/

namespace HairyCairoChecker.Source

open HairyCairoSpec.Casm HairyCairoSpec.Refine V1

/-- Let `run` satisfy `P` before each step, and let its last state fail `Q`.
Then a run that satisfies `Q` before each step ends where `P` holds or in `t`. -/
theorem visited {m : Memory} {P Q : Registers → Prop} {n : Nat} {s t : Registers}
    (run : RunS m P n s t) (stop : ¬ Q t) :
    ∀ {k u}, RunS m Q k s u → P u ∨ u = t := by
  induction run with
  | done =>
    intro _ _ other
    cases other with
    | done => exact .inr rfl
    | step live => exact (stop live).elim
  | step live step _ ih =>
    intro _ _ other
    cases other with
    | done => exact .inl live
    | step _ next rest =>
      cases Automatic.uniqueStep step next
      exact ih stop rest

end HairyCairoChecker.Source
