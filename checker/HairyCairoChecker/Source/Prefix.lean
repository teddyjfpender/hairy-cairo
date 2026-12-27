import HairyCairoChecker.SierraCasm.AutomaticRun

/-! # Runs from the start of a checked run, and cells that a step leaves alone

A validator checks one live run up to a stopping state. The machine is
deterministic, so any other live run from the same start visits only states of
the checked run. Memory does not change either, so a cell of the old frame is
the same cell of the new frame at a moved offset.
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

/-- A cell below `ap` after `ap` moved. The new offset is a side condition, since the
unifier takes very long to find it. -/
theorem read_moved {m : Memory} {s t : Registers} {d : Nat} (ap : t.ap = s.ap+d) (fp : t.fp = s.fp)
    {i j : Int} (moved : j = i-d) : CellRef.read m t ⟨.ap,j⟩ = CellRef.read m s ⟨.ap,i⟩ :=
  moved ▸ CellRef.read_shift ap fp ⟨.ap,i⟩

/-- A cell of the same frame. -/
theorem read_frame {m : Memory} {s t : Registers} (fp : t.fp = s.fp) (i : Int) :
    CellRef.read m t ⟨.fp,i⟩ = CellRef.read m s ⟨.fp,i⟩ := by
  simp only [CellRef.read,CellRef.addr,Registers.base,fp]

end HairyCairoChecker.Source
