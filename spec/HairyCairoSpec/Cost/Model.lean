/-! # Cost model

The optimiser minimises *measured* cost: proving cost estimated from VM resources through a
versioned cost table (`bench/cost-tables/`), never instruction counts with hand-picked weights.
A table entry is only trusted once calibrated against a measurement whose provenance is recorded.
-/

namespace HairyCairoSpec.Cost

/-- What a run consumed. Mirrors `hc_core::ResourceReport`. -/
structure Resources where
  /-- VM steps. -/
  steps : Nat
  /-- Memory holes. -/
  memoryHoles : Nat
  /-- Builtin instances, by name. -/
  builtins : List (String × Nat)
  deriving Repr

/-- Weight of one resource unit in trace cells. -/
structure Weight where
  /-- Cells per unit. -/
  cellsPerUnit : Nat
  /-- Whether the weight was calibrated against a measurement. -/
  calibrated : Bool
  deriving Repr

/-- A cost table. -/
structure Table where
  /-- Cells per step. -/
  step : Weight
  /-- Cells per memory hole. -/
  hole : Weight
  /-- Cells per builtin instance, by builtin name. -/
  builtin : List (String × Weight)
  deriving Repr

/-- Estimated trace cells of a run under a table; unknown builtins cost nothing (and are reported
by the bench harness). -/
def estimate (t : Table) (r : Resources) : Nat :=
  r.steps * t.step.cellsPerUnit + r.memoryHoles * t.hole.cellsPerUnit +
  (r.builtins.map fun (name, n) =>
    n * ((t.builtin.lookup name).map (·.cellsPerUnit) |>.getD 0)).sum

/-- An estimate is trustworthy only if every weight it used was calibrated. -/
def Table.calibratedFor (t : Table) (r : Resources) : Bool :=
  t.step.calibrated && t.hole.calibrated &&
  r.builtins.all fun (name, _) => (t.builtin.lookup name).any (·.calibrated)

end HairyCairoSpec.Cost
