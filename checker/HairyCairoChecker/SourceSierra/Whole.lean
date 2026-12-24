import HairyCairoChecker.SourceSierra.EndToEnd
import HairyCairoChecker.SourceSierra.Report

/-!
# The check from Cairo source bytes to CASM

`acceptWhole` decides the premises of the two end-to-end theorems for one source file, one Sierra
program and one CASM artifact: the class of the artifact (`enroll`), the bound on its steps
(`Covered.passes`), and the source claim (`check`) with the gas amounts of the artifact. An accepted
result contains the proofs. `Whole.exact`, `Whole.exactWords` and `Whole.upToPanicData` are the
statements that they give, and the report names the strongest one that holds. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.EndToEnd HairyCairoSpec.Target HairyCairoChecker.V1.Target
open Lean (Json)

/-- An accepted source file with its compiled program, and the proofs for both parts. -/
structure Whole (src : ByteArray) (p : V1.Sierra) (costs : Gas.Costs) (casm : V1.Casm) where
  /-- The CASM with the data of its certificate. -/
  A : Target.Artifact
  /-- It is the given CASM. -/
  same : A.casm = casm
  /-- How results are read. -/
  mode : Semantic.Mode
  /-- Bounds on the steps. -/
  ns : Array Nat
  /-- Source and Sierra positions of the functions. -/
  table : List (Nat × Nat)
  /-- The part from Sierra to CASM. -/
  passes : Passes p costs A mode ns
  /-- The part from the source to Sierra. -/
  valid : Validated p A.md mode src table

variable {Q R : Type} {src : ByteArray} {p : V1.Sierra} {costs : Gas.Costs} {casm : V1.Casm}

/-- **What an accepted file means when its Sierra types have no panic**, at an honest placement of memory
(`Abi.honestly`). It says nothing about other placements, which a verifier accepts too. -/
theorem Whole.exact (w : Whole src p costs casm) (plain : w.mode = .deterministic)
    (H : Interface (Call src) Q R) :
    ∃ L : Link p src w.table, EndToEnd H atMost EndToEnd.Outcome.Settled
      (tariff (source src) fun j _ => price p w.A w.ns (L.place j))
      (platform (calls p L) (fun j => exactView p (L.place j)) (calls p L).honestly) src w.A :=
  Validated.endToEnd (plain ▸ w.passes) (plain ▸ w.valid) H

/-- **What an accepted file means when it can panic.** Every accepted run of the machine at an honest placement of
memory (`Abi.honestly`) gives the outcome of the source, and a panic has exactly the words of the source, read
from the memory of that run. `placed` is a check on the code (`appendsPlaced`). -/
theorem Whole.exactWords (w : Whole src p costs casm)
    (placed : appendsPlaced p w.A.md w.A.report.envs = true) (H : Interface (Call src) Q R) :
    ∃ L : Link p src w.table, EndToEnd H atMost EndToEnd.Outcome.Settled
      (tariff (source src) fun j _ => price p w.A w.ns (L.place j))
      (platformWith (calls p L) (fun j => spoken p w.mode (L.place j)) (calls p L).honestly) src w.A :=
  Validated.exactWords w.passes placed w.valid H

/-- **What every accepted file means**, at an honest placement of memory (`Abi.honestly`). The data of a panic is
not compared here. -/
theorem Whole.upToPanicData (w : Whole src p costs casm) (H : Interface (Call src) Q R) :
    ∃ L : Link p src w.table, UpToPanicData H atMost
      (tariff ((source src).map blur) fun j _ => price p w.A w.ns (L.place j))
      (platform (calls p L) (fun j => blurredView p w.mode (L.place j)) (calls p L).honestly)
      src w.A :=
  Validated.upToPanicData w.passes w.valid H

/-- Decides the premises. `table` is part of the claim, and `roles` is not trusted. -/
def acceptWhole (src : ByteArray) (p : V1.Sierra) (costs : Gas.Costs) (casm : V1.Casm)
    (cert : Cert) (table : List (Nat × Nat)) (roles : List (Nat × Role)) :
    Except String (Whole src p costs casm) := do
  let ⟨(mode, A), same, covered⟩ ← enroll p casm cert costs
  let ⟨ns, passes⟩ ← covered.passes
  let ⟨valid⟩ ← check p A.md mode src table roles
  return ⟨A, same, mode, ns, table, passes, valid⟩

/-- The report. Each theorem is named only if its premise was decided. -/
def Whole.json (w : Whole src p costs casm) : Json :=
  let (claim, policy) := match w.mode with
    | .deterministic => ("Whole.exact", "exact")
    | .family => if appendsPlaced p w.A.md w.A.report.envs then ("Whole.exactWords", "exact-words")
      else ("Whole.upToPanicData", "panic-results")
  Json.mkObj [("result", .str "accepted"),
    ("claim", .str s!"HairyCairoChecker.V1.SourceSierra.{claim}"), ("policy", .str policy),
    ("table", .arr (w.table.map fun (e, k) => Json.arr #[.num e, .num k]).toArray)]

end HairyCairoChecker.V1.SourceSierra
