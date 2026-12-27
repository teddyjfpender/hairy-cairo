import HairyCairoChecker.SourceSierra.EndToEnd
import HairyCairoChecker.SourceSierra.Report

/-!
# The check from Cairo source bytes to CASM

`acceptEvery` decides the premises of the end-to-end theorems for one source file, one Sierra program without
a gas counter and one CASM artifact: the class of the artifact (`enroll`), the bound on its steps (`paced`), and
the source claim (`check`) with the gas amounts of the artifact. The program can be compiled with or without gas.
An accepted result contains the proofs. There are two structures.

| Structure | What it says |
| --- | --- |
| `EveryRun` | Every accepted run, at every placement of memory, has the outcome of the source |
| `Whole` | The same, and each call has an accepted run at each honest placement of memory (`Abi.honestly`) |

`Whole` needs advice of the reference prover for every statement. A program without it still has the first claim,
which a CASM program without any accepted run would satisfy too. Each structure has three theorems: equal outcomes,
equal outcomes with the words of a panic in memory, and equal outcomes up to these words. The report names the
strongest theorem that holds. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.SourceSierra

open HairyCairoSpec HairyCairoSpec.EndToEnd HairyCairoSpec.Target HairyCairoChecker.V1.Target
open Lean (Json)

/-- An accepted source file with its compiled program, and the proofs for both parts. -/
structure EveryRun (src : ByteArray) (p : V1.Sierra) (costs : Gas.Costs) (casm : V1.Casm) where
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
  covered : Covered p costs A mode
  /-- The numbers `ns` bound the steps. -/
  paced : Target.paced p A ns = true
  /-- The part from the source to Sierra. -/
  valid : Validated p A.md mode src table

/-- An accepted file whose calls have runs. -/
structure Whole (src : ByteArray) (p : V1.Sierra) (costs : Gas.Costs) (casm : V1.Casm) extends
    EveryRun src p costs casm where
  /-- The reference prover has advice for every statement. -/
  planned : Target.planned p A = true
  /-- No address is returned. -/
  clear : Target.clear p mode = true

variable {Q R : Type} {src : ByteArray} {p : V1.Sierra} {costs : Gas.Costs} {casm : V1.Casm}

/-! ## Every accepted run -/

/-- **Every accepted run has the outcome of the source**, at every placement of memory. For Sierra types without a
panic. It does not say that a run exists. -/
theorem EveryRun.exact (w : EveryRun src p costs casm) (plain : w.mode = .deterministic)
    (H : Interface (Call src) Q R) :
    ∃ L : Link p src w.table, SoundOnly H atMost EndToEnd.Outcome.Settled
      (tariff (source src) fun j _ => price p w.A w.ns (L.place j))
      (platform (calls p L) (fun j => exactView p (L.place j)) anywhere) (fun _ => True) src w.A :=
  Validated.everyRun (plain ▸ w.covered) (plain ▸ w.valid) (w.covered.contained.bounded w.paced) H

/-- **The same for a program that can panic.** A panic has exactly the words of the source, read from the memory of
the run. `placed` is a check on the code (`appendsPlaced`). -/
theorem EveryRun.exactWords (w : EveryRun src p costs casm)
    (placed : appendsPlaced p w.A.md w.A.report.envs = true) (H : Interface (Call src) Q R) :
    ∃ L : Link p src w.table, SoundOnly H atMost EndToEnd.Outcome.Settled
      (tariff (source src) fun j _ => price p w.A w.ns (L.place j))
      (platformWith (calls p L) (fun j => spoken p w.mode (L.place j)) anywhere) (fun _ => True) src w.A :=
  w.valid.everyRunWords w.covered placed (w.covered.contained.bounded w.paced) H

/-- **The same up to the words of a panic**, for every accepted file. -/
theorem EveryRun.upToPanicData (w : EveryRun src p costs casm) (H : Interface (Call src) Q R) :
    ∃ L : Link p src w.table, SoundOnly H atMost Blurred.Settled
      (tariff ((source src).map blur) fun j _ => price p w.A w.ns (L.place j))
      (platform (calls p L) (fun j => blurredView p w.mode (L.place j)) anywhere) (fun _ => True)
      src w.A :=
  w.valid.everyRunBlurred w.covered (w.covered.contained.bounded w.paced) H

/-! ## Every accepted run, and a run for each call -/

/-- The class of chapter 21 with a complete prover. -/
theorem Whole.passes (w : Whole src p costs casm) : Passes p costs w.A w.mode w.ns :=
  ⟨w.covered, w.planned, w.paced, w.clear⟩

/-- **What an accepted file means when its Sierra types have no panic.** At an honest placement of memory each call has
an accepted run with the outcome of the source. At every placement each accepted run has this outcome. -/
theorem Whole.exact (w : Whole src p costs casm) (plain : w.mode = .deterministic)
    (H : Interface (Call src) Q R) :
    ∃ L : Link p src w.table,
      EndToEnd H atMost EndToEnd.Outcome.Settled
        (tariff (source src) fun j _ => price p w.A w.ns (L.place j))
        (platform (calls p L) (fun j => exactView p (L.place j)) (calls p L).honestly) src w.A ∧
      SoundOnly H atMost EndToEnd.Outcome.Settled
        (tariff (source src) fun j _ => price p w.A w.ns (L.place j))
        (platform (calls p L) (fun j => exactView p (L.place j)) anywhere) (fun _ => True) src w.A := by
  obtain ⟨L, honest⟩ := Validated.endToEnd (plain ▸ w.passes) (plain ▸ w.valid) H
  obtain ⟨M, every⟩ := w.toEveryRun.exact plain H
  exact ⟨L, honest, M.eq L ▸ every⟩

/-- **What an accepted file means when it can panic.** The same, and a panic has exactly the words of the source,
read from the memory of the run. `placed` is a check on the code (`appendsPlaced`). -/
theorem Whole.exactWords (w : Whole src p costs casm)
    (placed : appendsPlaced p w.A.md w.A.report.envs = true) (H : Interface (Call src) Q R) :
    ∃ L : Link p src w.table,
      EndToEnd H atMost EndToEnd.Outcome.Settled
        (tariff (source src) fun j _ => price p w.A w.ns (L.place j))
        (platformWith (calls p L) (fun j => spoken p w.mode (L.place j)) (calls p L).honestly) src w.A ∧
      SoundOnly H atMost EndToEnd.Outcome.Settled
        (tariff (source src) fun j _ => price p w.A w.ns (L.place j))
        (platformWith (calls p L) (fun j => spoken p w.mode (L.place j)) anywhere) (fun _ => True)
        src w.A := by
  obtain ⟨L, honest⟩ := Validated.exactWords w.passes placed w.valid H
  obtain ⟨M, every⟩ := w.toEveryRun.exactWords placed H
  exact ⟨L, honest, M.eq L ▸ every⟩

/-- **What every accepted file with runs means.** The data of a panic is not compared here. -/
theorem Whole.upToPanicData (w : Whole src p costs casm) (H : Interface (Call src) Q R) :
    ∃ L : Link p src w.table,
      UpToPanicData H atMost
        (tariff ((source src).map blur) fun j _ => price p w.A w.ns (L.place j))
        (platform (calls p L) (fun j => blurredView p w.mode (L.place j)) (calls p L).honestly) src w.A ∧
      SoundOnly H atMost Blurred.Settled
        (tariff ((source src).map blur) fun j _ => price p w.A w.ns (L.place j))
        (platform (calls p L) (fun j => blurredView p w.mode (L.place j)) anywhere) (fun _ => True)
        src w.A := by
  obtain ⟨L, honest⟩ := Validated.upToPanicData w.passes w.valid H
  obtain ⟨M, every⟩ := w.toEveryRun.upToPanicData H
  exact ⟨L, honest, M.eq L ▸ every⟩

/-! ## The decision procedures -/

/-- Decides the premises of `EveryRun`. `table` is part of the claim, and `roles` is not trusted. `digest` is the one
of the Sierra file. -/
def acceptEvery (src : ByteArray) (p : V1.Sierra) (costs : Gas.Costs) (casm : V1.Casm)
    (cert : Cert) (digest : String) (table : List (Nat × Nat)) (roles : List (Nat × Role)) :
    Except String (EveryRun src p costs casm) := do
  unless costs.sierraSha256 == digest do throw "the costs belong to another Sierra file"
  let ⟨(mode, A), same, covered⟩ ← enroll p casm cert costs
  let ns := paces p A
  if paced : Target.paced p A ns = true then
    let ⟨_, valid⟩ ← check p A.md mode src table roles
    return ⟨A, same, mode, ns, table, covered, paced, valid⟩
  else throw "OBL-TARGET: no bound on the steps"

/-- Decides whether each call has a run. A refusal leaves the claim about every accepted run. -/
def EveryRun.whole (w : EveryRun src p costs casm) : Except String (Whole src p costs casm) :=
  if planned : Target.planned p w.A = true then
    if clear : Target.clear p w.mode = true then .ok { w with planned, clear }
    else .error "OBL-TARGET: an address is returned"
  else .error "OBL-TARGET: no advice"

/-- The report. Each theorem is named only if its premise was decided. `no_run` is there if no run was proved to
exist, and says why. -/
def EveryRun.json (w : EveryRun src p costs casm) : Json :=
  let (kind, runs, open_) := match w.whole with
    | .ok _ => ("Whole", "", [])
    | .error why => ("EveryRun", "every-run-", [("no_run", Json.str why)])
  let (claim, policy) := match w.mode with
    | .deterministic => ("exact", "exact")
    | .family => if appendsPlaced p w.A.md w.A.report.envs then ("exactWords", "exact-words")
      else ("upToPanicData", "panic-results")
  Json.mkObj ([("result", .str "accepted"),
    ("claim", .str s!"HairyCairoChecker.V1.SourceSierra.{kind}.{claim}"), ("policy", .str (runs ++ policy)),
    ("table", .arr (w.table.map fun (e, k) => Json.arr #[.num e, .num k]).toArray)] ++ open_)

end HairyCairoChecker.V1.SourceSierra
