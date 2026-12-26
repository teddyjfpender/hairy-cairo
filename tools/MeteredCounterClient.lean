import MeteredCounter
import Lean.Data.Json

/-! Trust-boundary controls for the original getter. The forged storage
read is a valid CPU and journal proposal in isolation, so rejection must
come from its disagreement with the caller's initial world. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredCounter Lean

namespace CounterClient

def table : List (Entry × MeteredABI.Signature) :=
  contract.entries.map fun e =>
    (e,⟨MeteredABI.implicits e ++ [MeteredABI.calldata],
        MeteredABI.implicits e ++ [MeteredABI.panicResult]⟩)

theorem typed : MeteredABI.validate table := by decide

/-- The caller may choose the world. There is no assumption about how the
previous value was produced. -/
def prior (v : Nat) : World :=
  ⟨[(key,v),(key,19),(88,44)],[([1],[2])]⟩

theorem authored {v gas : Nat} (fits : v < 2^128) (paid : 19480 ≤ gas) (small : gas < 2^64)
    (limit : Nat) (r : Receipt) :
    (∃ w, MeteredABI.accepts table {(request 9 77 (prior v) gas) with stepLimit := limit}
      entry r w) ↔ 28 ≤ limit ∧ r = success (prior v) gas := by
  apply exact_get (caller := 9) (owner := 77) (s := prior v) (budget := gas) typed rfl _ paid fits
  refine valid_iff.mpr ⟨by decide,by decide,small,?_⟩
  intro kv mem
  simp only [prior,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨show key < 2^251 from by decide,fits.trans (by decide)⟩
  · decide
  · decide

#print axioms authored

private def changeFlag (w : Witness) (offset n : Nat) : Witness :=
  let update := w.fixture.memory.map fun cell =>
    if cell.address == ⟨1,offset⟩ then {cell with value := word n} else cell
  {w with fixture := {w.fixture with memory := update}}

def check (v gas : Nat) : IO Unit := do
  let s := prior v
  let q := request 9 77 s gas
  let w := witness 9 77 s gas
  let r := success s gas
  unless MeteredABI.accepts table {q with stepLimit := 28} entry r w do
    throw (IO.userError "valid getter witness rejected")
  if MeteredABI.accepts table {q with stepLimit := 27} entry r w then
    throw (IO.userError "short step budget accepted")
  unless inspect q r (changeFlag w 15 2) == .returned r do
    throw (IO.userError "noncanonical nonzero branch flag changed the receipt")
  for offset in [7,15] do
    unless inspect q r (changeFlag w offset 0) == .invalidWitness do
      throw (IO.userError "incorrect branch accepted")
  let other := prior (if v == 1 then 0 else 1)
  let fake := witness 9 77 other gas
  let proposal := {(success other gas) with after := s}
  unless Trace.checkWith (boundary q proposal fake) (statement q entry proposal fake) fake.fixture do
    throw (IO.userError "unrelated rejection of the inconsistent-world control")
  unless inspect q proposal fake == .invalidWitness do
    throw (IO.userError "forged read accepted against the actual prestate")
  IO.println (Json.compress (Json.mkObj [("gas",toJson gas),("steps",toJson r.steps),
    ("left",toJson r.remaining),("values",toJson (r.outcome.words.map toString)),
    ("range",toJson r.used)]))

end CounterClient

def main : IO Unit := do
  for v in [0,7,2^128-1] do
    for gas in [19480,2^40] do CounterClient.check v gas
  let s := CounterClient.prior (2^128)
  let q := request 9 77 s 19480
  let w := witness 9 77 s 19480
  let r := success s 19480
  unless inspect q r w == .invalidWitness do throw (IO.userError "out-of-range counter returned")
  unless inspect {q with budget := 9999} r w == .belowPrecharge do
    throw (IO.userError "underfunded request entered")
