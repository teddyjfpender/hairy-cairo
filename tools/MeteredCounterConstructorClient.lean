import MeteredCounterConstructorProgress
import Lean.Data.Json

/-! Consume the exact constructor theorem independently of the generator,
including cancellation after a successful first write. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredCounter Lean

namespace ConstructorClient

def table : List (Entry × MeteredABI.Signature) :=
  contract.entries.map fun e =>
    (e,⟨MeteredABI.implicits e ++ [MeteredABI.calldata],
        MeteredABI.implicits e ++ [MeteredABI.panicResult]⟩)

private theorem typed : MeteredABI.validate table := by decide

/-- Even if only the second write fails, no prefix of the private journal
can escape to the public state. This holds over arbitrary previous values. -/
theorem canceled {s : World} {owner caller gas limit n a : Nat} {r : Receipt} {w : Witness}
    (valid : (Constructor.invoke caller owner s n a gas).valid constructorEntry)
    (amount : n < 2^128) (address : a < 2^251)
    (first : 30750 ≤ gas) (second : gas < 35750)
    (ok : MeteredABI.accepts table
      {(Constructor.invoke caller owner s n a gas) with stepLimit := limit} constructorEntry r w) :
    r.after = s ∧ r.outcome.panic = true ∧ r.ops.length = 2 := by
  obtain ⟨_,_,rfl⟩ := (Constructor.exact_constructor (r := r)
    typed rfl valid amount address limit).mp ⟨w,ok⟩
  rw [Constructor.result,if_neg (by omega),if_neg (by omega),if_pos second]
  exact ⟨rfl,rfl,rfl⟩

#print axioms canceled

private def setCell (w : Witness) (address : Address) (x : Value) : Witness :=
  let memory := w.fixture.memory.map fun cell =>
    if cell.address == address then {cell with value := x} else cell
  {w with fixture := {w.fixture with memory := memory}}

private def opRow : Op → Json
  | .write g k v => toJson ["StorageWrite",toString g,"0",toString k,toString v,toString (g-5000),"0"]
  | .storageFailure g k (some v) =>
    let words := ["StorageWrite",toString g,"0",toString k,toString v,toString g,"1"]
    toJson (words.map toJson ++ [toJson [toString (ascii "Syscall out of gas")]])
  | _ => Json.null

def check (n a gas : Nat) : IO Unit := do
  let s : World := ⟨[],[]⟩
  let q := Constructor.invoke 9 77 s n a gas
  let w := Constructor.proposal 9 77 s n a gas
  let r := Constructor.result s n a gas
  unless MeteredABI.accepts table {q with stepLimit := r.steps} constructorEntry r w do
    throw (IO.userError s!"constructor rejected with {r.steps} steps and {gas} gas")
  if MeteredABI.accepts table {q with stepLimit := r.steps-1} constructorEntry r w then
    throw (IO.userError "short step budget accepted")
  unless inspect q r w == .returned r do
    throw (IO.userError "constructor decision disagrees with the frame")
  unless inspect {q with budget := 9999} r w == .belowPrecharge do
    throw (IO.userError "precharge rejected as a panic")
  let changes := if gas < 25750 then [(7,1)] else [(7,0),(11,0),(20,0)]
  for (i,x) in changes do
    unless inspect q r (setCell w ⟨1,i⟩ (word x)) == .invalidWitness do
      throw (IO.userError s!"accepted a forged branch at stack offset {i}")
  if gas ≥ 30750 then
    unless inspect q r (setCell w ⟨3,10⟩ (word key)) == .invalidWitness do
      throw (IO.userError "accepted a write to the wrong slot")
    let partialWorld : World := ⟨[(key,n)],[]⟩
    unless inspect q {r with after := partialWorld} w == .invalidWitness do
      throw (IO.userError "partial write escaped or second write disappeared")
  IO.println (Json.compress (Json.mkObj [("gas",toJson gas),("steps",toJson r.steps),
    ("left",toJson r.remaining),("values",toJson (r.outcome.words.map toString)),
    ("range",toJson r.used),("panic",toJson r.outcome.panic),("effects",toJson (r.ops.map opRow)),
    ("readback",toJson [toString (r.after.get key)])]))

end ConstructorClient

def main : IO Unit := do
  for (n,a) in [(0,0),(7,42),(2^128-1,2^251-1)] do
    for g in [10000,25749,25750,30749,30750,35749,35750,2^40] do ConstructorClient.check n a g
