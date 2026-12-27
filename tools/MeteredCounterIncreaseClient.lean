import MeteredCounterIncreaseProgress
import Lean.Data.Json

/-! A caller gets a committed increment with one exact event or the
original world. This client neither trusts the private proposal nor
assumes the sum of the two public u128s fits another u128. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredCounter Lean

namespace IncreaseClient

def table : List (Entry × MeteredABI.Signature) :=
  contract.entries.map fun e =>
    (e,⟨MeteredABI.implicits e ++ [MeteredABI.calldata],
        MeteredABI.implicits e ++ [MeteredABI.panicResult]⟩)

private theorem typed : MeteredABI.validate table := by decide

theorem atomic {s : World} {owner caller gas limit amount : Nat} {r : Receipt} {w : Witness}
    (auth : (Increase.invoke caller owner s amount gas).valid external112)
    (fits : amount < 2^128) (valid : s.get key < 2^128)
    (ok : MeteredABI.accepts table
      {(Increase.invoke caller owner s amount gas) with stepLimit := limit} external112 r w) :
    (r.outcome.panic = false ↔ 49990 ≤ gas ∧ s.get key+amount < 2^128) ∧
    (r.outcome.panic = false → r.after.get key = s.get key+amount ∧
      r.after.get ownerKey = s.get ownerKey ∧
      r.after.events = s.events ++ [([increasedKey],[amount])]) ∧
    (r.outcome.panic = true → r.after = s) := by
  obtain ⟨_,_,rfl⟩ := (Increase.exact_increase (r := r)
    typed rfl auth fits valid limit).mp ⟨w,ok⟩
  refine ⟨Increase.commits_iff _ _ _,?_,Increase.rollback _ _ _⟩
  intro committed
  rw [Increase.commits s amount gas committed]
  exact Increase.after_cells s amount

#print axioms atomic

private def setCell (w : Witness) (address : Address) (x : Value) : Witness :=
  let memory := w.fixture.memory.map fun cell =>
    if cell.address == address then {cell with value := x} else cell
  {w with fixture := {w.fixture with memory := memory}}

private def failed := [toJson "1",toJson [toString (ascii "Syscall out of gas")]]

private def row : Op → Json
  | .read g k v => toJson ["StorageRead",toString g,"0",toString k,toString (g-5000),"0",toString v]
  | .write g k v => toJson ["StorageWrite",toString g,"0",toString k,toString v,toString (g-5000),"0"]
  | .storageFailure g k none =>
    toJson (["StorageRead",toString g,"0",toString k,toString g].map toJson ++ failed)
  | .storageFailure g k (some v) =>
    toJson (["StorageWrite",toString g,"0",toString k,toString v,toString g].map toJson ++ failed)
  | .emit g keys data =>
    toJson [toJson "EmitEvent",toJson (toString g),toJson (keys.map toString),
      toJson (data.map toString),toJson (toString (g-1000)),toJson "0"]
  | .eventFailure g keys data =>
    toJson ([toJson "EmitEvent",toJson (toString g),toJson (keys.map toString),
      toJson (data.map toString),toJson (toString g)] ++ failed)
  | _ => Json.null

def check (old amount gas : Nat) : IO Unit := do
  let s := Constructor.after ⟨[],[]⟩ old 42
  let q := Increase.invoke 9 77 s amount gas
  let w := Increase.proposal 9 77 s amount gas
  let r := Increase.result s amount gas
  unless MeteredABI.accepts table {q with stepLimit := r.steps} external112 r w do
    throw (IO.userError s!"increase rejected with {r.steps} steps and {gas} gas")
  if MeteredABI.accepts table {q with stepLimit := r.steps-1} external112 r w then
    throw (IO.userError "short step budget accepted")
  unless inspect q r w == .returned r do
    throw (IO.userError "decision disagrees with increase frame")
  if gas ≥ 43990 then
    let flag := if 2^128 ≤ old+amount then 1 else 0
    unless inspect q r (setCell w ⟨1,27⟩ (word flag)) == .invalidWitness do
      throw (IO.userError "incorrect overflow choice accepted")
    if gas == 43990 && 2^128 ≤ old+amount then
      unless inspect q (Increase.noWrite s amount 5000) w == .invalidWitness do
        throw (IO.userError "out-of-gas write accepted instead of overflow")
  if gas ≥ 48990 && old+amount < 2^128 then
    let partialWorld := {s with cells := (key,old+amount)::s.cells}
    unless inspect q {r with after := partialWorld} w == .invalidWitness do
      throw (IO.userError "partial state escaped without the matching event")
    for (addr,x) in [(Address.mk 1 38,0),(⟨1,39⟩,1),(⟨33,0⟩,0),(⟨34,0⟩,amount+1)] do
      unless inspect q r (setCell w addr (word x)) == .invalidWitness do
        throw (IO.userError "altered event branch, key or amount accepted")
  if !r.outcome.panic then
    unless inspect q {r with remaining := r.remaining-10} w == .invalidWitness do
      throw (IO.userError "missing refund accepted")
  IO.println (Json.compress (Json.mkObj [("gas",toJson gas),("steps",toJson r.steps),
    ("left",toJson r.remaining),("values",toJson (r.outcome.words.map toString)),
    ("range",toJson r.used),("panic",toJson r.outcome.panic),("effects",toJson (r.ops.map row)),
    ("readback",toJson [toString (r.after.get key)])]))

end IncreaseClient

def main : IO Unit := do
  let top := 2^128-1
  for (v,n) in [(7,1),(0,top),(top,0),(top,1),(top,top)] do
    for g in [10000,38989,38990,43989,43990,48989,48990,49989,49990,2^40] do
      IncreaseClient.check v n g
