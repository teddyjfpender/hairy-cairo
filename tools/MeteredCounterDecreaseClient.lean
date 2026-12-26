import MeteredCounterDecreaseProgress
import Lean.Data.Json

/-! Consumer of the real decrease selector in an empty deployment map.
Keep a true missing-contract panic distinct from a rejected transcript. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredCounter Lean

namespace DecreaseClient

def table : List (Entry × MeteredABI.Signature) :=
  contract.entries.map fun e =>
    (e,⟨MeteredABI.implicits e ++ [MeteredABI.calldata],
        MeteredABI.implicits e ++ [MeteredABI.panicResult]⟩)

private theorem typed : MeteredABI.validate table := by decide

theorem preserved {s : World} {owner caller gas limit amount : Nat} {r : Receipt} {w : Witness}
    (auth : (Decrease.invoke caller owner s amount gas).valid external228)
    (fits : amount < 2^128) (valid : s.get ownerKey < 2^251)
    (ok : MeteredABI.accepts table
      {(Decrease.invoke caller owner s amount gas) with stepLimit := limit} external228 r w) :
    r.after = s ∧ r.outcome.panic = true := by
  obtain ⟨_,_,rfl⟩ := (Decrease.exact_decrease (r := r)
    typed rfl auth fits valid limit).mp ⟨w,ok⟩
  exact Decrease.rollback s amount gas

#print axioms preserved

private def setCell (w : Witness) (address : Address) (x : Value) : Witness :=
  let memory := w.fixture.memory.map fun cell =>
    if cell.address == address then {cell with value := x} else cell
  {w with fixture := {w.fixture with memory := memory}}

private def row : Op → Json
  | .read g k v => toJson ["StorageRead",toString g,"0",toString k,toString (g-5000),"0",toString v]
  | .storageFailure g k none =>
    let words := ["StorageRead",toString g,"0",toString k,toString g,"1"]
    toJson (words.map toJson ++ [toJson [toString (ascii "Syscall out of gas")]])
  | .contractMiss g a sel args =>
    let words := ["CallContract",toString g,toString a,toString sel]
    toJson (words.map toJson ++ [toJson (args.map toString),toJson (toString (missingLeft g)),
      toJson "1",toJson ((missingWords g).map toString),Json.null])
  | _ => Json.null

def check (n a gas : Nat) : IO Unit := do
  let s := Constructor.after ⟨[],[]⟩ 7 a
  let q := Decrease.invoke 9 77 s n gas
  let w := Decrease.proposal 9 77 s n gas
  let r := Decrease.result s n gas
  unless MeteredABI.accepts table {q with stepLimit := r.steps} external228 r w do
    throw (IO.userError s!"decrease rejected with {r.steps} steps and {gas} gas")
  if MeteredABI.accepts table {q with stepLimit := r.steps-1} external228 r w then
    throw (IO.userError "short step budget accepted")
  unless inspect q r w == .returned r do
    throw (IO.userError "decision disagrees with decrease frame")
  if gas ≥ 68400 then
    unless inspect {q with ctx := {q.ctx with emptyDeployments := false}} r w == .invalidWitness do
      throw (IO.userError "accepted a missing call without the empty deployment policy")
    unless inspect q r (setCell w ⟨3,12⟩ (ptr 4 1)) == .invalidWitness do
      throw (IO.userError "nonempty call arguments accepted")
    for addr in [Address.mk 1 30,⟨3,10⟩,⟨32,0⟩] do
      unless inspect q r (setCell w addr (word 0)) == .invalidWitness do
        throw (IO.userError "altered address test, selector or panic payload accepted")
    let other := Constructor.after ⟨[],[]⟩ 7 (a+1)
    unless inspect {q with before := other} {r with after := other} w == .invalidWitness do
      throw (IO.userError "accepted a read from the wrong owner slot")
  IO.println (Json.compress (Json.mkObj [("gas",toJson gas),("steps",toJson r.steps),
    ("left",toJson r.remaining),("values",toJson (r.outcome.words.map toString)),
    ("range",toJson r.used),("panic",toJson r.outcome.panic),("effects",toJson (r.ops.map row)),
    ("readback",toJson [toString (r.after.get key)])]))

end DecreaseClient

def main : IO Unit := do
  for (n,a) in [(0,0),(1,77),(2^128-1,2^251-1)] do
    for g in [10000,63399,63400,68399,68400,129399,129400,2^40] do DecreaseClient.check n a g
