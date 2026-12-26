import MeteredCounterGetter
import Lean.Data.Json

/-! A single public client consumes the all-budget theorem. Controls
exercise the actual receipts and the two adversarial withdrawal choices. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredCounter Lean

namespace CounterBudgetClient

def table : List (Entry × MeteredABI.Signature) :=
  contract.entries.map fun e =>
    (e,⟨MeteredABI.implicits e ++ [MeteredABI.calldata],
        MeteredABI.implicits e ++ [MeteredABI.panicResult]⟩)

private theorem typed : MeteredABI.validate table := by decide

/-- Both gas failures and success preserve storage, including shadow
entries, and all prior events. -/
theorem readOnly {s : World} {owner caller gas limit : Nat} {r : Receipt} {w : Witness}
    (valid : (request caller owner s gas).valid entry) (fits : s.get key < 2^128)
    (accepted : MeteredABI.accepts table {(request caller owner s gas) with stepLimit := limit}
      entry r w) : r.after = s := by
  obtain ⟨_,_,rfl⟩ := (exact_getter (r := r) typed rfl valid fits limit).mp ⟨w,accepted⟩
  unfold getterResult
  split
  · rfl
  · split <;> rfl

#print axioms readOnly

private def setCell (w : Witness) (address : Address) (x : Value) : Witness :=
  let memory := w.fixture.memory.map fun cell =>
    if cell.address == address then {cell with value := x} else cell
  {w with fixture := {w.fixture with memory := memory}}

def check (v gas : Nat) : IO Unit := do
  let s : World := ⟨[(key,v),(key,19),(88,44)],[([1],[2])]⟩
  let q := request 9 77 s gas
  let w := getterWitness 9 77 s gas
  let r := getterResult s gas
  unless MeteredABI.accepts table {q with stepLimit := r.steps} entry r w do
    throw (IO.userError s!"getter rejected with step budget {r.steps} and gas {gas}")
  if MeteredABI.accepts table {q with stepLimit := r.steps-1} entry r w then
    throw (IO.userError "short step budget accepted")
  unless inspect q r w == .returned r do
    throw (IO.userError "getter decision disagrees with the frame")
  if gas < 19480 then
    let forged := setCell w ⟨1,7⟩ (word (if gas < 14480 then 1 else 0))
    unless inspect q r forged == .invalidWitness do
      throw (IO.userError "incorrect withdrawal branch accepted")
    if gas ≥ 14480 then
      let fake := setCell w ⟨3,1⟩ (word 5000)
      unless inspect q r fake == .invalidWitness do
        throw (IO.userError "gas override at the system site accepted")
    unless inspect q r (setCell w ⟨32,0⟩ (word 0)) == .invalidWitness do
      throw (IO.userError "changed error payload accepted")
  IO.println (Json.compress (Json.mkObj [("gas",toJson gas),("steps",toJson r.steps),
    ("left",toJson r.remaining),("values",toJson (r.outcome.words.map toString)),
    ("range",toJson r.used),("panic",toJson r.outcome.panic),("records",toJson r.ops.length)]))

end CounterBudgetClient

def main : IO Unit := do
  for v in [0,7,2^128-1] do
    for gas in [10000,14479,14480,19479,19480,2^40] do CounterBudgetClient.check v gas
