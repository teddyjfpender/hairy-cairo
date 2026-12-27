import HairyCairoChecker.SierraCasm.Keccak
import HairyCairoSpec.Contract.Entry
import Lean.Data.Json

/-! Run the entry points of a contract as its source says, next to finished runs of the compiled class on the testing
host of cairo-lang-runner 2.22.0. `tools/check_contract_source.py` writes the job. This is a comparison and no proof.

The storage is our own map. It lives from one call to the next, and a panic drops the changes. Only the answer to other
system calls and a system call that failed are taken from the recorded run. -/

open HairyCairoSpec HairyCairoSpec.EndToEnd HairyCairoSpec.Contract
open Lean (Json)

private def felt (j : Json) : Except String Felt := do
  let some n := (← j.getStr?).toNat? | throw "expected a decimal string"
  unless n < PRIME do throw "word outside the field"
  return Felt.ofNat' n

private def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

private def key {α : Type} (f : Json → Except String α) (j : Json) (k : String) : Except String α := do
  f (← j.getObjVal? k)

/-- One system call of a recorded run: its name, its arguments and its answer. -/
private def seen (j : Json) : Except String (String × List (List Felt) × Answer) := do
  let #[name, _, args, _, flag, data] ← j.getArr? | throw "a system call has six fields"
  let answer ← match ← flag.getStr? with
    | "done" => .done <$> list (list felt) data
    | "failed" => .failed <$> list felt data
    | other => throw s!"unknown answer {other}"
  return (← name.getStr?, ← list (list felt) args, answer)

/-- The storage, and the recorded calls that are left. -/
private abbrev State := List (List Felt × Felt) × List (String × List (List Felt) × Answer)

private def host : Host State := fun (cells, rest) op args =>
  let next := rest.drop 1
  match rest.head? with
  | none => (.garbled, (cells, []))
  | some (_, _, .failed why) => (.failed why, (cells, next))
  | some (_, _, answer) => match op.name, args with
    | "StorageRead", [[d], [a]] => (.done [[(cells.lookup [d, a]).getD 0]], (cells, next))
    | "StorageWrite", [[d], [a], [v]] => (.done [], (([d, a], v) :: cells, next))
    | _, _ => (answer, (cells, next))

/-- One call: the entry point, the calldata, the gas, the withdrawal of the wrapper and the recorded run. -/
private def step (P : Cairo.Program) (entries : List Elab.Entry) (cells : List (List Felt × Felt)) (j : Json) :
    Except String (List (List Felt × Felt)) := do
  let name ← key (·.getStr?) j "name"
  let some e := entries.find? (·.name == name) | throw s!"{name}: no such entry point"
  let .ok a := e.act | throw s!"{name}: outside the fragment"
  let calls ← key (list seen) j "calls"
  let data ← key (list felt) j "data"
  let recorded ← match ← key (·.getStr?) j "ending" with
    | "returned" => pure (Final.returned data)
    | "panicked" => pure (Final.panicked data)
    | other => throw s!"unknown ending {other}"
  let gas ← key (·.getNat?) j "gas"
  if gas < Starknet.entryCost + (← key (·.getNat?) j "price") then
    unless calls.isEmpty && recorded == .panicked [Starknet.text "Out of gas"] do throw s!"{name}: expected to run out of gas"
    return cells
  let some (t, r, after, _) := a.run P 10000 host [] (← key (list felt) j "calldata") (cells, calls)
    | throw s!"{name}: the evaluator has no result"
  let ours := t.map fun x => (x.request.selector, x.request.args, x.response.answer)
  let theirs := calls.map fun (n, x, y) => (Starknet.text n, x, y)
  unless ours == theirs do throw s!"{name}: other system calls"
  unless r == recorded do throw s!"{name}: another ending: {repr r}"
  return match r with | .returned _ => after | .panicked _ => cells

/-- The arguments are a source, its module and a file with sequences of calls. Prints how many calls agree. -/
def main (args : List String) : IO UInt32 := do
  let [source, module, job] := args | throw (.userError "usage: SOURCE MODULE JOB")
  let .ok k := readContract HairyCairoChecker.Keccak.starknet (some module) (← IO.FS.readBinFile source)
    | throw (.userError "the source is refused")
  let text ← IO.FS.readFile job
  let sequences ← IO.ofExcept do (← Json.parse text).getArr?
  let mut agreed := 0
  for sequence in sequences do
    let mut cells := []
    for call in ← IO.ofExcept sequence.getArr? do
      match step k.program k.entries cells call with
      | .ok after => cells := after; agreed := agreed + 1
      | .error why => IO.eprintln s!"call {agreed}: {why}"; return 1
  IO.println agreed
  return 0
