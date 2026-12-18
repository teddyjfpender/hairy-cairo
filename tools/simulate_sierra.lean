import HairyCairoChecker.SierraCasm.Simulation

/-! Run from checker/ with lake env lean --run ../tools/simulate_sierra.lean BATCH.json.
Outputs one JSON array in request order. A failed trial returns an error, never a value.
-/

open Lean (Json toJson)
open HairyCairoChecker

private def sample (program : V1.Sierra) (entry budget : Nat) (args : Json)
    (billing : Option Simulation.ScalarGas) : Except String Json := do
  let values ← (← args.getArr?).toList.mapM fun arg => do
    let x ← arg.getStr?
    let some n := x.toNat? | throw s!"invalid scalar {x}"
    unless toString n == x do throw "noncanonical scalar"
    return n
  let result ← Simulation.run program entry values budget billing
  let trace := result.trace.map fun e =>
    Json.mkObj [("index", toJson e.index), ("branch", toJson e.branch),
      ("inputs", toJson e.inputs), ("outputs", toJson e.outputs)]
  return Json.mkObj [("status", .str (if result.panic then "panic" else "success")),
    ("values", toJson (result.values.map (fun x => toString x.val))),
    ("range_checks", toJson result.rangeChecks), ("bitwise", toJson result.bitwise),
    ("gas", toJson (result.gas.map toString)),
    ("trace", .arr trace)]

private def driver (input : String) : Except String Json := do
  let cases ← (← Json.parse input).getArr?
  let rows ← cases.mapM fun row => do
    let program ← V1.Sierra.parse (← row.getObjVal? "program")
    let entry ← row.getObjValAs? Nat "entry"
    let budget ← row.getObjValAs? Nat "budget"
    unless budget ≤ 100000 do throw "budget above test limit"
    let samples ← (← row.getObjVal? "samples").getArr?
    let charges ← match row.getObjVal? "scalar_charges" with
      | .error _ => pure none
      | .ok raw => do
        let rows ← (← raw.getArr?).toList.mapM fun item => do
          return (← item.getObjValAs? Nat "statement", ← item.getObjValAs? Nat "amount")
        unless (rows.map Prod.fst).eraseDups.length == rows.length do throw "duplicate scalar charge"
        pure (some rows)
    let runOne (args : Json) : Except String Json := do
      match charges with
      | none => sample program entry budget args none
      | some prices =>
        let initial ← args.getObjValAs? Nat "entry_gas"
        sample program entry budget (← args.getObjVal? "args") (some ⟨initial, prices⟩)
    return Json.arr <| samples.map fun args =>
      match runOne args with
      | .ok output => output
      | .error reason => Json.mkObj [("error", .str reason)]
  return Json.arr rows

def main (argv : List String) : IO UInt32 := do
  let [path] := argv | throw (IO.userError "expected one Sierra batch file")
  match driver (← IO.FS.readFile path) with
  | .ok result => IO.println result.compress; return 0
  | .error reason => IO.eprintln reason; return 1
