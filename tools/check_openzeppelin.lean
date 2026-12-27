import HairyCairoChecker.Improve.Excerpt
import HairyCairoChecker.Improve.OpenZeppelin.Erc20

/-! Two questions about the summaries of the OpenZeppelin ERC20.

    check_openzeppelin.lean premises EVIDENCE...

EVIDENCE is a folder that `hc certify NEW --original OLD -o` wrote. For each folder this prints one JSON object. `accepted`
says that `accept` accepts the pair, or else `error` says why not. For each entry point, `reads` and `leads` are the premises
of its theorem in `Improve/OpenZeppelin/Erc20.lean`, and `covered` says that all paths of the original in this folder run the
summary, whatever its statements are. `paths` counts these paths.

    check_openzeppelin.lean calls FILE

FILE has recorded calls and the Pedersen hashes that they need. For each call this prints whether the summary admits it,
and how many changed copies of it the summary admits too. This compares and proves nothing.

`tools/check_openzeppelin.py` runs both. -/

open Lean HairyCairoChecker.Improve HairyCairoChecker.Improve.OpenZeppelin
open HairyCairoSpec
open HairyCairoSpec.Calls hiding Call Ending

/-- An entry point with its literal, selector, summary and theorem. -/
private structure Point where
  name : String
  code : Paths.Excerpt
  selector : Nat
  summary : Hashes → List Word → Behaviour
  proved : ∀ {x : Optimized} {old new c cert} {doors : Doors}, x.Valid old new c cert → x.join.reads code = true →
    x.leads cert doors selector code.entry = true → x.Answers c cert doors selector (Erc20.Follows summary)

private def points : List Point := [
  ⟨"transfer", transferCode, transferSelector, Erc20.transfer, transfer_answers⟩,
  ⟨"approve", approveCode, approveSelector, Erc20.approve, approve_answers⟩,
  ⟨"transfer_from", transferFromCode, transferFromSelector, Erc20.transferFrom, transferFrom_answers⟩,
  ⟨"transferFrom", transferFromCamelCode, transferFromCamelSelector, Erc20.transferFrom, transferFromCamel_answers⟩]

/-- The table of the class, as `hc certify` wrote it. -/
private def readDoors (dir : String) : IO Doors := do
  let table ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir ++ "/class-entries.json")))
  IO.ofExcept do
    (← (← table.getObjVal? "external").getArr?).toList.mapM fun row => do
      let some selector := (← (← row.getArrVal? 0).getStr?).toNat? | throw "a selector is no number"
      return (selector, ← (← row.getArrVal? 1).getNat?, ← (← row.getArrVal? 2).getNat?)

private def judge (dir : String) : IO Json := do
  match ← readPair dir with
  | .error why => return .mkObj [("accepted", false), ("error", why)]
  | .ok r =>
    let doors ← readDoors dir
    let rows ← points.mapM fun p => do
      let own ← IO.ofExcept (r.pair.join.excerpt p.code.start.1)
      let covered := r.pair.join.reads own && coveredBy p.name own
      let row (reads leads proved : Bool) := (p.name, Json.mkObj
        [("reads", reads), ("leads", leads), ("covered", covered), ("paths", toJson (pathsOf own)), ("proved", proved)])
      if reads : r.pair.join.reads p.code = true then
        if leads : r.pair.leads r.cert doors p.selector p.code.entry = true then
          have _ := p.proved r.valid reads leads
          return row true true true
        else return row true false false
      else return row false (r.pair.leads r.cert doors p.selector p.code.entry) false
    return .mkObj [("accepted", true), ("points", .mkObj rows)]

/-! ## Recorded calls -/

private def word (j : Json) : Except String Word := do
  let some n := (← j.getStr?).toNat? | throw "a word is no number"
  return n

private def list (f : Json → Except String α) (j : Json) : Except String (List α) := do (← j.getArr?).toList.mapM f

private def exchange (j : Json) : Except String Exchange := do
  let args ← list (list word) (← j.getArrVal? 1)
  let data ← list (list word) (← j.getArrVal? 3)
  let request : Request ← match ← (← j.getArrVal? 0).getStr?, args with
    | "GetExecutionInfo", [] => pure .info
    | "StorageRead", [[0], [a]] => pure (.read a)
    | "StorageWrite", [[0], [a], [v]] => pure (.write a v)
    | "EmitEvent", [keys, data] => pure (.emit keys data)
    | name, _ => throw s!"a request that the summaries do not have: {name}"
  match ← (← j.getArrVal? 2).getStr?, data with
  | "done", data => return ⟨request, .done data⟩
  | "failed", [reason] => return ⟨request, .failed reason⟩
  | _, _ => throw "an answer of an unknown kind"

private def call (j : Json) : Except String Calls.Call := do
  let data ← list word (← j.getObjVal? "data")
  let ending : Calls.Ending ← match ← (← j.getObjVal? "ending").getStr? with
    | "returned" => pure (.returned data)
    | "panicked" => pure (.panicked data)
    | other => throw s!"an ending of an unknown kind: {other}"
  let calldata ← list word (← j.getObjVal? "calldata")
  return { calldata, exchanges := ← list exchange (← j.getObjVal? "exchanges"), ending }

/-- The same call with one thing wrong. -/
private def changed (c : Calls.Call) : List Calls.Call :=
  let bump : Request → List Request
    | .info => []
    | .read a => [.read (a + 1)]
    | .write a v => [.write (a + 1) v, .write a (v + 1)]
    | .emit keys data => [.emit (keys ++ [0]) data, .emit keys (data.map (· + 1)), .emit data keys]
    | .other .. => []
  let ends : List Calls.Ending := match c.ending with
    | .returned data => [.returned (data ++ [0]), .panicked data]
    | .panicked data => [.panicked (data ++ [0]), .returned data]
    | .outOfGas => []
  (c.exchanges.zipIdx.flatMap fun (e, i) =>
    { c with exchanges := c.exchanges.eraseIdx i } ::
      (bump e.request).map fun request => { c with exchanges := c.exchanges.set i { e with request } }) ++
    ends.map fun ending => { c with ending }

private def compare (path : String) : IO Unit := do
  let file ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let hashes ← IO.ofExcept (do list (list word) (← file.getObjVal? "pedersen"))
  -- A pair that is not in the table gets a value that is no word, so that no request can match it.
  let H : Hashes := ⟨fun a b => ((hashes.find? fun row => row.take 2 == [a, b]).bind (·[2]?)).getD (2 ^ 252)⟩
  for row in ← IO.ofExcept (do (← file.getObjVal? "calls").getArr?) do
    let (name, c) ← IO.ofExcept (do return (← (← row.getObjVal? "name").getStr?, ← call row))
    let some p := points.find? (·.name == name) | throw (IO.userError s!"no summary of {name}")
    let admits (c : Calls.Call) := (p.summary H c.calldata).admits c.exchanges c.ending
    let others := changed c
    IO.println (Json.mkObj [("admitted", admits c), ("changed", others.length),
      ("changed_admitted", (others.filter admits).length)]).compress

def main : List String → IO UInt32
  | "premises" :: dirs => do
    for dir in dirs do IO.println (← judge dir).compress
    return 0
  | ["calls", path] => do
    compare path
    return 0
  | _ => do
    IO.eprintln "usage: check_openzeppelin.lean premises EVIDENCE... | calls FILE"
    return 2
