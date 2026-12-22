import HairyCairoChecker.Starknet.Witness
import HairyCairoChecker.Gas.Solve
import Lean.Data.Json

/-! Run `HairyCairoChecker.V1.Starknet.certify` and `answered` on the jobs of
`tools/check_contract_class.py`. One JSON line is printed for each job.

A job names the files of a class. With `run` it also has a finished run of one entry point. Then
`answered` must accept the memory and show the recorded calls and result. After that every cell of the
system call records is changed in turn. Such a run must be refused or show other calls. -/

open HairyCairoSpec HairyCairoSpec.EndToEnd HairyCairoSpec.Starknet
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.Starknet
open Lean (Json)

private abbrev cap : Nat := 65536

private def need (ok : Bool) (why : String) : Except String Unit := unless ok do throw why

private def nat (j : Json) : Except String Nat := do
  let some n := (← j.getStr?).toNat? | throw "expected a decimal string"
  return n

private def felt (j : Json) : Except String Felt := do
  let n ← nat j
  need (n < PRIME) "word outside the field"
  return Felt.ofNat' n

private def list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

private def key {α : Type} (f : Json → Except String α) (j : Json) (k : String) : Except String α := do
  f (← j.getObjVal? k)

private def bounded (n : Nat) (j : Json) : Except String (Fin n) := do
  let v ← nat j
  if h : v < n then return ⟨v, h⟩ else throw "number out of range"

private def point (j : Json) : Except String Point := do
  match ← j.getArr? with
  | #[s, k, e] => return (← felt s, ← k.getNat?, ← e.getNat?)
  | _ => throw "expected selector, function and offset"

/-- The files of a class. -/
private structure Files where
  sierra : V1.Sierra
  casm : Casm
  cert : Cert
  costs : Gas.Costs

private def load (j : Json) : IO Files := do
  let read := fun k => do
    IO.ofExcept (Json.parse (← IO.FS.readFile (← IO.ofExcept (j.getObjValAs? String k))))
  let cert ← IO.ofExcept (Cert.parse (← read "cert"))
  return ⟨← IO.ofExcept (V1.Sierra.parse (← read "sierra")), ← IO.ofExcept (Casm.parse (← read "casm")), cert,
    ← IO.ofExcept (Gas.Costs.parse (← read "costs") cert.upstream)⟩

/-- The frame of a run on the testing host, whose transaction is empty. -/
private def frame (j : Json) : Except String (Frame cap) := do
  let none' : Span cap := ⟨[], Nat.zero_le _⟩
  let zero : Hash := ⟨0, by decide⟩
  let tx : Tx cap := {
    block := 0, time := 0, sequencer := zero, version := 0, account := zero, maxFee := 0,
    signature := none', hash := 0, chain := 0, nonce := 0, bounds := ⟨[], Nat.zero_le _⟩, tip := 0,
    paymaster := none', nonceMode := 0, feeMode := 0, deployment := none', facts := none' }
  let data ← key (list felt) j "calldata"
  let kind := if (← j.getObjValAs? String "kind") == "constructor" then .constructor else .external
  if h : data.length ≤ cap then
    return ⟨tx, kind, zero, ← key (bounded _) j "caller", ← key (bounded _) j "address", 0, ⟨data, h⟩,
      ← key (bounded _) j "gas"⟩
  else throw "calldata too long"

/-- One recorded call, in the words of the host. -/
private def call (j : Json) : Except String (Event Request Reply) := do
  match (← j.getArr?).toList with
  | [s, g, args, after, flag, data] =>
    let answer ← match ← flag.getStr? with
      | "done" => pure (.done (← list (list felt) data))
      | "failed" => pure (.failed (← list felt data))
      | _ => throw "unknown reply"
    return ⟨⟨text (← s.getStr?), ← nat g, ← list (list felt) args⟩, ⟨← nat after, answer⟩⟩
  | _ => throw "bad call"

/-- Find where the loader put the code and the frame. `accepted` checks the guess. -/
private def seat (casm : Casm) (i : Frame cap) (cells : Array Felt) : Option Seat := do
  let code := casm.bytecode.map Felt.ofInt
  let base ← (List.range 200).find? fun b =>
    (List.range code.size).all fun k => cells.getD (b + k) 0 == code.getD k 0
  let at_ := fun (a : Nat) => (cells.getD a 0).val
  let fp ← (List.range (cells.size - code.size)).findSome? fun d =>
    let fp := base + code.size + d
    if 0 < at_ (fp - 1) && at_ (fp - 1) < base && at_ (fp - 6) + entryCost == i.gas.val &&
      at_ (fp - 3) == at_ (fp - 4) + i.calldata.val.length then some fp else none
  return ⟨⟨base, fp, at_ (fp - 1), at_ (fp - 2)⟩, ⟨[], 0, 0⟩⟩

private def tamper (go : Array Felt → Except String (Trace Request Reply × Outcome)) (cells : Array Felt)
    (system : Felt) (shown : Trace Request Reply × Outcome) : Except String (Nat × Nat) := do
  let mut p := system
  for _ in shown.1 do
    let some (_, q) := recordAt (solid cells) p | throw "no record"
    p := q
  let mut (refused, other) := (0, 0)
  for d in List.range (p.val - system.val) do
    let a := system.val + d
    for w in [cells.getD a 0 + 1, cells.getD a 0 + 2] do
      match go (cells.set! a w) with
      | .error _ => refused := refused + 1
      | .ok x =>
        need (x.1 != shown.1) s!"cell {d} of the records is not seen"
        other := other + 1
  return (refused, other)

private def replay (f : Files) (j : Json) : Except String Json := do
  let i ← frame j
  let (k, e) := (← key Json.getNat? j "function", ← key Json.getNat? j "offset")
  -- The testing host gives selector 0 to a first frame, so the entry point is listed under 0 here.
  let (calls, make) := if i.kind matches .constructor then ([], [(0, k, e)]) else ([(0, k, e)], [])
  let ⟨_, h, _⟩ ← certify f.sierra f.casm f.cert f.costs calls make
  let cells := (← key (list fun c => if c.isNull then pure 0 else felt c) j "memory").toArray
  let some s := seat f.casm i cells | throw "no frame in memory"
  let some fn := f.sierra.funcs[k]? | throw "no such function"
  let n := fn.params.length - 3
  let fp := s.layout.fp
  let s : Seat := ⟨s.layout, ⟨(List.range n).map fun b => cells.getD (fp - 6 - n + b) 0,
    cells.getD (fp - 5) 0, (cells.getD (fp - 4) 0).val⟩⟩
  let go := fun cells => (answered h i s cells 100000).map fun x => (x.val.1, x.val.2.1)
  let shown ← go cells
  let data ← key (list felt) j "data"
  let ending := if (← j.getObjValAs? String "ending") == "returned" then .returned data else .panicked data
  unless shown.1 == (← key (list call) j "calls") do throw "other calls"
  unless shown.2 == ⟨ending, ← key nat j "left"⟩ do throw s!"other result {repr shown.2}"
  let (refused, other) ← tamper go cells s.pointers.system shown
  return Json.mkObj [("ok", true), ("calls", shown.1.length), ("refused", refused), ("other", other)]

private def job (f : Files) (j : Json) : Except String Json := do
  match j.getObjVal? "run" with
  | .ok r => replay f r
  | .error _ =>
    let ⟨pair, _⟩ ← certify f.sierra f.casm f.cert f.costs (← key (list point) j "external")
      (← key (list point) j "constructor")
    return Json.mkObj [("ok", true), ("statements", f.sierra.stmts.size),
      ("entries", pair.target.external.length + pair.target.constructor.length)]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one path")
  let jobs ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  for j in ← IO.ofExcept jobs.getArr? do
    let line ← try
        match job (← load j) j with
        | .ok r => pure r
        | .error why => pure (Json.mkObj [("ok", false), ("reason", why)])
      catch e => pure (Json.mkObj [("ok", false), ("reason", toString e)])
    IO.println line.compress
