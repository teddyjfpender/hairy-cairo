import MeteredOZSpendHistory
import contract_vm

/-! Exercise the theorem premises on the actual metered runner. The proofs
do not depend on this producer or its private assignments. The input is
the internal plan assembled by test_metered_oz_spend.py. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered Lean HairyCairoSpec.Host
open MeteredOZ.Spend

namespace ClassRun
open private program call from contract_vm

-- Failure carries the requested value on a write, including zero.
example : attemptedWrites [.storageFailure 0 7 none] = 0 ∧
    attemptedWrites [.storageFailure 0 7 (some 0)] = 1 ∧
    attemptedEvents [.eventFailure 0 [] []] = 1 := by decide +kernel

private def natWord (w : String) : Check Nat := do
  let some n := w.toNat? | throw "expected a decimal word"
  unless toString n == w do throw "noncanonical decimal word"
  return n

private def bounded (n lim : Nat) : Check (Fin lim) := do
  if h : n < lim then return ⟨n,h⟩
  throw "word exceeds its ABI width"

private def command (j : Json) : Check MeteredOZ.Spend.Command := do
  let name ← j.getObjValAs? String "name"
  let args ← (← j.getObjValAs? (List String) "calldata").mapM natWord
  let account (a : Nat) := bounded a (2^251)
  let amount (l h : Nat) : Check Amount := do return ⟨← bounded l limb,← bounded h limb⟩
  match name,args with
  | "transfer",[b,l,h] => return .transfer (← account b) (← amount l h)
  | "approve",[b,l,h] => return .approve (← account b) (← amount l h)
  | "transfer_from",[a,b,l,h] => return .transferFrom (← account a) (← account b) (← amount l h)
  | _,_ => throw "unsupported spending calldata"

private def seed (x : Json) : Check Cells := do
  let [key,value] := (← x.getArr?).toList | throw "expected key and value"
  let v ← natWord (← value.getStr?)
  if let .str raw := key then
    return [(← natWord raw,v)]
  let k ← match ← fromJson? (α := List String) key with
    | ["balance",a] => pure (balance (← natWord a))
    | ["allowance",a,b] => pure (grant (← natWord a) (← natWord b))
    | ["supply"] => pure supplyKey
    | _ => throw "unsupported key path"
  return (setPair ⟨[],[]⟩ k v).cells

private def prior (j : Json) : Check World := do
  let cells ← (← j.getObjValAs? (List Json) "cells").mapM seed
  let events ← (← j.getObjValAs? (List (List String × List String)) "events").mapM
    fun (a,b) => do pure (← a.mapM natWord,← b.mapM natWord)
  return ⟨cells.flatten,events⟩

private def state (s : World) : Json := Json.mkObj [
  ("cells", toJson (s.cells.map fun (k,v) => (toString k,toString v))),
  ("events", toJson (s.events.map fun (k,v) => (k.map toString,v.map toString)))]

private def receiptControls (a : Evidence) : Check Unit := do
  let q := a.request
  let r := a.result
  let w := a.witness
  if let some key := r.ops.findSome? (fun op => match op with
      | .read _ key _ => some key | _ => none) then
    let old := q.before.get key
    let bad := {q.before with cells := (key,old+1)::q.before.cells}
    unless (Metered.replay bad r.ops).isNone do throw "stale read was masked"
    if frame {q with before := bad} a.entry r w then throw "accepted a stale allowance or balance"
  if r.outcome.panic then
    let some pending := Metered.replay q.before r.ops | throw "panic lacks tentative replay"
    unless r.after == q.before do throw "panic committed"
    if pending != r.after && frame q a.entry {r with after := pending} w then
      throw "accepted tentative effects on failure"
  else if frame q a.entry {r with outcome := ⟨false,[0]⟩} w then
    throw "accepted a false return"
  if let some x := q.args[0]? then
    let altered := {q with args := q.args.set! 0 (x+1)}
    if frame altered a.entry r w then throw "accepted different calldata"
  let rc : Address := ⟨2,0⟩
  unless w.fixture.memory.any (·.address == rc) do throw "missing first range check"
  let badMemory := w.fixture.memory.map fun b =>
    if b.address == rc then {b with value := word limb} else b
  if frame q a.entry r {w with fixture := {w.fixture with memory := badMemory}} then
    throw "accepted out-of-range first check"
  let changed := {q.cls with code := q.cls.code.set! 0 (q.cls.code[0]!+1)}
  if frame {q with cls := changed} a.entry r w then throw "accepted changed image"

private def exampleRun (p : Program) (j : Json) : Check Json := do
  let initial ← prior j
  let owner ← j.getObjValAs? Nat "address"
  let calls ← j.getObjValAs? (List Json) "calls"
  let mut s := initial
  let mut reports := #[]
  let mut actions := #[]
  let mut rows := #[]
  for q in calls do
    let c ← command q
    let caller ← q.getObjValAs? Nat "caller"
    let (next,_,_,_,_,ev) ← (call p ⟨s.cells,s.events⟩ q).mapError fun e =>
      s!"call {rows.size} failed to produce a checked execution: {e}"
    let r := ev.result
    unless owner == ev.request.ctx.address && caller == ev.request.ctx.caller &&
        decide (c.entry = ev.entry) && c.args == ev.request.args do
      throw "public dispatch or ABI changed"
    if (← q.getObjValAs? Bool "controls") then receiptControls ev
    let report : Report := ⟨caller,c,r.outcome.panic⟩
    let decision := c.decision s caller
    unless report.next s == some r.after && (r.outcome.panic || r.outcome.words == [1]) do
      throw "wrong storage, event sequence or result"
    unless decide (r.after = (⟨next.cells,next.events⟩ : World)) do throw "wrong poststate"
    let keys := c.keys caller
    rows := rows.push <| Json.mkObj [
      ("controls",← q.getObjVal? "controls"),("entry",← q.getObjVal? "name"),("panic",toJson r.outcome.panic),
      ("words",toJson (r.outcome.words.map toString)),("economic_checks",toJson decision.isSome),
      ("steps",toJson r.steps),("remaining",toJson (toString r.remaining)),
      ("attempted_writes",toJson (attemptedWrites r.ops)),
      ("attempted_events",toJson (attemptedEvents r.ops)),
      ("committed_events",toJson (r.after.events.length - s.events.length)),
      ("supply_disjoint",toJson (decide (supplyKey ∉ keys ∧ supplyKey+1 ∉ keys)))]
    s := r.after
    reports := reports.push report
    actions := actions.push (MeteredHistory.fromEvidence ev)
  unless MeteredHistory.run p.cls p.table owner initial actions.toList == some s &&
      settleReports initial reports.toList == some s do throw "whole history disagrees"
  return Json.mkObj [("rows",.arr rows),("before",state initial),("after",state s)]

private def checkTarget (j : Json) : Check Json := do
  let p ← program j
  unless target p.table p.cls do throw "unsupported spending instructions"
  if (← j.getObjValAs? Bool "controls") then
    for e in [sendEntry,approveEntry,spendEntry] do
      let bad := {p.cls with code := p.cls.code.set! e.offset 0}
      if target p.table bad then throw s!"accepted damaged entry at PC {e.offset}"
    if target p.table.reverse p.cls then throw "accepted reordered dispatch"
  let examples ← (← j.getObjValAs? (List Json) "examples").mapM (exampleRun p)
  return Json.mkObj [("words",toJson p.cls.code.size),("entries",toJson p.cls.entries.length),
    ("sites",toJson p.cls.sites.length),("examples",toJson examples)]

private def spendCheck : IO Unit := do
  let some plan ← IO.getEnv "HC_OZ_SPEND_PLAN" | throw <| IO.userError "expected a plan"
  let text ← IO.FS.readFile plan
  let result ← IO.ofExcept <| Json.parse text >>= checkTarget
  IO.println result.compress

#eval spendCheck
end ClassRun
