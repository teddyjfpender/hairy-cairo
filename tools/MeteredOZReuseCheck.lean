import MeteredOZReuseHistory
import contract_vm

/-! Reissue real checked frames on changed state and attempt stale inputs.
Input is the private compiler plan of test_metered_oz_reuse.py. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered Lean HairyCairoSpec.Host
open MeteredOZ.Spend MeteredOZ.Reuse MeteredHistory

namespace ClassRun
open private program call from contract_vm

private def unchanged (s t : World) (ks : List Nat) :=
  ks.all fun k => s.get k == t.get k

private def reuseOne (p : Program) (a : Evidence) (s : World) (expected : Bool) : Check Unit := do
  let original := a.request
  let r := a.result
  let bound := reads r.ops
  unless unchanged original.before s bound == expected do throw "single-call footprint"
  let accepted := match Metered.close s r.ops r.outcome with
    | some t => MeteredABI.accepts p.table {original with before := s} a.entry {r with after := t} a.witness
    | none => false
  unless accepted == expected do throw "single-call witness reuse"

private def evaluate (j : Json) : Check Json := do
  let p ← program j
  unless target p.table p.cls do throw "unsupported spending instructions"
  let initial := setPair (setPair ⟨[],[]⟩ (balance 11) 10) (grant 11 33) 88
  let mut s := initial
  let mut actions := #[]
  let calls ← j.getObjValAs? (List Json) "examples"
  for q in calls do
    let i := actions.size
    let (_,_,_,_,_,e) ← (call p ⟨s.cells,s.events⟩ q).mapError fun why =>
      s!"call {i} failed to produce a checked execution: {why}"
    unless e.request.ctx.address == 77 do throw "wrong token"
    unless e.result.outcome.panic == (i == 2 || i == 5) do throw "wrong status"
    if i == 0 then
      unless (reads e.result.ops).isEmpty do throw "approval read a balance"
      reuseOne p e ⟨[],[([77],[9])]⟩ true
    if i == 1 then
      reuseOne p e (setPair s (balance 11) 9) false
      reuseOne p e (setPair s (balance 22) 4) false
      reuseOne p e (setPair s (grant 11 33) 8) false
      reuseOne p e (setPair s (balance 33) 999) true
    if i == 2 then
      -- This early panic has read the grant, but has not yet read the payer.
      reuseOne p e (setPair s (balance 11) 0) true
      reuseOne p e (setPair s (grant 11 33) 3) false
    if i == 3 then
      reuseOne p e (setPair s (grant 11 33) 0) true
      reuseOne p e (setPair s (balance 11) 0) false
    if i == 5 then
      unless (e.result.ops.filterMap Op.key).length == 2 &&
          (e.result.ops.filterMap Op.publication).length == 1 &&
          e.result.after == s do throw "late failure lost provisional effects"
      reuseOne p e (setPair s (balance 11) 11) false
    s := e.result.after
    actions := actions.push (fromEvidence e)
  let xs := actions.toList
  unless xs.length == 7 && MeteredHistory.run p.cls p.table 77 initial xs == some s do
    throw "original history"
  let keys := needed xs
  let replacement := setPair (setPair {initial with events := [([1],[2])]} (balance 33) 777)
    (grant 11 33) 0
  unless unchanged initial replacement keys do throw "previous grant should be masked"
  let some (ys,t) := issue replacement xs | throw "reissue failed"
  unless MeteredHistory.run p.cls p.table 77 replacement ys == some t do throw "reissued history"
  unless amountAt t (balance 11) == 0 && amountAt t (balance 22) == 10 &&
      amountAt t (balance 33) == 777 && amountAt t (grant 11 33) == 94 &&
      t.events == ([1],[2]) :: s.events do throw "incorrect replay poststate"
  for stale in [setPair replacement (balance 11) 9,setPair replacement (balance 22) 42] do
    if unchanged initial stale keys || (issue stale xs).isSome then throw "stale history"
  return Json.mkObj [("calls",toJson xs.length),("needed",toJson ((keys.eraseDups).map toString)),
    ("accepted",toJson true),("committed_events",toJson s.events.length)]

private def runReuse : IO Unit := do
  let some plan ← IO.getEnv "HC_OZ_REUSE_PLAN" | throw <| IO.userError "expected a plan"
  let text ← IO.FS.readFile plan
  let result ← IO.ofExcept <| Json.parse text >>= evaluate
  IO.println result.compress

#eval runReuse
end ClassRun
