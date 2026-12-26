import MeteredPaymentClass

/-! Consumer of the public interface. The driver exports the Lean image
for independent comparison, even for words the concrete test never visits. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host.Payment MeteredHistory
open Lean (Json toJson)
open MeteredPayment MeteredPayment.Progress MeteredPayment.History
open MeteredPayment.API MeteredPayment.Original

namespace PaymentClassTest

/-- Query a concrete occurrence in a checked schedule without assuming its
predecessors succeeded, or assuming the canonical producer was used. -/
theorem readback {d : Deployment} {owner reader gas limit : Nat} {a reply : Reply}
    {pre post : List Row} {final : World}
    (static : checked)
    (executed : d.check contract abi owner a
      (pre ++ (⟨reader,gas,limit,.balances⟩,reply)::post) = some final)
    (success : reply.result.outcome.panic = false) :
    let s := pre.foldl (fun _ row => row.2.result.after) d.initial
    reply.result.after = s ∧ reply.result.outcome.words =
      [s.get layout.payer,s.get layout.recipient,s.get layout.grant] := by
  have report := (verified static).audit executed
  have observation := report.calls.each.after_prefix
  exact (observation.2.2.success success).2

#print axioms readback

private def shape (xs : List MeteredABI.Shape) : Json := toJson <| xs.map fun ts =>
  ts.map fun t => Json.mkObj [("generic",toJson t.generic),("identity",toJson t.identity),
    ("children",toJson t.children)]

private def header (row : Entry × MeteredABI.Signature) : Json :=
  let e := row.1
  let name := match e.kind with
    | .constructor => "CONSTRUCTOR"
    | .external => "EXTERNAL"
    | .l1Handler => "L1_HANDLER"
  Json.mkObj [("selector",toJson (toString e.selector)),("kind",toJson name),
    ("offset",toJson e.offset),("builtins",toJson (e.ports.map (·.name.val))),
    ("signature",Json.mkObj [("parameters",shape row.2.parameters),("returns",shape row.2.returns)])]

private def projection : Json :=
  let keys := [layout.payer,layout.recipient,layout.grant,layout.spender,layout.topic]
  let sites := contract.sites.map fun s => Json.mkObj [
    ("pc",toJson s.pc),("reg",toJson (if s.fp then "FP" else "AP")),
    ("offset",toJson s.offset),("delta",toJson (toString s.delta))]
  Json.mkObj [("words",toJson (contract.code.map (fun w => toString w.val))),
    ("slots",toJson (keys.map toString)),("dispatch",toJson (abi.map header)),("sites",toJson sites)]

private def pay (who n : Nat) : Message := ⟨who,145500,176,.transferFrom n⟩

private def query (who : Nat) : Message := ⟨who,53920,70,.balances⟩

private def checkSequence (d : Deployment) (owner : Nat) (init : Reply) : Except String Unit := do
  let messages := [query 2,pay 33 3,query 3,pay 44 1,pay 33 10,pay 33 4,query 4,
    pay 33 3,pay 33 0,query 5]
  let rows := schedule contract owner d.initial messages
  unless ready messages do throw "unfunded schedule"
  let some final := d.check contract abi owner init rows | throw "whole schedule rejected"
  unless rows.map (·.2.result.outcome.panic) ==
      [false,false,false,true,true,true,false,false,false,false] &&
    rows.map (·.2.result.steps) == [70,176,70,70,105,163,70,176,176,70] &&
    rows.map (·.2.result.remaining) == [1620,10,1620,31000,78030,5000,1620,10,10,1620] &&
    rows.map (·.2.result.outcome.words) == [[9,0,6],[],[6,3,3],Path.wrong.error,
      Path.funds.error,Path.allowance.error,[6,3,3],[],[],[3,6,0]] do
    throw "incorrect tag, cost, length, panic data or balance read"
  let charged := [(33,3),(33,3),(33,0)]
  unless credited (payments rows) == charged && final.events == History.log charged &&
    final.get layout.payer == 3 && final.get layout.recipient == 6 && final.get layout.grant == 0 do
    throw "leaked debit or publication, lost duplicate or zero payment"
  let some (_,late) := rows[5]? | throw "missing allowance denial"
  unless late.result.ops.length == 8 &&
    late.result.ops.filterMap Op.publication == History.log [(33,4)] do
    throw "late denial never attempted its event"
  let forged := {late with result := {late.result with outcome := ⟨false,[]⟩}}
  if (d.check contract abi owner init (rows.set 5 (pay 33 4,forged))).isSome then
    throw "forged successful denial was accepted"
  if (d.check contract abi owner init (rows.eraseIdx 1)).isSome then
    throw "reused read on a different state"
  let some (_,third) := rows[2]? | throw "missing observation"
  let stale := {third with result := {third.result with outcome := ⟨false,[9,0,6]⟩}}
  if (d.check contract abi owner init (rows.set 2 (query 3,stale))).isSome then
    throw "accepted stale readback"

private def controls : Except String Unit := do
  let owner := 77
  let d : Deployment := ⟨9,33,9,6,52620,73⟩
  let init := d.message.propose contract owner blank
  unless init.result.steps == 73 && init.result.remaining == 0 &&
      (d.check contract abi owner init []).isSome do throw "minimal deployment failed"
  checkSequence d owner init
  let reset := d.message.propose contract owner d.initial
  unless d.message.accept contract abi owner d.initial reset do throw "invalid reset control"
  if (d.check contract abi owner init [(d.message,reset)]).isSome then
    throw "constructor admitted as a live call"
  let genuine := (pay 33 3).propose contract owner d.initial
  if (pay 44 3).accept contract abi owner d.initial genuine then throw "changed caller"
  if (pay 33 (feltModulus+3)).accept contract abi owner d.initial genuine then throw "aliased amount"
  let low := {pay 33 3 with budget := 145499}
  if low.funded then throw "unsupported transfer budget"
  let full := {d.initial with cells := (layout.recipient,B-1)::d.initial.cells}
  let overflow := (pay 33 1).propose contract owner full
  unless (pay 33 1).accept contract abi owner full overflow && overflow.result.outcome.panic &&
    overflow.result.outcome.words == Path.overflow.error && overflow.result.steps == 128 &&
    overflow.result.remaining == 11000 && decide (overflow.result.after = full) do
    throw "overflow denial failed on resumed state"

def check : IO Unit := do
  unless checked do throw (IO.userError "static check failed for original Payment")
  match controls with
  | .error why => throw (IO.userError why)
  | .ok () => IO.println projection.compress

end PaymentClassTest

def main : IO Unit := PaymentClassTest.check
