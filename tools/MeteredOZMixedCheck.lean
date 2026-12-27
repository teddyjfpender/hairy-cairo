import MeteredOZMixedPrefix
import MeteredOZWideClient

/-! Execute a mixed history twice. Compare each constructed frame with
ordinary testing-host execution at the actual preceding world. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered Lean
open MeteredOZ.Pay (Actors)
open MeteredOZ.Spend
open MeteredOZ.Mixed
open MeteredHistory (Action)

namespace ClassRun
open private call from contract_vm
namespace MixedCheck

private def b := 2^128

private def amount (n : Nat) : Check Amount := do
  if h : n < 2^256 then
    return ⟨⟨n % b,Nat.mod_lt _ (by decide)⟩,⟨n/b,(Nat.div_lt_iff_lt_mul (by decide : 0 < b)).mpr h⟩⟩
  throw "amount exceeds u256"

private def schedule : Check (List Call) := do
  let grant (n : Nat) (gas : Nat := 76440) : Check Call := do return .approve (← amount n) gas
  let pay (n : Nat) (delegated : Bool := true) : Check Call := do return .pay ⟨delegated,← amount n⟩
  [grant 15, pay 10, grant 1 76439, pay 5, grant 1, pay 2,
   grant (2^256-1) (2^63), pay 2, pay 1 false, grant (b-1), pay 1,
   grant (b+1), pay b, grant 0 75440, pay 1, pay 1, pay 0].mapM id

private def state (a : Actors) : World :=
  setPair (setPair (setPair ⟨[],[([9],[11])]⟩ a.source (2*b+100)) a.sink (b-1)) a.authority 7

private def ordinary (p : Program) (j : Json) (key : String) (req : Request) : Check Evidence := do
  let d ← j.getObjVal? key
  let raw := Json.mkObj [
    ("kind",← d.getObjVal? "kind"),("selector",← d.getObjVal? "selector"),
    ("offset",← d.getObjVal? "offset"),("builtins",← d.getObjVal? "builtins"),
    ("gas",toJson req.budget),("step_limit",toJson req.stepLimit),("caller",toJson req.ctx.caller),
    ("address",toJson req.ctx.address),("calldata",toJson (req.args.map fun x => toString x.val))]
  let (_,_,_,_,_,ev) ← call p ⟨req.before.cells,req.before.events⟩ raw
  return ev

private def compare (p : Program) (j : Json) (a : Actors) (s : World)
    (c : Call) (r : Action) : Check Json := do
  let (key,name,n) := match c with
    | .approve x _ => ("approval","approve",x.value)
    | .pay o => if o.delegated then ("spend","transfer_from",o.amount.value)
                else ("send","transfer",o.amount.value)
  let fresh ← ordinary p j key (r.input.request p.cls a.token.val s)
  let y := r.result
  unless decide (fresh.result = y) && fresh.witness.fixture.successors == r.witness.fixture.successors do
    throw s!"receipt or register trace differs on {name} {n}"
  if y.outcome.panic && y.after != s then throw "panic did not preserve the whole prior world"
  let failed := y.ops.filter fun op => match op with | .eventFailure .. => true | _ => false
  return Json.mkObj [("method",toJson name),("amount",toJson (toString n)),
    ("budget",toJson (toString r.input.budget)),("committed",toJson (committed r)),
    ("words",toJson (y.outcome.words.map toString)),("steps",toJson y.steps),
    ("remaining",toJson (toString y.remaining)),("attempted_writes",toJson (y.ops.filterMap Op.key).length),
    ("attempted_events",toJson ((y.ops.filterMap Op.publication).length + failed.length)),
    ("events_after",toJson y.after.events.length),
    ("balance_after",toJson (toString (amountAt y.after a.source))),
    ("recipient_after",toJson (toString (amountAt y.after a.sink))),
    ("grant_after",toJson (toString (amountAt y.after a.authority)))]

private def controls (p : Program) (a : Actors) (s : World) (cs : List Call)
    (rs : List Action) : Check (List String) := do
  let some approvedRow := rs[0]? | throw "missing approvedRow"
  let some paidRow := rs[1]? | throw "missing paidRow"
  let some late := rs[2]? | throw "missing late"
  let some last := rs[3]? | throw "missing last"
  let some cut := rs[4]? | throw "missing cut"
  let some deniedRow := rs[5]? | throw "missing deniedRow"
  let rest := rs.drop 6
  let ok := MeteredHistory.one p.cls p.table a.token.val
  if ok approvedRow.result.after {paidRow with input := {paidRow.input with caller := 0}} then
    throw "accepted wrong delegated caller"
  if ok paidRow.result.after {late with input := {late.input with budget := 76440}} then
    throw "accepted changed approval budget"
  let some staged := Metered.replay paidRow.result.after late.result.ops
    | throw "late approval journal failed to replay"
  if amountAt staged a.authority != 1 || amountAt late.result.after a.authority != 5 ||
      ok paidRow.result.after {late with result := {late.result with after := staged}} then
    throw "accepted or missed publication of the provisional grant"
  if ok staged last then throw "spent from a stale prestate"
  if ok cut.result.after {deniedRow with result := {deniedRow.result with
      outcome := {deniedRow.result.outcome with panic := false}}} then
    throw "accepted denied debit as success"
  if (MeteredHistory.run p.cls p.table a.token.val s
      (approvedRow :: paidRow :: late :: cut :: last :: deniedRow :: rest)).isSome then
    throw "accepted reordered cut and debit"
  let bits := rs.map committed
  if (fold (observe a s) cs (bits.set 5 true)).isSome ||
      (fold (observe a s) cs (bits.drop 1)).isSome then throw "accepted impossible public fold"
  let x ← amount 1
  if supported (.approve x 75439) || supported (.approve x (2^63+1)) then
    throw "outside approval construction domain"
  return ["wrong_caller","changed_budget","tentative_grant","stale_debit","false_success",
    "reordered_cut","impossible_fold","missing_status","under_budget","over_budget"]

private def check (p : Program) (j : Json) (a : Actors) : Check Json := do
  let bank ← Pilot256.collect p a MeteredOZ.Wide.branches
  unless certified p.table p.cls a bank do throw "unsupported approval or full-width payment plan"
  let s := state a
  let cs ← schedule
  unless cs.all supported do throw "test call outside supported profile"
  let rows := generate p.cls a bank s cs
  let some t := MeteredHistory.run p.cls p.table a.token.val s rows
    | throw "mixed history failed admission"
  let bits := rows.map committed
  unless bits == forecast (observe a s) cs &&
      decide (fold (observe a s) cs bits = some (observe a t)) do throw "bad accounting"
  let mut edges := #[]
  let mut prior := s
  for c in cs, r in rows do
    edges := edges.push (← compare p j a prior c r)
    prior := r.result.after
  return Json.mkObj [("certified",toJson true),("branch_count",toJson bank.length),
    ("token",toJson (toString a.token.val)),("payer",toJson (toString a.payer.val)),
    ("recipient",toJson (toString a.recipient.val)),("spender",toJson (toString a.spender.val)),
    ("slots",toJson ([a.source,a.sink,a.authority].map toString)),
    ("payment_budget",toJson 1000000),("minimum_step_limit",toJson 1024),
    ("approval_min",toJson 75440),("approval_max",toJson (toString (2^63))),
    ("approval_threshold",toJson 76440),("edges",toJson edges),
    ("controls",toJson (← controls p a s cs rows))]

#eval Pilot256.run check
end MixedCheck
end ClassRun
