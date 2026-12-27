import MeteredOZPay
import contract_vm

/-! Propose reusable paths with the ordinary class runner, then validate
them symbolically. Compare independently generated witnesses for a
different set of values, including limb edges and overlapping refusals. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered Lean HairyCairoSpec.Host
open MeteredOZ.Spend MeteredOZ.Pay

namespace ClassRun
open private program call from contract_vm

private def account (n : Nat) : Check Account :=
  if h : n < 2^251 then pure ⟨n,h⟩ else throw "expected u251 address"

private def addresses (j : Json) : Check Actors := do
  let read (key : String) : Check Account := do account (← j.getObjValAs? Nat key)
  let a := Actors.make (← read "token") (← read "payer") (← read "recipient") (← read "spender")
  unless a.separate do throw "zero actor or overlapping payer, recipient or grant coordinates"
  return a

private def runWords (p : Program) (j : Json) (a : Actors) (request : Request)
    (delegated : Bool) : Check Evidence := do
  let row ← j.getObjVal? (if delegated then "spend" else "send")
  let raw := Json.mkObj [
    ("kind",← row.getObjVal? "kind"),("selector",← row.getObjVal? "selector"),
    ("offset",← row.getObjVal? "offset"),("builtins",← row.getObjVal? "builtins"),
    ("gas",toJson request.budget),("step_limit",toJson request.stepLimit),("caller",toJson request.ctx.caller),
    ("address",toJson a.token.val),("calldata",toJson (request.args.map fun x => toString x.val))]
  let (_,_,_,_,_,ev) ← call p ⟨request.before.cells,request.before.events⟩ raw
  return ev

private def runOriginal (p : Program) (j : Json) (a : Actors) (q : Query) : Check Evidence :=
  runWords p j a (q.request a p.cls) q.delegated

private def prepare (a : Actors) (b : Branch) (payer recipient allowed amount : Nat) : Check Query := do
  let before := setPair (setPair (setPair ⟨[],[([9],[11])]⟩ a.source payer) a.sink recipient)
    a.authority allowed
  if h : amount < 2^128 then
    let q : Query := ⟨before,!b.route.direct,⟨amount,h⟩,1024⟩
    unless q.valid a && decide (q.branch a = b) do throw s!"invalid proposal for {repr b}"
    return q
  throw "amount exceeds u128"

private def seed (a : Actors) (b : Branch) : Check Query :=
  prepare a b (Pilot.owner b.route) (Pilot.dest b)
    (if b.route.finite then Pilot.allowed b else 2^256-1) Pilot.amount

private def edge (a : Actors) (b : Branch) : Check Query :=
  let z := 2^128-1
  let top := 2^256-1
  match b.route with
  | .send => if b.carry then prepare a b z z 0 z else prepare a b 0 0 top 0
  | .funds => prepare a b 0 9 0 z
  | .quota => prepare a b 0 0 (z-1) z
  | .rollback => if b.maxLow then prepare a b (z-1) 0 z z else prepare a b 3 z 9 4
  | .pay =>
    if b.maxLow then prepare a b z (if b.carry then 1 else 0) z z
    else if b.carry then prepare a b 2 (z-1) 2 2
    else prepare a b 1 (z-1) 1 1
  | .free => if b.carry then prepare a b z z top 1 else prepare a b z 0 top z
  | .unfunded => prepare a b 0 z top 1

private def collect (p : Program) (j : Json) (a : Actors) : Check MeteredOZ.Pay.Index := do
  let mut bank := []
  for b in branches do
    let ev ← runOriginal p j a (← seed a b)
    let plan := Pilot.propose a b ev.witness.fixture
    bank := (b,sketch plan) :: bank
  unless certified p.table p.cls a bank do
    for b in branches do
      let plan := pick a bank b
      unless plan.checked p.cls do throw s!"symbolic certificate failed for {repr b}"
    throw "unsupported spending image, table or actor coordinates"
  return bank

private def mutations (p : Program) (a : Actors) (q : Query) (ev : Evidence) : Check Unit := do
  let req := ev.request
  let check (request : Request) (r : Receipt) := MeteredABI.accepts p.table request ev.entry r ev.witness
  let r := ev.result
  if check req {r with remaining := r.remaining+1} ||
      check req {r with outcome := {r.outcome with panic := !r.outcome.panic}} ||
      check {req with stepLimit := r.steps-1} r then throw "changed gas, status or trace limit accepted"
  let bad := {req with args := req.args.set! (req.args.size-1) (Felt.ofNat 1)}
  if check bad r || check {req with ctx := {req.ctx with caller := 0}} r then
    throw "changed high amount or caller accepted"
  if q.delegated then
    let stale := setPair q.before a.authority 0
    if check {req with before := stale} r then throw "stale grant accepted"
  if q.route a == .rollback then
    let some attempted := Metered.replay q.before r.ops | throw "tentative journal does not replay"
    unless r.ops.filterMap Op.key == [a.authority,a.authority+1] &&
        attempted.events.length == q.before.events.length+1 && r.after == q.before do
      throw "expected provisional approval followed by complete rollback"
    if check req {r with after := attempted} then throw "published a failed transfer"

private def exercise (p : Program) (j : Json) (a : Actors) (bank : MeteredOZ.Pay.Index) (b : Branch) :
    Check Json := do
  let q ← edge a b
  let ev := build p.cls a bank q
  let r := ev.result
  let req := q.request a p.cls
  unless MeteredABI.accepts p.table req (q.command a).entry r ev.witness &&
      Metered.check req (q.command a).entry r ev.witness do
    throw s!"constructed call failed on {repr b}"
  let ordinary ← runOriginal p j a q
  unless decide (ordinary.result = r) &&
      ordinary.witness.fixture.successors == ev.witness.fixture.successors do
    throw s!"ordinary receipt or successor trace differs on {repr b}"
  let result := (q.command a).decision q.before req.ctx.caller
  unless r.outcome.panic == b.route.panic && r.outcome.words == [b.route.answer] &&
      (if b.route.panic then result.isNone && r.after == q.before else result == some r.after) do
    throw s!"settlement mismatch on {repr b}"
  if !b.carry && !b.maxLow then mutations p a q ev
  let stale := setPair q.before a.source (2^128)
  let tooLarge := setPair q.before a.authority (2^128)
  if ({q with before := stale}).valid a || ({q with limit := 1023}).valid a ||
      (q.delegated && ({q with before := tooLarge}).valid a) then
    throw "invalid balance, finite authority or step limit entered the supported domain"
  return Json.mkObj [("entry",toJson (if q.delegated then "transfer_from" else "transfer")),
    ("balance",toJson (toString (amountAt q.before a.source))),
    ("recipient_balance",toJson (toString (amountAt q.before a.sink))),
    ("grant",toJson (toString (amountAt q.before a.authority))),
    ("amount",toJson (toString q.amount.val)),
    ("unlimited",toJson (!b.route.direct && !b.route.finite)),("carry",toJson b.carry),
    ("maximum_finite",toJson b.maxLow),("panic",toJson r.outcome.panic),
    ("words",toJson (r.outcome.words.map toString)),("remaining",toJson r.remaining),
    ("steps",toJson r.steps),("attempted_writes",toJson (r.ops.filterMap Op.key).length),
    ("attempted_events",toJson (r.ops.filterMap Op.publication).length)]

/-- Wider inputs are real release regressions under the spending law.
They are deliberately outside the constructive u128 family. -/
private def above (p : Program) (j : Json) (a : Actors) : Check Json := do
  let n := 2^128
  let amount : Amount := ⟨⟨0,by decide⟩,⟨1,by decide⟩⟩
  let payment := MeteredOZ.Spend.Command.transferFrom a.payer a.recipient amount
  let mut results := #[]
  for (payer,available,route) in [(n,n,Route.pay),(n,n-1,.quota),(n-1,n,.rollback)] do
    let s := setPair (setPair ⟨[],[]⟩ a.source payer) a.authority available
    let low : Query := ⟨s,true,⟨0,by decide⟩,1024⟩
    if low.valid a || (prepare a ⟨.pay,false,false⟩ 1 1 1 n).isOk then
      throw "admitted a wide balance, grant or amount"
    let req := {low.request a p.cls with args := payment.args}
    let ev ← runWords p j a req true
    let r := ev.result
    unless MeteredABI.accepts p.table req payment.entry r ev.witness &&
        r.outcome.panic == route.panic && r.outcome.words == [route.answer] &&
        payment.decision s a.spender.val == (if route.panic then none else some r.after) &&
        (if route.panic then r.after == s else amountAt r.after a.source == 0 &&
          amountAt r.after a.sink == n && amountAt r.after a.authority == 0) do
      throw "wrong wide receipt"
    results := results.push <| Json.mkObj [("balance",toJson (toString payer)),
      ("grant",toJson (toString available)),("amount",toJson (toString n)),
      ("panic",toJson r.outcome.panic),("words",toJson (r.outcome.words.map toString))]
  return Json.arr results

private def evaluate (j : Json) : Check Json := do
  let p ← program j
  let a ← addresses j
  let bank ← collect p j a
  let damaged := pick a bank ⟨.pay,false,false⟩
  if ({damaged with rows := damaged.rows.drop 1}).cpu p.cls then throw "skipped CPU instruction"
  let mutated := (damaged.cols 2).set! 0 (MeteredOZ.Pay.k (2^128))
  let bad := {damaged with cols := fun s => if s == 2 then mutated else damaged.cols s}
  if bad.rangeCheck p.cls then throw "out-of-range marker"
  let cases ← branches.mapM (exercise p j a bank)
  return Json.mkObj [("certified",toJson true),("branches",toJson cases),
    ("outside_progress_domain",← above p j a),
    ("token",toJson (toString a.token.val)),("payer",toJson (toString a.payer.val)),
    ("recipient",toJson (toString a.recipient.val)),("spender",toJson (toString a.spender.val)),
    ("slots",toJson ([a.source,a.sink,a.authority].map toString))]

private def runPayments : IO Unit := do
  let some plan ← IO.getEnv "HC_OZ_PAY_PLAN" | throw <| IO.userError "expected a plan"
  let text ← IO.FS.readFile plan
  let result ← IO.ofExcept <| Json.parse text >>= evaluate
  IO.println result.compress

#eval runPayments
end ClassRun
