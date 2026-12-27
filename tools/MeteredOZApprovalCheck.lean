import MeteredOZApproval
import contract_vm

/-! Apply the same static certificate to different amounts, budgets
and worlds. Re-run each approval through the hint producer and compare
all receipt fields plus the segmented CPU trajectory. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered Lean HairyCairoSpec.Host
open MeteredOZ.Spend MeteredOZ.Approval

namespace ClassRun
open private program call from contract_vm

private def account (n : Nat) : Check Account :=
  if h : n < 2^251 then pure ⟨n,h⟩ else throw "address outside u251"

private def proposal (a : Actors) (q : Query) (row : Json) : Check Json := do
  let args := [a.spender.val,q.amount.lo.val,q.amount.hi.val]
  return Json.mkObj [
    ("kind",← row.getObjVal? "kind"),("selector",← row.getObjVal? "selector"),
    ("offset",← row.getObjVal? "offset"),("builtins",← row.getObjVal? "builtins"),
    ("gas",toJson q.budget),("step_limit",toJson q.limit),("caller",toJson a.payer.val),
    ("address",toJson q.address.val),("calldata",toJson (args.map toString))]

private def testOne (p : Program) (a : Actors) (q : Query) (row : Json) : Check World := do
  unless q.valid do throw "query outside the supported funding or state interval"
  let ev := build p.cls a q
  let request := q.request a p.cls
  let check (req : Request) (r : Receipt) := MeteredABI.accepts p.table req approveEntry r ev.witness
  let r := ev.result
  unless check request r && Metered.check request approveEntry r ev.witness do
    throw "constructed witness rejected by the metered VM"
  let (_,_,_,_,_,independent) ← call p ⟨q.before.cells,q.before.events⟩ (← proposal a q row)
  unless decide (independent.result = r) &&
      independent.witness.fixture.successors == ev.witness.fixture.successors do
    throw "different proposal receipt or register trajectory"
  unless r.outcome.panic == q.late && r.outcome.words == [if q.late then ascii "Syscall out of gas" else 1] &&
      r.after == q.after a && r.remaining == q.budget - (if q.late then 75440 else 76430) &&
      r.steps == (q.plan a).steps do throw "unexpected result"
  let extra := {r.after with cells := (1,0) :: r.after.cells}
  if check request {r with after := extra} || check request {r with remaining := r.remaining+1} ||
      check request {r with outcome := {r.outcome with panic := !r.outcome.panic}} then
    throw "changed world, gas or result accepted"
  let args := request.args
  for i in [:args.size] do
    let changed := args.set! i (Felt.ofNat (args[i]!.val+1))
    if check {request with args := changed} r then throw s!"changed public argument {i} accepted"
  if check {request with ctx := {request.ctx with caller := 0}} r ||
      check {request with ctx := {request.ctx with address := 0}} r then
    throw "changed caller or token accepted"
  if q.late then
    let published := (q.plan a).assigned q.before (q.params a)
    if check request {r with after := published} then throw "published a failed approval"
  return r.after

private def evaluate (j : Json) : Check Json := do
  let p ← program j
  let payer ← account (← j.getObjValAs? Nat "payer")
  let spender ← account (← j.getObjValAs? Nat "spender")
  let a := Actors.make payer spender
  unless certified p.table p.cls a do throw "unsupported approval plan for this class or actor pair"
  let row ← j.getObjVal? "approval"
  let key := grant payer.val spender.val
  let token ← account 77
  let prior := setPair ⟨[],[([77],[44])]⟩ key 88
  let zero : Amount := ⟨⟨0,by decide⟩,⟨0,by decide⟩⟩
  let mixed : Amount := ⟨⟨1234567,by decide⟩,⟨777777,by decide⟩⟩
  let first : Query := ⟨prior,token,mixed,75440,158⟩
  if ({first with budget := 75439}).valid || ({first with budget := 2^63+1}).valid ||
      ({first with limit := 157}).valid || ({first with before := ⟨[(2^251,0)],[]⟩}).valid then
    throw "invalid input included in the construction domain"
  let mut s := prior
  let cases := [(75440,maximum),(76439,mixed),(76440,zero),(1000000,mixed),(2^63,maximum)]
  for (budget,amount) in cases do
    s ← testOne p a {first with budget,amount,before := s} row
  unless amountAt s key == 2^256-1 && s.events.length == 4 do throw "wrong final grant or event count"
  return Json.mkObj [("certified",toJson true),("approval_cases",toJson cases.length),
    ("payer",toJson (toString payer.val)),("spender",toJson (toString spender.val)),
    ("grant_key",toJson (toString key)),("successful_steps",toJson (Plan.mk a false).steps),
    ("failed_steps",toJson (Plan.mk a true).steps)]

private def runApproval : IO Unit := do
  let some plan ← IO.getEnv "HC_OZ_APPROVAL_PLAN" | throw <| IO.userError "expected a plan"
  let text ← IO.FS.readFile plan
  let result ← IO.ofExcept <| Json.parse text >>= evaluate
  IO.println result.compress

#eval runApproval
end ClassRun
