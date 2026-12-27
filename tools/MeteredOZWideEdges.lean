import MeteredOZWideClient

/-! Boundary values independent of the pilot amounts. Compare constructed
receipts and successor registers with ordinary execution of the release
class. Use real accepted frames to test tampering and a linked history. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered Lean
open MeteredOZ.Pay (Actors)
open MeteredOZ.Spend
open MeteredOZ.Wide

namespace ClassRun
open private call from contract_vm
namespace Pilot256

private def b := 2^128
private def max256 := 2^256-1

private def amount (n : Nat) : Check Amount := do
  if h : n < 2^256 then
    return ⟨⟨n % b,Nat.mod_lt _ (by decide)⟩,⟨n/b,(Nat.div_lt_iff_lt_mul (by decide : 0 < b)).mpr h⟩⟩
  throw "amount exceeds u256"

private def state (a : Actors) (payer recipient allowed : Nat) :=
  setPair (setPair (setPair ⟨[],[([9],[11])]⟩ a.source payer) a.sink recipient) a.authority allowed

private def ordinary (p : Program) (j : Json) (a : Actors) (q : Query) : Check Evidence := do
  let req := q.request a p.cls
  let row ← j.getObjVal? (if q.delegated then "spend" else "send")
  let raw := Json.mkObj [
    ("kind",← row.getObjVal? "kind"),("selector",← row.getObjVal? "selector"),
    ("offset",← row.getObjVal? "offset"),("builtins",← row.getObjVal? "builtins"),
    ("gas",toJson req.budget),("step_limit",toJson req.stepLimit),("caller",toJson req.ctx.caller),
    ("address",toJson a.token.val),("calldata",toJson (req.args.map fun x => toString x.val))]
  let (_,_,_,_,_,ev) ← call p ⟨req.before.cells,req.before.events⟩ raw
  return ev

private def changes (p : Program) (a : Actors) (ev : Evidence) : Check Unit := do
  let req := ev.request
  let check (request : Request) (r : Receipt) := MeteredABI.accepts p.table request ev.entry r ev.witness
  let r := ev.result
  if check req {r with remaining := r.remaining+1} ||
      check req {r with outcome := {r.outcome with panic := !r.outcome.panic}} ||
      check {req with stepLimit := r.steps-1} r then throw "changed gas, status or step limit accepted"
  let bad := {req with args := req.args.set! (req.args.size-1) (Felt.ofNat 1)}
  if check bad r || check {req with ctx := {req.ctx with caller := 0}} r then
    throw "changed amount high limb or caller accepted"
  if check {req with before := setPair req.before a.authority 0} r then throw "stale grant accepted"

private def compare (p : Program) (j : Json) (a : Actors) (memory : Store)
    (name : String) (delegated : Bool) (payer recipient allowed n : Nat) : Check Json := do
  let s := state a payer recipient allowed
  let q : Query := ⟨s,delegated,← amount n,1024⟩
  let branch := q.branch a
  let proposal ← propose p memory a branch
  unless q.valid a && proposal.ordered && proposal.checked p.cls do
    throw s!"unsupported edge {name}"
  let ev := build p.cls a [(branch,proposal.toSketch)] q
  let r := ev.result
  unless MeteredABI.accepts p.table (q.request a p.cls) (q.command a).entry r ev.witness &&
      Metered.check (q.request a p.cls) (q.command a).entry r ev.witness do
    throw s!"constructed frame failed for {name}"
  let fresh ← ordinary p j a q
  unless decide (fresh.result = r) && fresh.witness.fixture.successors == ev.witness.fixture.successors do
    throw s!"receipt or trace differs for {name}"
  let decision := (q.command a).decision s ev.request.ctx.caller
  unless (if r.outcome.panic then decision.isNone && r.after == s else decision == some r.after) do
    throw s!"settlement differs for {name}"
  if name == "two_borrows_and_carry" then changes p a ev
  if r.outcome.panic && !(r.ops.filterMap Op.key).isEmpty then
    let some staged := Metered.replay s r.ops | throw "failed journal does not replay"
    if MeteredABI.accepts p.table ev.request ev.entry {r with after := staged} ev.witness then
      throw s!"published tentative writes on {name}"
  return Json.mkObj [("name",toJson name),("delegated",toJson delegated),
    ("balance",toJson (toString payer)),("recipient_balance",toJson (toString recipient)),
    ("grant",toJson (toString allowed)),("amount",toJson (toString n)),("panic",toJson r.outcome.panic),
    ("words",toJson (r.outcome.words.map toString)),("remaining",toJson r.remaining),
    ("steps",toJson r.steps),("attempted_writes",toJson (r.ops.filterMap Op.key).length),
    ("attempted_events",toJson (r.ops.filterMap Op.publication).length),
    ("balance_after",toJson (toString (amountAt r.after a.source))),
    ("recipient_after",toJson (toString (amountAt r.after a.sink))),
    ("grant_after",toJson (toString (amountAt r.after a.authority)))]

private def schedule (p : Program) (a : Actors) : Check Json := do
  let s := state a b (b-1) b
  let o : List Order := [⟨true,← amount 1⟩,⟨true,← amount b⟩,⟨false,← amount (b-1)⟩,
    ⟨true,← amount (b-1)⟩,⟨true,← amount 0⟩]
  let mids := [s,state a (b-1) b (b-1),state a (b-1) b (b-1),state a 0 (2*b-1) (b-1),
    state a 0 (2*b-1) (b-1)]
  let bank ← collect p a ((o.zip mids).map fun (i,t) => (i.query t).branch a)
  let rows := generate p.cls a bank s o
  let some t := MeteredHistory.run p.cls p.table a.token.val s rows | throw "history rejected"
  let panics := rows.map (·.result.outcome.panic)
  unless panics == [false,true,false,true,false] && amountAt t a.source == 0 &&
      amountAt t a.sink == 2*b-1 && amountAt t a.authority == b-1 &&
      debits false o rows == b && debits true o rows == 1 do throw "history accounting"
  if (MeteredHistory.run p.cls p.table a.token.val s rows.reverse).isSome then
    throw "stale reordered history"
  return Json.mkObj [("panics",toJson panics),("paid",toJson (toString (debits false o rows))),
    ("charged",toJson (toString (debits true o rows)))]

private def cases (p : Program) (j : Json) (a : Actors) : Check Json := do
  let memory ← initialStore p
  let bad := state a 1 2 3
  let q : Query := ⟨bad,true,← amount 1,1024⟩
  if (amount (max256+1)).isOk || ({q with limit := 1023}).valid a then
    throw "unsupported amount or step limit"
  for key in [a.source,a.sink,a.authority] do
    let malformed := {bad with cells := (key+1,b) :: bad.cells}
    if ({q with before := malformed}).valid a then throw "malformed high limb"
  let test := compare p j a memory
  let edges ← [
    test "zero" false 0 0 0 0,
    test "direct_max" false max256 0 0 max256,
    test "direct_overflow" false max256 1 0 max256,
    test "high_exact" true b 0 b b,
    test "allowance_before_balance" true 0 0 (b-1) b,
    test "high_balance_short" true (b-1) 0 b b,
    test "high_overflow" true b (b*b-b) b b,
    test "last_carry_overflow" true 1 max256 1 1,
    test "two_carries_overflow" true (b+1) max256 (b+1) (b+1),
    test "unlimited_max" true max256 0 max256 max256,
    test "two_borrows_and_carry" true b (b-1) b 1,
    test "maximum_finite" true max256 0 (max256-1) max256,
    test "low_balance_short" true b 0 (b+1) (b+1),
    test "finite_low_ones" true (max256-b) b (max256-b) (max256-b),
    test "unlimited_short" true (max256-1) 0 max256 max256,
    test "delegated_zero" true 0 0 0 0].mapM id
  return Json.mkObj [("edges",toJson edges),("history",← schedule p a)]

#eval run cases
end Pilot256
end ClassRun
