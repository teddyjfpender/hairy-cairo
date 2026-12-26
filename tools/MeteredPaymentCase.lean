import MeteredPaymentProgress
import Lean.Data.Json

/-! Public numeric cases for the checked witness constructor. Validate the
same preconditions as the theorem before choosing a path. Re-run the typed
and closed VM checkers on the concrete evidence before exporting any data. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host HairyCairoSpec.Host.Payment MeteredPayment
open MeteredPayment.Progress Lean

namespace MeteredPayment.Example

structure Submitted where
  entry : String
  caller : String
  address : String
  budget : String
  step_limit : Nat
  calldata : List String
  cells : List (String × String)
  events : List (List String × List String)
  deriving FromJson

def value (s : String) : Except String Nat := do
  let some n := s.toNat? | throw "expected a field word"
  unless toString n == s && n < feltModulus do throw "noncanonical field word"
  return n

def Submitted.decode (arg : Submitted) : Except String Progress.Call := do
  let storage ← arg.cells.mapM fun (k,v) => do pure (← value k,← value v)
  let events ← arg.events.mapM fun (ks,ds) => do pure (← ks.mapM value,← ds.mapM value)
  return ⟨⟨storage,events⟩,← value arg.caller,← value arg.address,← value arg.budget,arg.step_limit⟩

private def checkInputs (c : Progress.Call) (minimum length : Nat) : Except String Unit := do
  unless c.funded minimum length do
    throw s!"requires caller, address and keys below 2^251, budget in [{minimum},2^64) and step_limit ≥ {length}"

private def buildCase (cls : Class) (c : Progress.Call) (entry : String) (args : List Nat) :
    Except String (Progress.Path × Evidence) := do
  match entry,args with
  | "constructor",[spender,payer,grant] =>
    checkInputs c 52620 73
    unless spender < 2^251 && payer < B && grant < B do
      throw "constructor requires an address below 2^251 and u128 balance and grant"
    return (.init,createPayment cls c spender payer grant)
  | "balances",[] =>
    checkInputs c 53920 70
    unless typed c.before do throw "getter requires typed Payment storage"
    return (.balances,Progress.balances cls c)
  | "transfer_from",[amount] =>
    checkInputs c 145500 176
    unless typed c.before && amount < B do
      throw "transfer requires an address below 2^251 and u128 balances, grant and amount"
    return (.select (c.read amount),pay cls c amount)
  | _,_ => throw "expected constructor(spender,payer,grant), transfer_from(amount) or balances()"

def execute (table : Table) (cls : Class) (arg : Submitted) :
    Except String (Progress.Path × Evidence) := do
  let c ← arg.decode
  let args ← arg.calldata.mapM value
  let (p,ev) ← buildCase cls c arg.entry args
  unless accepted table ev do throw "constructed payment witness rejected"
  unless ev.request.args == args.toArray.map Felt.ofNat && ev.request.ctx.caller == c.caller &&
      ev.request.ctx.address == c.address && ev.request.budget == c.budget &&
      ev.request.stepLimit == c.stepLimit && decide (ev.request.before = c.before) do
    throw "constructed request differs from submitted inputs"
  if let [amount] := args then
    let expected := decision (host c.before) c.caller amount
    unless decide (expected = if ev.result.outcome.panic then none else some (host ev.result.after)) &&
        Spending.check layout (host c.before) (host ev.result.after) c.caller amount
          (MeteredPayment.result ev.result) do
      throw "payment transfer decision differs from accepted execution"
  return (p,ev)

private def scalar (n : Nat) := toJson (toString n)

private def state (w : World) : Json :=
  Json.mkObj [
    ("cells",toJson (w.cells.map fun (k,v) => (toString k,toString v))),
    ("events",toJson (w.events.map fun (ks,ds) => (ks.map toString,ds.map toString))),
    ("payer",scalar (w.get layout.payer)),("recipient",scalar (w.get layout.recipient)),
    ("grant",scalar (w.get layout.grant)),("spender",scalar (w.get layout.spender))]

private def action : Op → Except String Json
  | .info gas who owner sel => pure <| Json.mkObj [("op",toJson "GetExecutionInfo"),
      ("gas",scalar gas),("caller",scalar who),("address",scalar owner),("selector",scalar sel)]
  | .read gas k v => pure <| Json.mkObj [("op",toJson "StorageRead"),("gas",scalar gas),
      ("key",scalar k),("value",scalar v)]
  | .write gas k v => pure <| Json.mkObj [("op",toJson "StorageWrite"),("gas",scalar gas),
      ("key",scalar k),("value",scalar v)]
  | .emit gas keys data => pure <| Json.mkObj [("op",toJson "EmitEvent"),("gas",scalar gas),
      ("keys",toJson (keys.map toString)),("data",toJson (data.map toString))]
  | _ => throw "operation outside the funded payment profile"

private def reason : Progress.Path → Json
  | .wrong => toJson "wrong spender"
  | .allowance => toJson "allowance"
  | .funds => toJson "u128_sub Overflow"
  | .overflow => toJson "u128_add Overflow"
  | _ => .null

def report (table : Table) (cls : Class) (arg : Submitted) : Except String Json := do
  let (p,ev) ← execute table cls arg
  let q := ev.request
  let r := ev.result
  let some tentative := replay q.before r.ops | throw "rejected journal replay"
  let calls ← r.ops.mapM action
  return Json.mkObj [
    ("entry",toJson arg.entry),("selector",scalar ev.entry.selector),("offset",toJson ev.entry.offset),
    ("caller",scalar q.ctx.caller),("address",scalar q.ctx.address),
    ("calldata",toJson (q.args.toList.map (toString ·.val))),
    ("outcome",toJson (if r.outcome.panic then "panic" else "success")),
    ("reason",reason p),("return_words",toJson (r.outcome.words.map toString)),
    ("step_limit",toJson q.stepLimit),("steps",toJson r.steps),("range_check",toJson r.used),
    ("budget",scalar q.budget),("remaining",scalar r.remaining),("spent",scalar (q.budget-r.remaining)),
    ("memory_cells",toJson ev.witness.fixture.memory.size),
    ("before",state q.before),("attempted",toJson calls),("tentative",state tentative),
    ("rolled_back",toJson r.outcome.panic),("after",state r.after),
    ("typed_frame_accepted",toJson true),("closed_frame_accepted",toJson true)]

private def payment (who spender payer grant recipient amount : Nat) : Submitted :=
  ⟨"transfer_from",toString who,"77","145500",176,[toString amount],
    [(toString layout.payer,toString payer),(toString layout.grant,toString grant),
     (toString layout.spender,toString spender),(toString layout.recipient,toString recipient),
     (toString layout.grant,"123456789")],[([toString layout.topic],[toString amount])]⟩

/-- Constructor, balances query, both extrema of a successful transfer and all four errors.
Include a duplicate old grant, an existing identical event, oppositely
ordered addresses and the lowest supported gas and step bounds. -/
def controls (table : Table) (cls : Class) : Except String Nat := do
  let M := B-1
  let A := 2^251-1
  let init : Submitted := ⟨"constructor","0","0","52620",73,[toString A,toString M,toString M],[],[]⟩
  let late := payment 4 4 10 3 0 4
  let full := payment A A M M 0 M
  let query := {full with entry := "balances",calldata := [],budget := "53920",step_limit := 70}
  let samples : List (Progress.Path × Submitted) :=
    [(.init,init),(.balances,query),(.success,payment 0 0 0 0 0 0),(.success,full),(.wrong,payment 0 A 5 5 0 1),
     (.wrong,payment A 0 9 9 0 2),(.funds,payment 2 2 5 7 0 6),(.overflow,payment 3 3 3 3 M 1),
     (.allowance,late)]
  for (path,input) in samples do
    let (p,ev) ← execute table cls input
    unless decide (p = path) && ev.result.steps == p.steps do throw "wrong funded path"
    let corrupt := {ev.result.after with cells := (0,0)::ev.result.after.cells}
    if accepted table {ev with result := {ev.result with after := corrupt}} ||
        accepted table {ev with result := {ev.result with remaining := ev.result.remaining+1}} then
      throw "accepted a forged frame"
    if p = .balances then
      unless ev.result.outcome.words == [M,0,M] && ev.result.remaining == 1620 &&
          decide (ev.result.after = ev.request.before) do
        throw "getter did not preserve the world and return the three latest values"
    if p = .allowance then
      let some tentative := replay ev.request.before ev.result.ops | throw "missing tentative state"
      unless tentative.get layout.payer == 6 && tentative.get layout.recipient == 4 &&
          tentative.events.length == 2 && decide (ev.result.after = ev.request.before) do
        throw "late failure did not isolate tentative writes"
  let invalid := [{query with budget := "53919"},{init with budget := "52619"},{late with step_limit := 175},
    {late with caller := toString (2^251 : Nat)},{late with budget := "145499"},
    {late with cells := [(toString layout.payer,toString B)]},
    {late with calldata := [toString B]},{full with address := "01"}]
  for input in invalid do
    if (execute table cls input).isOk then throw "accepted an unsupported request"
  if Progress.target table {cls with sites := cls.sites.drop 1} ||
      Progress.target table {cls with code := cls.code.setIfInBounds 191 (Felt.ofNat 0)} then
    throw "progress proof accepted a different constructor or site projection"
  return samples.length

end MeteredPayment.Example
