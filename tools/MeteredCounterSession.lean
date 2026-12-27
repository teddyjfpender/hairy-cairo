import MeteredCounterClass
import Lean.Data.Json

/-! Run a public counter scenario through the same command model and
the actual compiled-VM history checker. A missing receipt stops the
sequence and never becomes a fabricated panic or a committed action. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered Lean
open MeteredCounter.Policy

namespace MeteredCounter.Session

structure Input where
  entry : String
  caller : String
  calldata : List String
  budget : String
  step_limit : Nat
  deriving FromJson

structure Scenario where
  address : String
  counter : String
  other : String
  calls : List Input
  deriving FromJson

private def bounded (bound : Nat) (x : String) : Except String (Fin bound) := do
  let some n := x.toNat? | throw "invalid unsigned value"
  unless toString n == x do throw "expected canonical decimal"
  if h : n < bound then return ⟨n,h⟩
  else throw "out of domain"

private def command (input : Input) : Except String Policy.Command := do
  let i : Limits := ⟨← bounded (2^251) input.caller,← bounded (2^64) input.budget,input.step_limit⟩
  match input.entry, input.calldata with
  | "get_counter", [] => return ⟨i,.get⟩
  | "constructor", [n,a] => return ⟨i,.create (← bounded (2^128) n) (← bounded (2^251) a)⟩
  | "increase_counter", [n] => return ⟨i,.increase (← bounded (2^128) n)⟩
  | "decrease_counter", [n] => return ⟨i,.decrease (← bounded (2^128) n)⟩
  | _, _ => throw "unsupported counter entry or calldata length"

private def proposal (c : Policy.Command) (address : Nat) (s : World) : Witness :=
  let i := c.limits
  let owner := i.caller.val
  match c.operation with
  | .get => getterWitness owner address s i.gas.val
  | .create n a => Constructor.proposal owner address s n.val a.val i.gas.val
  | .increase n => Increase.proposal owner address s n.val i.gas.val
  | .decrease n => Decrease.proposal owner address s n.val i.gas.val

private def scalar (n : Nat) := toJson (toString n)
private def words (v : List Nat) := toJson (v.map toString)
private def state (s : World) : Json :=
  Json.mkObj [("counter",scalar (s.get key)),("other",scalar (s.get ownerKey)),
    ("cells",toJson (s.cells.map fun (k,v) => (toString k,toString v))),
    ("events",toJson (s.events.map fun (ks,vs) => (ks.map toString,vs.map toString)))]

private def operation : Op → Except String Json
  | .read g k v => pure <| Json.mkObj [("op",toJson "StorageRead"),("gas",scalar g),
      ("key",scalar k),("value",scalar v),("ok",toJson true)]
  | .write g k v => pure <| Json.mkObj [("op",toJson "StorageWrite"),("gas",scalar g),
      ("key",scalar k),("value",scalar v),("ok",toJson true)]
  | .storageFailure g k v => pure <| Json.mkObj
      [("op",toJson (if v.isSome then "StorageWrite" else "StorageRead")),("gas",scalar g),
       ("key",scalar k),("value",toJson (v.map toString)),("ok",toJson false)]
  | .emit g ks vs => pure <| Json.mkObj [("op",toJson "EmitEvent"),("gas",scalar g),
      ("keys",words ks),("data",words vs),("ok",toJson true)]
  | .eventFailure g ks vs => pure <| Json.mkObj [("op",toJson "EmitEvent"),("gas",scalar g),
      ("keys",words ks),("data",words vs),("ok",toJson false)]
  | .contractMiss g a sel data => pure <| Json.mkObj [("op",toJson "CallContract"),
      ("gas",scalar g),("address",scalar a),("selector",scalar sel),("calldata",words data),
      ("ok",toJson false),("reply",words (missingWords g))]
  | _ => throw "unexpected counter syscall"

private def trace (w : Witness) : Json :=
  let f := w.fixture
  let addr := fun (a : Address) => toJson (a.segment,a.offset)
  let reg := fun (r : Registers) => Json.arr #[addr r.pc,toJson r.ap,toJson r.fp]
  let binding := fun (b : Trace.Binding) =>
    Json.arr #[addr b.address,match b.value with
      | .felt x => scalar x.val
      | .relocatable a => addr a]
  Json.mkObj [("registers",.arr (#[reg f.initial] ++ f.successors.map reg)),
    ("memory",.arr (f.memory.map binding)),("public_input",.arr (f.publicInput.map binding)),
    ("public_output",.arr (f.publicOutput.map binding))]

private def row (s : World) (a : MeteredHistory.Action) : Except String Json := do
  let r := a.result
  let some pending := replay s r.ops | throw "inconsistent syscall replies"
  let log ← r.ops.mapM operation
  return Json.mkObj [("selector",scalar a.entry.selector),("offset",toJson a.entry.offset),
    ("empty_deployments",toJson a.input.emptyDeployments),
    ("status",toJson (if r.outcome.panic then "panic" else "success")),
    ("steps",toJson r.steps),("range_checks",toJson r.used),
    ("remaining",scalar r.remaining),("gas_used",scalar (a.input.budget-r.remaining)),
    ("words",words r.outcome.words),("attempted",toJson log),("before",state s),
    ("tentative",state pending),("after",state r.after),("trace",trace a.witness)]

def execute (cls : Class) (table : MeteredClass.Table) (job : Scenario) : Except String Json := do
  let address ← bounded (2^251) job.address
  let initial ← bounded (2^128) job.counter
  let other ← bounded (2^251) job.other
  let start := Constructor.after ⟨[],[]⟩ initial.val other.val
  let cs ← job.calls.mapM command
  unless 1 ≤ cs.length && cs.length ≤ 32 do throw "expected 1 to 32 counter calls"
  let mut world := start
  let mut rows := #[]
  let mut accepted : Array MeteredHistory.Action := #[]
  let mut blocked : Option Json := none
  for c in cs do
    let r := c.call.result world
    if c.call.input.budget < 10000 || c.call.input.limit < r.steps then
      let denial := if c.call.input.budget < 10000 then "admission" else "step_limit"
      blocked := some <| Json.mkObj [("index",toJson accepted.size),("reason",toJson denial)]
      break
    let w := proposal c address.val world
    let a : MeteredHistory.Action := ⟨c.call.input,c.call.entry,r,w⟩
    rows := rows.push (← row world a)
    accepted := accepted.push a
    world := r.after
  let actions := accepted.toList
  match MeteredHistory.run cls table address.val start actions with
  | none => throw "constructed counter evidence rejected"
  | some t => unless decide (t = world) do throw "different committed state"
  let prediction := MeteredSchedule.model start (schedule cs)
  let expected := if blocked.isSome then none else some (actions.map MeteredHistory.Action.result,world)
  unless decide (prediction = expected) do throw "receipt model disagrees with checked prefix"
  return Json.mkObj [("initial",state start),("receipts",.arr rows),
    ("blocked",toJson blocked),("final",state world)]

def evalFile (cls : Class) (table : MeteredClass.Table) (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one scenario file")
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let jobs : List Scenario ← IO.ofExcept (fromJson? data)
  let runs ← IO.ofExcept (jobs.mapM (execute cls table))
  IO.println (toJson runs).compress

end MeteredCounter.Session
