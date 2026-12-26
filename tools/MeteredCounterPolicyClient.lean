import MeteredCounterPolicyControl
import MeteredCounterPolicyProgress
import Lean.Data.Json

/-! Check proposed paired receipts and export comparable public
observations. The private proposal is deliberately replaceable. The
tests exercise real non-bit and panicking callback executions as well
as refusals caused by untrusted changes to either frame. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredCounter MeteredCounter.Callback Lean

namespace PolicyClient

private def job (old amount gas : Nat) : Job :=
  ⟨9,77,Constructor.after ⟨[],[]⟩ old 42,⟨[],[]⟩,amount,gas,4096,4096⟩

private def changeCell (w : Witness) (address : Address) (x : Value) : Witness :=
  let memory := w.fixture.memory.map fun cell =>
    if cell.address == address then {cell with value := x} else cell
  {w with fixture := {w.fixture with memory := memory}}

private def short := [toJson "1",toJson [toString (ascii "Syscall out of gas")]]

private def row : Op → Json
  | .read g k v => toJson ["StorageRead",toString g,"0",toString k,toString (g-5000),"0",toString v]
  | .invoke g target selector args left tag data =>
    toJson [toJson "CallContract",toJson (toString g),toJson (toString target),toJson (toString selector),
      toJson (args.map toString),toJson (toString left),toJson (toString tag),toJson (data.map toString)]
  | .write g k v => toJson ["StorageWrite",toString g,"0",toString k,toString v,toString (g-5000),"0"]
  | .storageFailure g k (some v) =>
    toJson (["StorageWrite",toString g,"0",toString k,toString v,toString g].map toJson ++ short)
  | .emit g keys data =>
    toJson [toJson "EmitEvent",toJson (toString g),toJson (keys.map toString),
      toJson (data.map toString),toJson (toString (g-1000)),toJson "0"]
  | .eventFailure g keys data =>
    toJson ([toJson "EmitEvent",toJson (toString g),toJson (keys.map toString),
      toJson (data.map toString),toJson (toString g)] ++ short)
  | _ => Json.null

private def observe (a : Evidence) : Json :=
  let q := a.request
  let r := a.result
  Json.mkObj [("caller",toJson (toString q.ctx.caller)),("address",toJson (toString q.ctx.address)),
    ("selector",toJson (toString q.ctx.selector)),("calldata",toJson (q.args.toList.map (toString ·.val))),
    ("gas",toJson q.budget),("left",toJson r.remaining),("steps",toJson r.steps),("range",toJson r.used),
    ("values",toJson (r.outcome.words.map toString)),("panic",toJson r.outcome.panic),
    ("effects",toJson (r.ops.map row))]

private def report (j : Job) (cls : Class) (name : String) (run : Callback.Execution) : IO Unit := do
  let parent := j.parent run
  let child := j.callee cls Policy.method run
  unless pair parent child run.policyAfter do
    throw (IO.userError s!"invalid raw {name} pair, parent frame = {frame parent.request parent.entry
      parent.result parent.witness}, child frame = {frame child.request child.entry child.result child.witness}")
  unless run.policyAfter == j.policyBefore do throw (IO.userError "policy world changed")
  IO.println (Json.compress (Json.mkObj [("name",toJson name),("parent",observe parent),
    ("child",observe child),("readback",toJson [toString (run.receipt.after.get key)])]))

private def reject (condition : Bool) (what : String) : IO Unit :=
  if condition then throw (IO.userError s!"accepted changed {what}") else pure ()

private def controls (j : Job) (run : Callback.Execution) (allow : Bool) : IO Unit := do
  let yes := verify j allow
  let r := run.receipt
  let c := run.callback
  reject (verify j (!allow) run) "policy class"
  reject (verify {j with budget := j.budget+1} allow run) "parent gas"
  reject (verify {j with amount := j.amount+1} allow run) "public amount"
  reject (verify {j with parentLimit := r.steps-1} allow run) "short parent cap"
  reject (verify {j with childLimit := c.steps-1} allow run) "short child cap"
  reject (yes {run with policyAfter := j.before}) "child publication"
  reject (yes {run with child := changeCell run.child ⟨0,69⟩ (word 0)}) "unexecuted code"
  reject (yes {run with main := changeCell run.main ⟨33,1⟩ (word (!allow).toNat)}) "host reply"
  reject (yes {run with callback := {c with remaining := c.remaining+1}}) "child refund"
  let child := j.callee (Policy.policy allow) Policy.method run
  let parent := j.parent run
  let q := child.request
  let wrong := {q with ctx := {q.ctx with caller := j.caller}}
  unless frame wrong child.entry c child.witness do throw (IO.userError "caller control not independent")
  reject (pair parent {child with request := wrong} run.policyAfter) "nested caller"
  reject (pair parent {child with request := {q with budget := q.budget-10000}} run.policyAfter) "precharge"
  reject (Metered.check parent.request external228 r run.main) "unanswered call"
  if allow then
    for (i,v) in [(22,2),(23,0),(50,0),(51,0),(62,1),(63,0)] do
      reject (yes {run with main := changeCell run.main ⟨1,i⟩ (word v)}) s!"stack word {i}"
    reject (yes {run with main := changeCell run.main ⟨34,0⟩ (word 7)}) "event amount"
  else
    let force := {r with after := committedWorld j.before j.amount}
    reject (yes {run with receipt := force}) "debit on denial"

private def positive (allow : Bool) : IO Unit := do
  let cls := Policy.policy allow
  let name := if allow then "allow" else "deny"
  unless cls.sites.isEmpty && decide (cls.entries = [Policy.method]) do
    throw (IO.userError "unexpected policy target")
  IO.println (Json.compress (Json.mkObj [("name",toJson name),("code",toJson (cls.code.toList.map Fin.val)),
    ("selector",toJson (toString Policy.method.selector)),("pc",toJson Policy.method.offset)]))
  let top := 2^128-1
  for (v,x) in [(7,2),(7,8),(0,0),(top,top)] do
    for gas in [129400,130869,130870,131869,131870,2^64-1] do
      let j := job v x gas
      let sample := proposal j allow
      let r := sample.receipt
      let pinned := {j with parentLimit := r.steps, childLimit := sample.callback.steps}
      unless verify pinned allow sample && verifyWith pinned cls Policy.method allow sample do
        throw (IO.userError s!"policy {name} rejected for {v} - {x} with {gas} gas")
      if x == 2 && gas == 131870 then controls pinned sample allow
      if allow && r.outcome.panic then
        reject (verify pinned allow {sample with receipt := {r with after := committedWorld j.before x}})
          "publish on panic"
      report pinned cls name sample
  let low := job 7 2 129399
  reject (verify low allow (proposal low allow)) "unfunded child"
  let sameAddress := {(job 7 2 131870) with owner := 42}
  reject (verify sameAddress allow (proposal sameAddress allow)) "self callback"

private def negative (name raw : String) : IO Unit := do
  let j := job 7 2 131870
  let codetext := raw.splitOn ","
  let mut code := #[]
  for x in codetext do
    let some n := x.toNat? | throw (IO.userError "invalid decimal word")
    unless n < feltModulus do throw (IO.userError "noncanonical word")
    code := code.push (Felt.ofNat n)
  let cls := Control.contractAt code
  let run := if name == "blocked" then Control.blocked j cls else Control.malformed j cls
  report j cls name run
  for allow in [false,true] do
    reject (verifyWith j cls Policy.method allow run) name
    reject (verify j allow run) s!"{name} as a boolean policy"

def run (args : List String) : IO Unit := do
  let [malformed,blocked] := args | throw (IO.userError "two independently compiled control images required")
  positive true
  positive false
  negative "malformed" malformed
  negative "blocked" blocked

end PolicyClient

def main (args : List String) : IO Unit := PolicyClient.run args
