import HairyCairoSpec.Source.Reader
import Lean.Data.Json

/-! Stateful cross-check of the Quint publication protocol and observed CLI
outcomes. The independent Lean source reader determines admission and values.
The Python observer checks artifact bytes, metadata and directory identity. -/

open Lean (FromJson)
open HairyCairoSpec.Source.Closed

private structure Request where
  source : Nat
  profile : Nat
  native : Bool
  deriving FromJson, DecidableEq

private structure Expected where
  actionName : String
  request : Request
  state : String
  ok : Bool
  deriving FromJson

private structure Observation where
  expected : Expected
  sourceText : String
  accepted : Bool
  published : Bool
  result : List Bool
  deriving FromJson

private def sourceValues (o : Observation) : Except String (Option (List Bool)) := do
  -- Only the probe for a foreign release may name one. Its source is still read with the
  -- supported profile, so the refusal is due to the target alone.
  let profile ← match o.expected.request.profile, o.expected.actionName with
    | 222, _ | 221, "wrongProfile" => pure Profile.cairo222
    | _, _ => throw "unknown target"
  return (admitSource profile o.sourceText.toUTF8).toOption.map Program.result

private def check (ok : Bool) (reason : String) : Except String Unit :=
  if ok then pure () else throw reason

private def replay (trace : List Observation) : Except String Unit := do
  let origin :: steps := trace | throw "empty history"
  let some values ← sourceValues origin | throw "inadmissible candidate"
  check (origin.expected.actionName == "candidate" && origin.expected.state == "candidate" &&
         !origin.expected.ok && !origin.accepted && !origin.published && origin.result.isEmpty)
    "nonempty initial state"
  let selected := origin.expected.request
  let mut present := false
  for o in steps do
    let e := o.expected
    let cmd := e.actionName
    let r := e.request
    let candidate ← sourceValues o
    let sameBytes := o.sourceText.toUTF8 == origin.sourceText.toUTF8
    check ((r.source == selected.source) == sameBytes) "wrong source identity"
    if cmd == "wrongBytes" then
      check (!sameBytes && candidate == some values) "expected equivalent distinct source"
    if cmd == "wrongValue" then
      check (candidate.isSome && candidate != some values) "expected a different legal result"
    if cmd == "wrongProfile" then
      check (r.profile != selected.profile && sameBytes) "expected an independent target"
    if cmd == "wrongPipeline" then
      check (r.native != selected.native && sameBytes) "expected an independent pipeline"
    check ((cmd == "invalid") == candidate.isNone) "unexpected source admission"
    let creates := ["publish","invalid","withhold","overwrite","fillPartial"].contains cmd
    let partialDir := cmd == "partial" || cmd == "fillPartial"
    let occupied := partialDir || present
    let delivered := cmd != "withhold"
    let publish := creates && !occupied && candidate.isSome && delivered
    let verified := !creates && !partialDir && present && sameBytes &&
      r.profile == selected.profile && r.native == selected.native && candidate == some values
    let verdict := publish || verified
    if publish then check (selected == r && sameBytes) "published a different candidate"
    present := present || publish
    check (verdict == e.ok && verdict == o.accepted) s!"{cmd} inconsistent verdict"
    check (present == o.published && e.state == (if present then "published" else "withheld"))
      s!"{cmd} inconsistent state"
    check (o.result == if present then values else []) s!"{cmd} changed observation"
  check (present && steps.getLast?.any fun o => o.expected.actionName == "final" && o.accepted)
    "missing final replay"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected observations")
  let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let traces : List (List Observation) ← IO.ofExcept (Lean.fromJson? data)
  if traces.isEmpty then throw (IO.userError "no publication histories")
  for trace in traces do IO.ofExcept (replay trace)
  let calls := traces.flatten.length - traces.length
  IO.println s!"Publication replay passed {traces.length} histories and {calls} CLI transitions."
