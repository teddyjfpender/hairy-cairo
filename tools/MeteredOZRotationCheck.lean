import MeteredOZRotationProgress
import MeteredOZCases
import Lean.Data.Json

/-! Standalone client. The paired bytes and compiler projection are checked
by the referring release tool. All examples below are constructed from
public inputs, with an independent full typed-frame check on each. -/
open Lean CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredOZ
open MeteredOZ.Rotation

namespace MeteredOZRotationCheck

structure Row where
  kind : String
  selector : String
  offset : Nat
  builtins : List String
  signature : MeteredABI.Signature
  deriving FromJson

structure SiteRow where
  pc : Nat
  reg : String
  offset : Int
  delta : String
  deriving FromJson

structure Projection where
  words : Array String
  dispatch : List Row
  sites : List SiteRow
  keys : List String
  deriving FromJson

def value (s : String) : Except String Nat := do
  let some n := s.toNat? | throw "expected a field word"
  unless toString n == s && n < feltModulus do throw "noncanonical field word"
  return n

private def decode (p : Projection) : Except String (Class × Table) := do
  unless p.words.size == 8604 && p.dispatch.length == 19 && p.sites.length == 40 do
    throw "unexpected ERC20Upgradeable projection size"
  let words ← p.words.mapM value
  let table ← p.dispatch.mapM fun row => do
    let kind ← match row.kind with
      | "EXTERNAL" => pure Kind.external
      | "CONSTRUCTOR" => pure Kind.constructor
      | _ => throw "unsupported dispatch kind"
    let ports ← row.builtins.mapM parsePort
    pure ((⟨kind,← value row.selector,row.offset,ports⟩ : Entry),row.signature)
  let sites ← p.sites.mapM fun s => do
    unless s.pc < words.size && (s.reg == "FP" || s.reg == "AP") do
      throw "unsupported system site"
    pure (⟨s.pc,s.reg == "FP",s.offset,← value s.delta⟩ : Site)
  unless (← p.keys.mapM value) == [ownerKey,supplyKey] do throw "wrong ERC20 layout"
  let cls : Class := ⟨words.map Felt.ofNat,table.map Prod.fst,sites⟩
  unless MeteredOZ.target table cls do throw "entry types, success facts or construction not verified"
  return (cls,table)

def release : World :=
  ⟨[(ownerKey,33),(pendingKey,65),(ownerKey,99),(supplyKey,4),(supplyKey+1,2^128-1)],
   [([6],[4]),([6],[4])]⟩

private def gasOf (op : Op) : Except String Nat := do
  match op with
  | .read g .. | .write g .. | .emit g .. | .eventFailure g .. | .info g .. => return g
  | _ => throw "unexpected host call"

private def exercise (cls : Class) (table : Table) (p : Track) (q : Query)
    (expected : Outcome) (after : World) (steps remaining : Nat) : Except String Evidence := do
  unless Rotation.target table cls p && Rotation.valid p q do throw "unsupported ownership call"
  let ev := Rotation.build cls p q
  let r := ev.result
  unless accepted table ev do throw "constructed witness rejected"
  unless decide (ev.entry = entry) && ev.request.ctx.caller == q.caller &&
      ev.request.ctx.address == q.address && ev.request.budget == q.budget &&
      ev.request.args == #[Felt.ofNat p.replacement] && decide (ev.request.before = q.before) &&
      ev.request.stepLimit == q.limit && decide (r.outcome = expected) &&
      decide (r.after = after) && r.steps == steps && r.remaining == remaining do
    throw "receipt does not match public ownership call"
  return ev

private def observe (cls : Class) (table : Table) (s : World) (owner : Nat) : Except String Unit := do
  let q : Query := ⟨s,33,777,37850,55⟩
  for p in views do
    let ev ← MeteredOZ.verify table cls q p
    let want := if p = .owner then [owner] else [4,2^128-1]
    unless ev.result.outcome.words == want do throw "owner or supply readback mismatch"

private def row (e : Evidence) : Except String Json := do
  let r := e.result
  let counters ← r.ops.mapM gasOf
  return Json.mkObj [
    ("caller",toJson e.request.ctx.caller),("replacement",toJson (e.request.args.map (·.val))),
    ("budget",toJson e.request.budget),("steps",toJson r.steps),("remaining",toJson r.remaining),
    ("panic",toJson r.outcome.panic),("return_words",toJson (r.outcome.words.map toString)),
    ("host_counters",toJson counters),("owner",toJson (r.after.get ownerKey)),
    ("pending",toJson (r.after.get pendingKey)),("events",toJson r.after.events.length)]

private def run (p : Projection) : Except String Json := do
  let (cls,table) ← decode p
  let late : Track := ⟨.late,44⟩
  let transfer : Track := ⟨.success,44⟩
  let denied : Track := ⟨.denied,55⟩
  let input : Query := ⟨release,33,777,98220,156⟩
  let changed : World := ⟨(ownerKey,44)::(pendingKey,0)::release.cells,
    release.events ++ [([topic,33,44],[])]⟩
  let failed ← exercise cls table late {input with budget := 98219, limit := 155}
    ⟨true,[ascii "Syscall out of gas"]⟩ release 155 999
  let first ← exercise cls table transfer {input with before := failed.result.after}
    ⟨false,[]⟩ changed 156 10
  let retry ← exercise cls table denied {input with before := first.result.after,limit := 76}
    ⟨true,[ascii "Caller is not the owner"]⟩ changed 76 15710
  let second ← exercise cls table ⟨.success,55⟩ {input with before := retry.result.after, caller := 44}
    ⟨false,[]⟩ (rotate changed 55) 156 10
  for (e,owner) in [(failed,33),(first,44),(retry,44),(second,55)] do
    observe cls table e.result.after owner
  let _ ← exercise cls table late {input with budget := 97510}
    ⟨true,[ascii "Syscall out of gas"]⟩ release 155 290
  let _ ← exercise cls table denied {input with before := changed,budget := 82510}
    ⟨true,[ascii "Caller is not the owner"]⟩ changed 76 0
  let high : World := {release with cells := (ownerKey,2^251-1)::release.cells}
  let _ ← exercise cls table ⟨.success,2^251-2⟩
    {input with before := high,caller := 2^251-1,address := 2^251-1,budget := 2^63}
    ⟨false,[]⟩ (rotate high (2^251-2)) 156 (2^63-98210)
  let f := first.result
  let q := first.request
  let wrongEvent := {changed with events := release.events ++ [([topic,44,33],[])]}
  let bad : List Evidence :=
    [{first with request := {q with ctx := {q.ctx with caller := 42}}},
     {first with request := {q with args := #[Felt.ofNat 43]}},
     {first with request := {q with stepLimit := 155}},
     {first with result := {f with ops := f.ops.reverse}},
     {first with result := {f with remaining := 11}},
     {first with result := {f with after := wrongEvent}},
     {first with result := {f with after := {changed with cells := (pendingKey,65)::changed.cells}}},
     {failed with result := {failed.result with after := changed}},
     {retry with result := {retry.result with outcome := ⟨false,[]⟩}}]
  if bad.any (accepted table) then throw "accepted a forged frame"
  if Rotation.valid transfer {input with budget := 98219} ||
      Rotation.valid late input || Rotation.valid denied input ||
      Rotation.valid ⟨.success,0⟩ input || Rotation.valid ⟨.success,2^251⟩ input then
    throw "invalid domain accepted"
  for pc in [3857,6722,6541,6617] do
    if Rotation.recognizes {cls with code := cls.code.setIfInBounds pc (Felt.ofNat 0)} then
      throw "changed authorization, write or event code recognized"
  if Rotation.target table {cls with sites := cls.sites.filter (·.pc != 6623)} transfer then
    throw "accepted a missing EmitEvent site"
  let rows ← [failed,first,retry,second].mapM row
  return Json.mkObj [
    ("status",toJson "checked"),("entry",toJson "transfer_ownership"),
    ("selector",toJson (toString entry.selector)),("offset",toJson entry.offset),
    ("owner_key",toJson (toString ownerKey)),("pending_key",toJson (toString pendingKey)),
    ("topic",toJson (toString topic)),("examples",toJson rows),("rejected_frames",toJson bad.length)]

def checkFile (path : String) : IO Unit := do
  let source ← IO.FS.readFile path
  match Json.parse source >>= fromJson? >>= run with
  | .ok answer => IO.println answer.compress
  | .error reason => throw (IO.userError ("[OBL-OZ-ROTATION] " ++ reason))

end MeteredOZRotationCheck

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "[OBL-OZ-ROTATION] expected a release projection")
  MeteredOZRotationCheck.checkFile path
