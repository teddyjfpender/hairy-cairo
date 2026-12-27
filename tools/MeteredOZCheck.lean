import MeteredOZCases
import Lean.Data.Json

/-! Strictly bind the original metered dispatch, class image and system
sites before reporting any getter result. The public Python command pins
both original files and reproduces this projection using the compiler. -/
open Lean CairoVM CairoVM.Contracts CairoVM.Contracts.Metered MeteredOZ

namespace MeteredOZCheck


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

structure Submitted where
  entry : String
  caller : String
  address : String
  budget : String
  step_limit : Nat
  cells : List (String × String)
  events : List (List String × List String)
  deriving FromJson

structure Projection where
  words : Array String
  dispatch : List Row
  sites : List SiteRow
  keys : List String
  controls : Bool
  query : Option Submitted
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
  unless target table cls do throw "entry types, success facts or construction not verified"
  return (cls,table)

private def state (w : World) : Json := Json.mkObj [
  ("cells",toJson (w.cells.map fun (k,v) => (toString k,toString v))),
  ("events",toJson (w.events.map fun (ks,ds) => (ks.map toString,ds.map toString)))]

private def scalar (n : Nat) := toJson (toString n)

private def report (table : Table) (cls : Class) (p : View) (q : Query) : Except String Json := do
  let ev ← MeteredOZ.verify table cls q p
  let r := ev.result
  let reads ← r.ops.mapM fun op => do
    let .read g k a := op | throw "expected a StorageRead"
    pure (Json.mkObj [("gas",scalar g),("key",scalar k),("value",scalar a)])
  return Json.mkObj [
    ("entry",toJson p.entryName),("selector",scalar ev.entry.selector),("offset",toJson ev.entry.offset),
    ("caller",scalar q.caller),("address",scalar q.address),("calldata",Json.arr #[]),
    ("budget",scalar q.budget),("step_limit",toJson q.limit),("steps",toJson r.steps),
    ("remaining",scalar r.remaining),("spent",scalar (q.budget-r.remaining)),
    ("range_check",toJson r.used),("outcome",toJson "success"),
    ("return_words",toJson (r.outcome.words.map toString)),("reads",toJson reads),
    ("before",state q.before),("after",state r.after),
    ("typed_frame_accepted",toJson true),("closed_frame_accepted",toJson true)]

private def check (p : Projection) : Except String Json := do
  let (cls,table) ← decode p
  let n ← if p.controls then controls table cls else pure 0
  let called ← match p.query with
    | none => pure Json.null
    | some arg => do
      let some chosen := views.find? fun v => v.entryName == arg.entry | throw "unknown getter"
      let storage ← arg.cells.mapM fun (k,v) => do pure (← value k,← value v)
      let events ← arg.events.mapM fun (ks,ds) => do pure (← ks.mapM value,← ds.mapM value)
      report table cls chosen ⟨⟨storage,events⟩,← value arg.caller,← value arg.address,
        ← value arg.budget,arg.step_limit⟩
  let rows ← views.mapM fun v => report table cls v (exampleCall v)
  return Json.mkObj [("status",toJson "checked"),("examples",toJson rows),("query",called),
    ("rejected_frames",toJson n),("words",toJson cls.code.size),
    ("entries",toJson cls.entries.length),("sites",toJson cls.sites.length)]

def checkFile (path : String) : IO Unit := do
  let source ← IO.FS.readFile path
  match Json.parse source >>= fromJson? >>= check with
  | .ok answer => IO.println answer.compress
  | .error reason => throw (IO.userError ("[OBL-OZ-GETTERS] " ++ reason))

end MeteredOZCheck

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "[OBL-OZ-GETTERS] expected one class projection")
  MeteredOZCheck.checkFile path
