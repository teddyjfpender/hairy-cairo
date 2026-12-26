import MeteredPaymentCase
import MeteredPaymentLifecycle
import MeteredPaymentConstructor
import MeteredPaymentBalances

/-! Command-line reader for the static Payment proof. The Python adapter pins
the bytes and rederives dispatch and signatures independently. This module
checks that the approved projection is a valid input to the proof. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open HairyCairoSpec.Host.Payment MeteredPayment Lean

namespace MeteredPaymentCheck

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
  slots : List String
  controls : Bool
  payment_case : Option Example.Submitted
  deriving FromJson

open MeteredPayment.Example (value)

private def decode (p : Projection) : Except String (Class × Progress.Table) := do
  let words ← p.words.mapM value
  let table ← p.dispatch.mapM fun row => do
    let kind ← match row.kind with
      | "EXTERNAL" => pure Kind.external
      | "CONSTRUCTOR" => pure Kind.constructor
      | _ => throw "unsupported dispatch kind"
    let ports ← row.builtins.mapM parsePort
    pure ((⟨kind,← value row.selector,row.offset,ports⟩ : Entry),row.signature)
  unless MeteredABI.validate table do throw "duplicate selector or bad wrapper type"
  let entries := table.map Prod.fst
  let sites ← p.sites.mapM fun s => do
    unless s.pc < words.size && s.reg == "FP" do throw "unsupported payment syscall site"
    pure (⟨s.pc,true,s.offset,← value s.delta⟩ : Site)
  let slots ← p.slots.mapM value
  unless slots == [layout.payer,layout.recipient,layout.grant,layout.spender,layout.topic] do
    throw "selector layout differs from Payment"
  unless decide (transfer ∈ entries) do throw "missing typed transfer_from entry"
  return (⟨words.map Felt.ofNat,entries,sites⟩,table)

/-- These corruptions reach the structural proof after bypassing the file
pin. Each removes evidence needed by a different part of the theorem. -/
private def controls (q : Class) : Except String Nat := do
  let mutants := [(515,2), (713,0), (686,0), (754,0), (771,61)]
  for (i,k) in mutants do
    unless i < q.code.size do throw "missing test position"
    if recognized {q with code := q.code.setIfInBounds i (Felt.ofNat k)} then
      throw s!"accepted corrupted instruction at {i}"
  return mutants.length

private def entryControls (q : Class) : Except String Nat := do
  let mutants := [(214,2), (307,layout.grant), (1023,layout.grant), (162,2)]
  for (i,k) in mutants do
    unless i < q.code.size do throw "missing entry mutation position"
    if Entries.covered {q with code := q.code.setIfInBounds i (Felt.ofNat k)} then
      throw s!"accepted corrupted constructor/getter at {i}"
  return mutants.length

private def verify (p : Projection) : Except String Json := do
  let (cls,table) ← decode p
  unless recognized cls do throw "payment success-path obligations not proved"
  unless Progress.target table cls do throw "funded payment construction unavailable"
  unless Entries.covered cls do throw "constructor or getter obligations not proved"
  let laws ← if p.controls then entryControls cls else pure 0
  let n ← if p.controls then controls cls else pure 0
  let pc ← if p.controls then Example.controls table cls else pure 0
  let history ← if p.controls then MeteredPayment.History.controls table cls else pure 0
  let complete ← if p.controls then MeteredPayment.History.lifecycleControls table cls else pure 0
  let applied ← match p.payment_case with
    | none => pure Json.null
    | some input => Example.report table cls input
  let routes := Progress.paths.map fun path => Json.mkObj [
    ("name",toJson (match path with
      | .init => "constructor" | .balances => "balances" | .success => "success" | .wrong => "wrong_spender"
      | .funds => "insufficient_balance" | .overflow => "overflow" | .allowance => "allowance")),
    ("steps",toJson path.steps),("used",toJson path.used),("spent",toJson path.cost),
    ("requests",toJson path.count),
    ("return_words",if path = .balances then Json.null else toJson (path.error.map toString))]
  return Json.mkObj [
    ("history_controls",toJson history),("lifecycle_controls",toJson complete),
    ("entry_laws",toJson true),("entry_controls",toJson laws),
    ("getter",toJson (toString Entries.getter.selector)),
    ("funded",toJson true),("constructor",toJson (toString Progress.constructorEntry.selector)),
    ("paths",toJson routes),("progress_controls",toJson pc),("payment_case",applied),
    ("status",toJson "recognized"),("words",toJson cls.code.size),
    ("entries",toJson cls.entries.length),("sites",toJson cls.sites.length),
    ("selector",toJson (toString transfer.selector)),("offset",toJson transfer.offset),
    ("rejected_mutations",toJson n)]

def checkFile (path : String) : IO Unit := do
  let source ← IO.FS.readFile path
  let outcome := Json.parse source >>= fromJson? >>= verify
  match outcome with
  | .ok answer => IO.println answer.compress
  | .error reason => throw (IO.userError ("[OBL-PAYMENT] " ++ reason))

end MeteredPaymentCheck

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "[OBL-PAYMENT] expected one class projection")
  MeteredPaymentCheck.checkFile path
