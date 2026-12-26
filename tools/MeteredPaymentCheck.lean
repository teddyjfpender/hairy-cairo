import MeteredPayment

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
  deriving FromJson

private def value (s : String) : Except String Nat := do
  let some n := s.toNat? | throw "expected a field word"
  unless toString n == s && n < feltModulus do throw "noncanonical field word"
  return n

private def decode (p : Projection) : Except String Class := do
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
  return ⟨words.map Felt.ofNat,entries,sites⟩

/-- These corruptions reach the structural proof after bypassing the file
pin. Each removes evidence needed by a different part of the theorem. -/
private def controls (q : Class) : Except String Nat := do
  let mutants := [(515,2), (713,0), (686,0), (754,0), (771,61)]
  for (i,k) in mutants do
    unless i < q.code.size do throw "missing test position"
    if recognized {q with code := q.code.setIfInBounds i (Felt.ofNat k)} then
      throw s!"accepted corrupted instruction at {i}"
  return mutants.length

private def verify (p : Projection) : Except String Json := do
  let cls ← decode p
  unless recognized cls do throw "payment success-path obligations not proved"
  let n ← if p.controls then controls cls else pure 0
  return Json.mkObj [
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
