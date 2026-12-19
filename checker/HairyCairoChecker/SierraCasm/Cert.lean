import HairyCairoChecker.SierraCasm.Json

/-! # The `hc-cert/sierra-casm/v1` certificate

The format is `docs/spec/04-certificates.md` §4.2. Only what the checker cannot re-derive is
read: per function the parameter references, per statement its first word, the implementation
name, the `branch_align` amount, each branch's ap change and output references, and the lemma
each hint cites. Every one of these is checked (`Glue.lean`) or, for an uncertified statement of
a `partial` certificate, reported as an assumption. -/

namespace HairyCairoChecker.V1

open Lean (Json)
open HairyCairoSpec.Refine (RefExpr)

/-- One branch of a statement certificate. -/
structure CBranch where
  /-- `known n` or unknown. -/
  apChange : Option Nat
  /-- Output references, one per result. -/
  refsOut : List RefExpr

/-- One statement certificate. -/
structure CStmt where
  /-- First word. -/
  pc : Nat
  /-- Implementation name (`Impl` constructor, `function_call`, `return` or `uncertified`). -/
  impl : String
  /-- `branch_align` amount, when relevant. -/
  align : Nat
  /-- Branches (for uncertified statements, the only source of the output references). -/
  branches : List CBranch
  /-- Hints: address and cited lemma. -/
  hints : List (Nat × String)
  deriving Inhabited

/-- A certificate. -/
structure Cert where
  /-- For consistency with verifier inputs and versioned CASM producers. -/
  upstream : Upstream
  /-- Whether every statement is claimed. -/
  complete : Bool
  /-- Words of code (constant segments, if any, follow). -/
  codeSize : Nat
  /-- Parameter references per function, in program order. -/
  params : List (List RefExpr)
  /-- The entry table: per function, in program order, the pc of its entry (`entry_pc`), if the
  certificate gives one. The CASM artifact has no entry table of its own, so this is where a
  function's entry address is fixed; the checker binds each to the function's entry statement. -/
  entries : List (Option Nat)
  /-- Statement certificates in order. -/
  stmts : Array CStmt

/-- The format string this checker accepts. -/
def format : String := "hc-cert/sierra-casm/v1"

/-- Parse the closed v1 schema before any statement or wallet check. -/
private def parseCert (j : Json) : Except String Cert := do
  if let .ok inputs := j.getObjVal? "inputs" then
    for key in ["meta", "costs"] do
      if (inputs.getObjVal? key).isOk then
        throw s!"inputs.{key}: gas information must come from the verifier"
    certFields inputs "input" ["sierra", "casm"]
    for key in ["sierra", "casm"] do
      let path ← inputs.getObjValAs? String key
      if path.isEmpty then throw s!"empty inputs.{key}"
  certFields j "certificate" ["format", "upstream", "scope", "code_size", "functions",
    "statements"] ["inputs"]
  let f ← j.getObjValAs? String "format"
  unless f == format do throw s!"unsupported format `{f}` (expected `{format}`)"
  let upstream ← Upstream.parse j
  let complete ← match ← j.getObjValAs? String "scope" with
    | "complete" => pure true
    | "partial" => pure false
    | s => throw s!"unknown scope `{s}`"
  let codeSize ← j.getObjValAs? Nat "code_size"
  let fs ← getList j "functions"
  let params ← fs.mapM fun f => do
    certFields f "function" ["params"] ["entry_pc"]
    (← getList f "params").mapM refExprOfJson
  let entries ← fs.mapM fun f => do
    match f.getObjVal? "entry_pc" with
    | .ok v => pure (some (← v.getNat?))
    | .error _ => pure none
  let stmts ← (← getList j "statements").mapM fun s => do
    let impl ← s.getObjValAs? String "impl"
    let fields := ["pc", "impl", "branches", "hints"]
    let align ← if impl == "branch_align" then do
      certFields s "alignment statement" ("align" :: fields)
      s.getObjValAs? Nat "align"
    else do
      certFields s "statement" fields
      pure 0
    let branches ← (← getList s "branches").mapM fun b => do
      certFields b "branch" ["ap_change", "refs_out"]
      let ap ← b.getObjVal? "ap_change"
      let apChange ← match ap with
        | .str "unknown" => pure none
        | _ => do
          let .ok n := ap.getNat? | throw "expected a natural AP change or unknown"
          pure (some n)
      pure (⟨apChange, ← (← getList b "refs_out").mapM refExprOfJson⟩ : CBranch)
    let hints ← (← getList s "hints").mapM fun h => do
      certFields h "hint" ["pc", "constrained_by"]
      let byLemma ← h.getObjVal? "constrained_by"
      certFields byLemma "hint justification" ["lemma"]
      let lemma ← byLemma.getObjValAs? String "lemma"
      pure (← h.getObjValAs? Nat "pc", lemma)
    pure ({ pc := ← s.getObjValAs? Nat "pc", impl, align, branches, hints } : CStmt)
  pure ⟨upstream, complete, codeSize, params, entries, stmts.toArray⟩

/-- Distinguish schema rejection from a failed semantic obligation. -/
def Cert.parse (j : Json) : Except String Cert :=
  (parseCert j).mapError (fun reason => s!"OBL-CERT-SHAPE: {reason}")

end HairyCairoChecker.V1
