import FieldVm
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.LirSierra.Format
import HairyCairoChecker.Sha256
import Lean

/-! Replay the two-entry proof against the pinned artifacts and fresh metered certificate. -/

open HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

private def read (file : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile file
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {file}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

-- This particular metered program has no gas operations or AP alignments.
-- Check that fact by solving the exact bound cost file and checking the external ledger.
private def metered (version : Upstream) (s m k : Json) (digest : String) :
    Except String (V1.Sierra × Meta) := do
  certFields s "Sierra" ["version","type_declarations","libfunc_declarations","statements","funcs"]
  unless (← s.getObjValAs? Nat "version") == 1 do throw "Sierra version"
  LirSierra.typedShape s
  let p ← V1.Sierra.parse s
  certFields m "metadata" ["format","sierra_sha256","upstream","gas"]
  version.require m "metadata profile"
  unless (← m.getObjValAs? String "format") == "hc-meta/gas/v1" &&
      (← m.getObjValAs? String "sierra_sha256") == digest &&
      (← m.getObjValAs? (Array Json) "gas").isEmpty do throw "metadata binding or nonempty gas"
  let table ← Gas.Costs.parse k version
  let solved ← Gas.solveMeta p table digest
  unless solved.isEmpty && table.usages.isEmpty && table.apChanges.isEmpty do
    throw "unexpected gas or alignment"
  return (p, {gas := solved, usages := table.usages})

-- Recheck transitive axiom dependencies on every fresh elaboration of the harness.
run_cmd do
  for decl in [``CompiledField.literal_iff, ``CompiledField.literal_none, ``CompiledField.literal_division,
      ``CompiledField.quotient_iff, ``CompiledField.eval_eq, ``CompiledField.meaning_eq,
      ``CompiledField.Layout.execute, ``CompiledField.verify, ``CompiledField.Verified.execution,
      ``CompiledField.Verified.total, ``CompiledField.Verified.all_runs, ``FieldControls.bind,
      ``FieldControls.Bound.sierra, ``FieldControls.Bound.preserves, ``FieldControls.Bound.compatible,
      ``metered, ``FieldVm.check] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

/-- The test runner independently selects the release and the on-disk inputs. -/
def main (args : List String) : IO Unit := do
  let target :: dir :: work :: extra := args
    | throw (IO.userError "expected version, program and certificate directories")
  let version ← match target with
    | "2.19.6" => pure Upstream.cairo219
    | "2.22.0" => pure Upstream.cairo222
    | _ => throw (IO.userError "unsupported release")
  let base : System.FilePath := dir
  let scratch : System.FilePath := work
  let bytes ← IO.FS.readBinFile (base / "program.cairo")
  let (sj, sh) ← read (base / "program.sierra.json")
  let (cj, ch) ← read (base / "program.casm.json")
  let (run, rh) ← read (base / "run.json")
  let (tj, th) ← read (scratch / "cert.json")
  let (m, mh) ← read (scratch / "meta.json")
  let (k, kh) ← read (scratch / "costs.json")
  let (p, md) ← IO.ofExcept (metered version sj m k sh)
  let c ← IO.ofExcept (V1.Casm.parse cj)
  let cert ← IO.ofExcept (V1.Cert.parse tj)
  let bound ← IO.ofExcept (FieldControls.bind version bytes p c cert md)
  let (runs, refused) ← FieldControls.check bound run
  let externalRuns ← match extra with
    | [] => pure []
    | [path] => do
      let (traces, digest) ← read path
      let count ← IO.ofExcept (FieldVm.check bound traces)
      pure [("vm_sha256", Json.str digest), ("vm_refused", Lean.toJson count)]
    | _ => throw (IO.userError "expected one optional trace file")
  let hashes := Json.mkObj [("source", .str (Sha256.hexDigest bytes)), ("sierra", .str sh),
    ("casm", .str ch), ("observation", .str rh), ("certificate", .str th),
    ("meta", .str mh), ("costs", .str kh)]
  IO.println (Json.mkObj (externalRuns ++ [("format", .str "hc-test/source-field/v1"), ("production", .bool false),
    ("upstream", .str version.marker), ("sha256", hashes), ("replays", Lean.toJson runs),
    ("refused", Lean.toJson refused)])).compress
