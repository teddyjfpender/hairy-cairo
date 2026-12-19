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
private def metered (version : Upstream) (p : V1.Sierra) (s m k : Json) (digest : String) :
    Except String Meta := do
  certFields s "Sierra" ["version","type_declarations","libfunc_declarations","statements","funcs"]
  unless (← s.getObjValAs? Nat "version") == 1 do throw "Sierra version"
  LirSierra.typedShape s
  certFields m "metadata" ["format","sierra_sha256","upstream","gas"]
  version.require m "metadata profile"
  unless (← m.getObjValAs? String "format") == "hc-meta/gas/v1" &&
      (← m.getObjValAs? String "sierra_sha256") == digest &&
      (← m.getObjValAs? (Array Json) "gas").isEmpty do throw "metadata binding or nonempty gas"
  let table ← Gas.Costs.parse k version
  let solved ← Gas.solveMeta p table digest
  unless solved.isEmpty && table.usages.isEmpty && table.apChanges.isEmpty do
    throw "unexpected gas or alignment"
  return {gas := solved, usages := table.usages}

open FieldControls HairyCairoSpec.Source

private def paired {version : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert}
    {md : Meta} (ref : Bound version bytes p c cert md)
    {l s k : Json} {lh sh : String} {tr : LirSierra.Translation}
    (h : LirSierra.check l s k lh sh = .ok tr) (d : V1.Casm) (t : Cert) (m : Meta) :
    Except String {b : Bound version bytes tr.target d t m //
      (∀ H, Preserves CompiledField.model (lowered tr d t m b.proof.r H) bytes b.proof.layout) ∧
      Preserves (machine p c cert md ref.proof.r) (machine tr.target d t m b.proof.r)
        ref.proof.layout b.proof.layout} := do
  let b ← bindNative version bytes d t m h
  return ⟨b, b.lowered h, ref.compatible b⟩

private def nativeProof {version : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm}
    {cert : Cert} {md : Meta} (ref : Bound version bytes p c cert md) (observation : Json)
    (dir : System.FilePath) (vm : Option (Json × String)) : IO Json := do
  let (sj, sh) ← read (dir / "program.sierra.json")
  let (cj, ch) ← read (dir / "program.casm.json")
  let (tj, th) ← read (dir / "cert.json")
  let (m, mh) ← read (dir / "meta.json")
  let (k, kh) ← read (dir / "costs.json")
  let (l, lh) ← read (dir / "lir.json")
  let (w, wh) ← read (dir / "lir-cert.json")
  let ⟨tr, replay⟩ ← IO.ofExcept (Automatic.attach (LirSierra.check l sj w lh sh))
  let solved ← IO.ofExcept (metered version tr.target sj m k sh)
  let code ← IO.ofExcept (V1.Casm.parse cj)
  let proof ← IO.ofExcept (V1.Cert.parse tj)
  let ⟨bound, _, _⟩ ← IO.ofExcept (paired ref replay code proof solved)
  let (runs, refused) ← FieldControls.check bound observation fun raw d t =>
    (bindNative version raw d t solved replay).map fun _ => ()
  -- These controls preserve the syntax and only change the file binding.
  for (a, b) in [(sh, sh), (lh, lh)] do
    let .error "LIR: artifact digest mismatch" := LirSierra.check l sj w a b
      | throw (IO.userError "wrong outcome on detached native LIR")
  let vmCheck ← match vm with
    | none => pure []
    | some (data, digest) => do
      let count ← IO.ofExcept (FieldVm.check bound data)
      pure [("vm_sha256", Json.str digest), ("vm_refused", Lean.toJson count)]
  let hashes := Json.mkObj [("source", .str (Sha256.hexDigest bytes)), ("sierra", .str sh),
    ("casm", .str ch), ("certificate", .str th), ("meta", .str mh), ("costs", .str kh),
    ("lir", .str lh), ("lir_certificate", .str wh)]
  return Json.mkObj (vmCheck ++ [("sha256", hashes), ("replays", Lean.toJson runs),
    ("refused", Lean.toJson refused), ("detached_lir_refused", .num 2)])

-- Recheck transitive axiom dependencies on every fresh elaboration of the harness.
run_cmd do
  for decl in [``CompiledField.literal_iff, ``CompiledField.literal_none, ``CompiledField.literal_division,
      ``CompiledField.quotient_iff, ``CompiledField.eval_eq, ``CompiledField.meaning_eq,
      ``CompiledField.Layout.execute, ``CompiledField.verify, ``CompiledField.Verified.execution,
      ``CompiledField.Verified.total, ``CompiledField.Verified.all_runs, ``FieldControls.bind,
      ``FieldControls.Bound.sierra, ``FieldControls.Bound.preserves, ``FieldControls.Bound.compatible,
      ``metered, ``FieldVm.check, ``bindNative, ``Bound.lowered, ``paired] do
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
  let p ← IO.ofExcept (V1.Sierra.parse sj)
  let md ← IO.ofExcept (metered version p sj m k sh)
  let c ← IO.ofExcept (V1.Casm.parse cj)
  let cert ← IO.ofExcept (V1.Cert.parse tj)
  let bound ← IO.ofExcept (FieldControls.bind version bytes p c cert md)
  let (runs, refused) ← FieldControls.check bound run fun raw d t =>
    (FieldControls.bind version raw p d t md).map fun _ => ()
  let (native, rest) := match extra with
    | "--native" :: folder :: tail => (some folder, tail)
    | _ => (none, extra)
  let vm ← match rest with
    | [] => pure none
    | ["--vm", path] => some <$> read path
    | _ => throw (IO.userError "expected optional --native directory and --vm trace file")
  let pairedRuns ← match native with
    | none => pure []
    | some folder => do pure [("native", ← nativeProof bound run folder vm)]
  let externalRuns ← match vm with
    | none => pure []
    | some (traces, digest) => do
      let count ← IO.ofExcept (FieldVm.check bound traces)
      pure [("vm_sha256", Json.str digest), ("vm_refused", Lean.toJson count)]
  let hashes := Json.mkObj [("source", .str (Sha256.hexDigest bytes)), ("sierra", .str sh),
    ("casm", .str ch), ("observation", .str rh), ("certificate", .str th),
    ("meta", .str mh), ("costs", .str kh)]
  IO.println (Json.mkObj (pairedRuns ++ externalRuns ++ [("format", .str "hc-test/source-field/v1"), ("production", .bool false),
    ("upstream", .str version.marker), ("sha256", hashes), ("replays", Lean.toJson runs),
    ("refused", Lean.toJson refused)])).compress
