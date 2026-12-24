import HairyCairoChecker.Source.ProgramProof
import HairyCairoChecker.Sha256

/-! # Common reader for metered source preservation tests

Bind proof results to all bytes read, including the independently selected
source and pinned execution observation. A second translation is only loaded
after replaying its placed LIR against that precise native Sierra image.
-/

namespace ProgramRunner

open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source.ProgramProof
open Lean (Json)

/-- Hash and parse the same file contents. -/
def read (file : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile file
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {file}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

/-- The selected proof fixes the pricing calculation. -/
abbrev Solver := Upstream → V1.Sierra → Cert → Json → Json → Json → String → Except String Meta

/-- Inputs shared by both routes, with solved metadata. -/
structure Backend where
  /-- Parsed signed bytecode. -/
  code : V1.Casm
  /-- Parsed backend witness. -/
  cert : Cert
  /-- Validated metered metadata. -/
  md : Meta
  /-- SHA-256 of the files used to construct the evidence. -/
  hashes : Json
  /-- Raw files retained for proofs about the selected solver's full solution. -/
  sierra : Json
  /-- Exact digest of those Sierra bytes. -/
  sh : String
  /-- Supplied metadata before solving. -/
  metadata : Json
  /-- Original cost table. -/
  costs : Json
  /-- Aligned statements whose coordinated change the solver cannot refuse. The
  report lists them and the caller must check each with the installed checker. -/
  coordinated : List Nat

/-- The reference translation selected by the verifier. -/
structure Reference extends Backend where
  /-- Independent profile selection. -/
  version : Upstream
  /-- The complete original source file. -/
  bytes : ByteArray
  /-- Parsed upstream program. -/
  program : V1.Sierra
  /-- Parsed from the original metering input. -/
  parsed : V1.Sierra.parse sierra = .ok program
  /-- Coverage control, never used to produce the expected result. -/
  observation : Json

/-- The second program is exactly the one proved by native LIR replay. -/
structure Native extends Backend where
  /-- The placed blocks and their checked target. -/
  tr : LirSierra.Translation
  /-- Original LIR. -/
  lir : Json
  /-- LIR replay evidence file. -/
  witness : Json
  /-- Exact digest of the LIR. -/
  lh : String
  /-- The checked translation is supplied to the preservation theorem. -/
  replay : LirSierra.check lir sierra witness lh sh = .ok tr

-- Check every mandatory alignment against the selected solver. A coordinated
-- change to the certificate and cost row must also be rejected. A solver that
-- reads certified alignments accepts the coordinated change by design. Those
-- rows are returned and reported as `coordinated_alignments`, never dropped:
-- the coverage gate must run the installed checker on every one of them and see
-- it refuse the changed certificate.
private def alignmentControls (solve : Solver) (certified : Bool) (v : Upstream) (p : V1.Sierra)
    (cert : Cert) (s m k : Json) (sh : String) : IO (List Nat) := do
  let mut accepted := []
  let rows ← IO.ofExcept (k.getObjValAs? (Array Json) "ap_changes")
  let reject := fun (t : Cert) (ap : Array Json) (expected : String) => do
    let .error why := solve v p t s m (k.setObjVal! "ap_changes" (.arr ap)) sh
      | throw (IO.userError "accepted detached alignment")
    unless why == expected do throw (IO.userError s!"expected {expected}, got {why}")
  for h : j in [:rows.size] do
    let row := rows[j]
    let i ← IO.ofExcept (row.getObjValAs? Nat "statement")
    let some stmt := cert.stmts[i]? | throw (IO.userError "missing alignment statement")
    reject cert (rows.eraseIdx j)
      s!"statement {i}: branch_align without an ap change in the cost table"
    reject cert (rows.push row) "OBL-META-SOLVE: duplicate cost key"
    let wrong : Nat := if stmt.align == 0 then 1 else 0
    let altered := rows.set j (row.setObjVal! "ap_change" (.num wrong))
    let changed := {cert with stmts := cert.stmts.set! i {stmt with align := wrong}}
    reject cert altered s!"unexpected alignment at {i}"
    reject changed rows s!"unexpected alignment at {i}"
    if certified then
      discard <| IO.ofExcept (solve v p changed s m (k.setObjVal! "ap_changes" (.arr altered)) sh)
      accepted := i :: accepted
    else reject changed altered s!"unexpected alignment at {i}"
  return accepted.reverse

-- An artifact labelled with another release is refused before any proof. Each
-- backend counts both refusals.
private def relabelled (casm cert : Json) : IO Unit := do
  let .error a := V1.Casm.parse (casm.setObjVal! "producer" (.str "cairo-lang 2.21.0"))
    | throw (IO.userError "accepted CASM of another release")
  let .error b := V1.Cert.parse (cert.setObjVal! "upstream" (.str "cairo-lang-2.21.0"))
    | throw (IO.userError "accepted a certificate of another release")
  unless a == "unsupported CASM producer cairo-lang 2.21.0" && b == "OBL-CERT-SHAPE: unsupported upstream cairo-lang-2.21.0" do
    throw (IO.userError s!"unexpected refusal of another release: {a}, {b}")

private def backend (solve : Solver) (certified : Bool) (v : Upstream) (bytes : ByteArray) (dir work : System.FilePath)
    (p : V1.Sierra) (s : Json) (sh : String) (extra : List (String × Json)) :
    IO {b : Backend // b.sierra = s ∧ b.sh = sh} := do
  let (cj, ch) ← read (dir / "program.casm.json")
  let (tj, th) ← read (work / "cert.json")
  let (m, mh) ← read (work / "meta.json")
  let (k, kh) ← read (work / "costs.json")
  let code ← IO.ofExcept (V1.Casm.parse cj)
  let cert ← IO.ofExcept (V1.Cert.parse tj)
  relabelled cj tj
  let md ← IO.ofExcept (solve v p cert s m k sh)
  let coordinated ← alignmentControls solve certified v p cert s m k sh
  let hashes := Json.mkObj (extra ++ [("source", .str (Sha256.hexDigest bytes)), ("sierra", .str sh),
    ("casm", .str ch), ("certificate", .str th), ("meta", .str mh), ("costs", .str kh)])
  return ⟨⟨code, cert, md, hashes, s, sh, m, k, coordinated⟩,rfl,rfl⟩

private def reference (solve : Solver) (certified : Bool) (v : Upstream) (base work : System.FilePath) :
    IO Reference := do
  let bytes ← IO.FS.readBinFile (base / "program.cairo")
  let (sj, sh) ← read (base / "program.sierra.json")
  let (obs, rh) ← read (base / "run.json")
  let ⟨p, parsed⟩ ← IO.ofExcept (Automatic.attach (V1.Sierra.parse sj))
  let ⟨b,original⟩ ← backend solve certified v bytes base work p sj sh [("observation", .str rh)]
  return ⟨b, v, bytes, p, by rw [original.1]; exact parsed, obs⟩

private def native (solve : Solver) (certified : Bool) (ref : Reference) (dir : System.FilePath) : IO Native := do
  let (sj, sh) ← read (dir / "program.sierra.json")
  let (l, lh) ← read (dir / "lir.json")
  let (w, wh) ← read (dir / "lir-cert.json")
  let ⟨tr, replay⟩ ← IO.ofExcept (Automatic.attach (LirSierra.check l sj w lh sh))
  let ⟨b,original⟩ ← backend solve certified ref.version ref.bytes dir dir tr.target sj sh
    [("lir", .str lh), ("lir_certificate", .str wh)]
  for (a, z) in [(sh, sh), (lh, lh)] do
    let .error "LIR: artifact digest mismatch" := LirSierra.check l sj w a z
      | throw (IO.userError "wrong outcome on detached native LIR")
  return ⟨b, tr, l, w, lh, by rw [original.1, original.2]; exact replay⟩

/-- Counts are reported only after all Lean obligations and negative controls pass. -/
structure Counts where
  /-- Concrete VM images replayed, including the closed caller. -/
  replays : Nat
  /-- Changes to the artifact or witness that were refused. -/
  refused : Nat
  /-- Changes to external traces refused when optional traces were supplied. -/
  vm : Option Nat := none

private def stats (counts : Counts) (b : Backend) (vm : Option (Json × String)) :
    IO (List (String × Json)) := do
  let checked ← match vm, counts.vm with
    | none, none => pure []
    | some (_, digest), some n => pure [("vm_sha256", Json.str digest), ("vm_refused", Lean.toJson n)]
    | _, _ => throw (IO.userError "external VM coverage mismatch")
  let rows := if b.coordinated.isEmpty then []
    else [("coordinated_alignments", Lean.toJson b.coordinated)]
  return checked ++ rows ++ [("sha256", b.hashes), ("replays", Lean.toJson counts.replays),
    ("refused", Lean.toJson (counts.refused + 2))]

/-- A verifier must check every translation and optional trace it receives. -/
abbrev Check := Reference → Option Native → Option Json → IO (Counts × Option Counts)

/-- Run the checks on the same original file and explicitly selected release. -/
def run (args : List String) (format : String) (check : Check) (solve : Solver := metered)
    (certified : Bool := false) : IO Unit := do
  let target :: dir :: work :: extra := args
    | throw (IO.userError "expected version, program and certificate directories")
  let version ← match target with
    | "2.22.0" => pure Upstream.cairo222
    | _ => throw (IO.userError "unsupported release")
  let ref ← reference solve certified version dir work
  let (second, rest) ← match extra with
    | "--native" :: folder :: tail => do pure (some (← native solve certified ref folder), tail)
    | _ => pure (none, extra)
  let vm ← match rest with
    | [] => pure none
    | ["--vm", path] => some <$> read path
    | _ => throw (IO.userError "expected optional --native directory and --vm trace file")
  let (first, other) ← check ref second (vm.map Prod.fst)
  let primary ← stats first ref.toBackend vm
  let comparison ← match second, other with
    | none, none => pure []
    | some b, some counts => do
      let fields ← stats counts b.toBackend vm
      pure [("native", Json.mkObj (("detached_lir_refused", .num 2) :: fields))]
    | _, _ => throw (IO.userError "native coverage mismatch")
  IO.println (Json.mkObj (primary ++ comparison ++ [("format", .str format),
    ("production", .bool false), ("upstream", .str version.marker)])).compress

end ProgramRunner
