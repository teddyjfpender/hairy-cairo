import HairyCairoChecker
import HairyCairoChecker.SierraCasm.TraceReceipt

/-! `hc-check`: exit 0 on a certificate batch iff every certificate is accepted.

* `hc-check capabilities --json` lists the recorded source-to-Sierra commands in this
  checker. It reads no certificate and makes no verification claim.

* `hc-check [--meta <gas-meta.json>] <certificate.json>...`: each file is either an M0 envelope
  (`format_version` 0) or an `hc-cert/sierra-casm/v1` certificate whose `inputs` name the Sierra
  and CASM files (paths relative to the certificate). `--meta`, if given, is used for every v1
  certificate on the command line.
* `hc-check sierra-casm <program.sierra.json> <program.casm.json> <certificate.json>
  [--meta <gas-meta.json>] [--costs <gas-costs.json>]`: the verifier may supply upstream
  amounts, a table of local costs for the Lean solver, or both for an exact comparison.
  The independent --no-gas option selects the unmetered semantics (zero charges).
  If all three options are omitted, withdrawals and redeposits remain unproved.
* `hc-check lir-sierra <lir.json> <program.sierra.json> <certificate.json> [--json]`:
  replay all post-placement blocks and verify the exact Sierra instruction stream.

For a byte-bound receipt, invoke sierra-casm-complete with either --no-gas
or both --meta and --costs, followed by --json. Acceptance requires the kernel.

The metadata fixes what the gas libfuncs *mean* (`meaning p md`), so only the verifier supplies
it: a certificate that names one (`inputs.meta`) is rejected (review 3 finding 2: the
certificate chose its own semantics). Every v1 verdict names the metadata file it used.
* `hc-check casm-o2 <upstream.casm.json> <o2.casm.json> <certificate.json>`: an
  `hc-cert/casm-o2/v0` certificate (rule `o2`) for the O2 rewrite of upstream's CASM
  (`HairyCairoChecker/Opt/O2.lean`). In the certificate form above, its `inputs.casm` and
  `inputs.optimised` are read relative to the certificate.
* `hc-check plan-product <sierra> <old>` locates a narrow multiplication and its verifier.
* `hc-check casm-product <sierra> <old> <new> <cert>` checks the product and its transport.
* `hc-check plan-fold <sierra>` extracts an unmetered fold or sort proposal.
* `hc-check casm-fold <sierra> <old> <new> <cert>` checks a guarded fold or sort.
* `hc-check casm-power <sierra> <old> <new> <cert> [--target-cairo VERSION]` checks an unmetered power rewrite.
* `hc-check casm-unroll <sierra> <old> <new> <cert>` checks grouped builtin accesses.
* `hc-check o1-loop <upstream.casm.json> <o1.casm.json>`: O1-LOOP through upstream's lowering:
  every loop function of the CASM upstream emits for O1's Sierra against the tail-recursive
  function upstream emits for the original Sierra (`HairyCairoChecker/Opt/O1.lean`).
* `hc-check casm-superopt <sierra> <old> <new> <certificate>` checks
  unmetered loop rewrites and exact stack compaction, including hints.
  The metered format permits only stack compaction on gas-marked CASM.
* `hc-check casm-so <old.casm.json> <so.casm.json> <certificate.json>`: an
  `hc-cert/casm-superopt/v0` certificate (rules `superopt`, `compact`) for a superoptimiser rewrite of CASM
  another pass produced (`HairyCairoChecker/Opt/So.lean`).
* `hc-check source-names <program.cairo> <program.sierra.json> [--module <path>] --json`: pairs the functions of a
  file with the Sierra functions by their full names (`HairyCairoChecker/Source/Pairing.lean`). Every other
  `source-*` command that takes a Sierra program refuses if this fails.
* `hc-check source-sierra <program.cairo> <program.sierra.json> --no-gas --json`: proves that every
  Sierra run shows the behaviour of the source text (`HairyCairoChecker/SourceSierra/Check.lean`).
* `hc-check source-sierra-transfer <program.cairo> <program.sierra.json> --no-gas --json`: checks
  the debit-first u128 transfer with exact panic words on runs that record array appends
  (`HairyCairoChecker/SourceSierra/Transfer/Claim.lean`).
* `hc-check source-sierra-split` and `hc-check source-sierra-surcharge` with the same arguments:
  check five-input fees, their panic words and range-check stop on recorded runs
  (`HairyCairoChecker/SourceSierra/Fees/Claim.lean`).
* `hc-check source-casm <program.cairo> <program.sierra.json> <casm.json> <cert.json> <costs.json>
  --no-gas --json`: the same down to the CASM, for every accepted run at every placement of memory. Its policies
  `exact`, `exact-words` and `panic-results` also give each call a run at an honest placement. With `every-run-`
  before the name no run is shown to exist, and `no_run` says why (`HairyCairoChecker/SourceSierra/Whole.lean`).
* `hc-check source-sierra <program.cairo> <program.sierra.json> --costs <costs.json> --json` and
  `source-casm` without `--no-gas`: the claims for a program that is compiled with gas. If it has no gas counter,
  they are the claims above. If it has one, they are weaker, because a run can also stop with `Out of gas`
  (`HairyCairoChecker/SourceSierra/ClaimMetered.lean`, `WholeMetered.lean`).
* `hc-check source-gaps <program.cairo> [<program.sierra.json> (--no-gas | --costs <costs.json>)] --json` and
  `source-gaps <program.cairo> <program.sierra.json> <casm.json> <cert.json> <costs.json> --json`: a report
  for `tools/source_frontier.py` on everything that these steps miss, and not only on the first refusal
  (`HairyCairoChecker/SourceSierra/Gaps.lean`). It proves nothing.
* `hc-check finished-calls <program.sierra.json> <casm.json> <cert.json> <costs.json> <entries.json> --json`: which
  entry points of a contract class are covered by the theorem about calls that end
  (`HairyCairoChecker/Starknet/Report.lean`). It does not say that a call ends.
  `entries.json` has the rows `[selector, function, offset]` of the lists `external` and `constructor`. It can also have the list
  `l1_handler`. The answer has no row for these entry points and says nothing about them.
* `hc-check contract-source <contract.cairo> <program.sierra.json> <casm.json> <cert.json> <costs.json> <entries.json>
  [--contract NAME] [--at MODULE] [--module MODULE FILE].. [--official SIERRA CASM CERT COSTS ENTRIES]
  [--original SIERRA COSTS SIGNATURES] [--require NAME].. --json`: which entry points of a contract, as written in Cairo,
  agree with the compiled class. `--at` is the module of the first file, and `--module` gives a file with components. The
  wrappers and the storage access are derived from the source (`HairyCairoChecker/Contract/Report.lean`). The claim is
  about calls that end. Here `entries.json` must also have the list `l1_handler`. `--official` gives the class that the official compiler makes from
  the same files, and then only what is accepted for that class too is accepted. Experimental: that our reading of the source is that of
  the official compiler is tested and not proved. The class can be an optimized one. `--original` gives the program from which it was made,
  and then nothing is accepted if the CASM does not fit that program too, as `optimized-casm` checks it. A property that is
  proved for the source holds for the accepted entry points (`HairyCairoChecker/Contract/Calls.lean`). The exit code is 0 if at least one
  entry point is accepted. With `--require` it is 0 only if each entry point with such a name is accepted, and there is one.
* `hc-check optimized-casm <original> <sierra> <casm> <cert> <original-costs> <costs> <signatures> --json`: the
  CASM of an optimized program does what the original Sierra does and never costs more, up to where the original
  runs out of gas (`HairyCairoChecker/Improve/Optimized.lean`).
* `hc-check cyclic-convolution [--full] TARGET N ARTIFACT CERT` checks a benchmark NTT.
* `hc-check gas-limit <sierra> <gas-costs> <limits> --json` checks upper limits for the gas of every
  function (`HairyCairoChecker/Gas/Limit.lean`). `hc bound` writes the limits.
* `hc-check sierra-same <old.sierra.json> <new.sierra.json> <i>:<j>...`: compare function `i` of the
  first program with function `j` of the second one. `same` is proved (`Same.same_sound`): the same
  system calls, replies, ending and data, apart from gas. The exit code is 0 if all are the same, 2
  if one is not decided and 3 on an error. With the word `steady-reads` after the pairs, storage reads
  and questions for the execution info are no part of the comparison, under a premise that the answer
  names. The answer is `same apart from reads` then. With `any-panic-data` the data of a panic may differ, and the
  answer is `same apart from panic data`. With `enough-gas` calls in which a withdrawal of gas fails are left out
  (`Same.same_sound_funded`), and the answer is `same apart from running out of gas`.
* `hc-check sierra-effects <program.sierra.json> <i>...`: the system calls that function `i` can make. That it makes no
  other one is proved (`Effects.never_asks`). The exit code is 0 if all functions have an answer, 2 if one has
  none and 3 on an error.
* `hc-check sierra-declarations <program.sierra.json> [steady-reads] [enough-gas]`: what `sierra-same` takes each libfunc to do.
* `hc-check type-sizes <program.sierra.json>`: the checker's size of every sized type, as a JSON
  object from type id to cells (compared with upstream's by `tools/check_type_sizes.py`).

Exit codes: 0 accepted, 1 rejected, 2 usage or I/O error. -/

open HairyCairoChecker
open Lean (Json)
open HairyCairoSpec.Source.Closed

/-- Parses JSON text or fails with a message. -/
def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- Parses upstream's metadata (`hc-meta/gas/v1`, written by `hc-oracle gas-meta`):
`{"format": "hc-meta/gas/v1", "sierra_sha256": h, "gas": [{"statement": i, "amount": k}, ...]}`.

**OBL-META-BIND.** `sierra_sha256` is the SHA-256 of the Sierra file the metadata was computed
from; it must equal the digest of the Sierra file under check (`sierraDigest`, computed here by
`Sha256.hexDigest` over the bytes read), so metadata for one program cannot be passed off as
another's. -/
def parseMeta (j : Json) (sierraDigest : String) (target : V1.Upstream) : Except String V1.Meta := do
  let fmt ← j.getObjValAs? String "format"
  unless fmt == "hc-meta/gas/v1" do throw s!"metadata format {fmt}, expected hc-meta/gas/v1"
  target.require j "OBL-META-BIND"
  let bound ← match j.getObjValAs? String "sierra_sha256" with
    | .ok h => pure h
    | .error _ => throw "OBL-META-BIND: the gas metadata does not name the SHA-256 of its Sierra \
        program (sierra_sha256)"
  unless bound == sierraDigest do
    throw s!"OBL-META-BIND: the gas metadata is for the Sierra file with SHA-256 {bound}, the \
      program under check has {sierraDigest}"
  let rows ← j.getObjValAs? (Array Json) "gas"
  let gas ← rows.toList.mapM fun r => do
    pure ((← r.getObjValAs? Nat "statement"), (← r.getObjValAs? Nat "amount"))
  unless (gas.map Prod.fst).Nodup do throw "OBL-META-BIND: duplicate statement"
  let usages ← match j.getObjVal? "token_usages" with
    | .error _ => pure []
    | .ok rows => do
      let entries ← rows.getArr?
      entries.toList.mapM fun r => do
        let i ← r.getObjValAs? Nat "statement"
        let u ← r.getObjValAs? (Array Nat) "usages"
        unless (gas.lookup i).isSome && u.size == 7 && u.any (· != 0) do
          throw s!"OBL-META-BIND: invalid builtin counts at statement {i}"
        pure (i, u.toList)
  unless (usages.map Prod.fst).Nodup do throw "OBL-META-BIND: duplicate token row"
  pure { gas, usages }

/-- Decode exactly the bytes that will be hashed into a verification receipt. -/
private def parseBytes (path : System.FilePath) (bytes : ByteArray) : IO Json := do
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"{path}: invalid UTF-8")
  match Json.parse text with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- Read a verifier input once. A receipt never hashes a second read of a mutable file. -/
private def captureJson (path : System.FilePath) : IO (ByteArray × Json) := do
  let bytes ← IO.FS.readBinFile path
  return (bytes, ← parseBytes path bytes)

private def profile : String → Except String Profile
  | "2.22.0" => .ok .cairo222
  | _ => .error "OBL-SRC-PROFILE: expected 2.22.0"

private def checkVersion (j : Json) : Except String Unit := do
  V1.certFields j "Sierra" ["version","type_declarations","libfunc_declarations","statements","funcs"]
  unless (← j.getObjValAs? Nat "version") == 1 do throw "OBL-AUTO-VERSION: expected Sierra JSON v1"
  (LirSierra.typedShape j).mapError fun e => s!"OBL-SIERRA-FORMAT: {e}"

private def observation (j : Json) : Except String (List Bool) := do
  V1.certFields j "observation" ["status","values"] ["entry","resources"]
  unless (← j.getObjValAs? String "status") == "success" do throw "OBL-SRC-RETURN: expected success"
  (← j.getObjValAs? (List String) "values").mapM fun s => do
    match s with
    | "0" => return false
    | "1" => return true
    | _ => throw "OBL-SRC-ABI: expected a canonical Boolean"

private def sourceProbe (version file : String)
    (pair : Option (String × List String × Json × Json)) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile file
  let result : Except String (Bool × Json) := do
    let v ← profile version
    let p ← admitSource v bytes
    let base := [("target", Json.str version), ("source_sha256", Json.str (Sha256.hexDigest bytes)),
      ("production", Json.bool false), ("expected", Lean.toJson p.result)]
    let some (label, options, first, second) := pair
      | return (true, Json.mkObj (("format", .str "hc-check/source-eval/v1") :: base))
    let mode ← match label, options with
      | "strict-compatible", [] => pure Policy.strict
      | "optimised-repriced", [] => pure .repriced
      | _, _ => throw "OBL-SRC-POLICY: unknown policy"
    let a ← (observation first).mapError ("candidate: " ++ ·)
    let b ← (observation second).mapError ("reference: " ++ ·)
    let ok := mode.accept v p a b
    let reason := if a != p.result then "OBL-SRC-VALUE"
      else if label == "optimised-repriced" then "OBL-SRC-RESOURCES"
      else if !ok then "OBL-SRC-COMPAT"
      else "match"
    return (ok, Json.mkObj (base ++ [("format", .str "hc-check/source-compare/v1"),
      ("scope", .str "observations-only"), ("policy", .str label), ("accepted", .bool ok),
      ("reason", .str reason), ("candidate_correct", .bool (a == p.result)),
      ("reference_correct", .bool (b == p.result)), ("agree", .bool (a == b))]))
  match result with
  | .error e => IO.eprintln e; return 1
  | .ok (ok, j) => IO.println j.compress; return if ok then 0 else 1

private def checkLir (lir sierra cert : String) (receipt : Bool) : IO UInt32 := do
  let (lb,l) ← captureJson lir
  let (sb,s) ← captureJson sierra
  let (cb,c) ← captureJson cert
  let lh := Sha256.hexDigest lb
  let sh := Sha256.hexDigest sb
  match LirSierra.check l s c lh sh with
  | .error reason =>
    IO.eprintln s!"{cert}: rejected: {reason}"
    return 1
  | .ok v =>
    let src := v.source
    if receipt then
      IO.println (Json.mkObj [
        ("format", .str "hc-check/lir-sierra/v1"), ("upstream", .str src.upstream.marker),
        ("metered", .bool src.metered), ("lir_sha256", .str lh), ("sierra_sha256", .str sh),
        ("certificate_sha256", .str (Sha256.hexDigest cb)), ("functions", .num src.functions.length),
        ("blocks", .num src.blockCount), ("statements", .num src.rows.size),
        ("fragment", .str "linear-blocks-v1"),
        ("theorem", .str "HairyCairoChecker.LirSierra.backward"),
        ("composition", .str "HairyCairoChecker.LirSierra.check_sound_typed")]).compress
    else
      IO.println s!"{cert}: accepted {src.functions.length} functions, {src.blockCount} blocks, {src.rows.size} statements"
    return 0

/-- A replayable record of complete acceptance. The verifier still needs the actual inputs. -/
private def receiptJson (sierraDigest : String) (casm cert : ByteArray)
    (gasMeta costs : Option (ByteArray × Json)) (r : V1.Report) (compact arithmetic : Bool) : Json :=
  let gas := match gasMeta, costs with
    | some (m, _), some (k, _) => [("mode", Json.str "metered"),
      ("meta_sha256", Json.str (Sha256.hexDigest m)),
      ("costs_sha256", Json.str (Sha256.hexDigest k))]
    | _, _ => [("mode", Json.str "unmetered")]
  Json.mkObj ([
    ("format", Json.str (if arithmetic then "hc-check/sierra-casm-arithmetic/v1"
        else if compact then "hc-check/sierra-casm-products/v1" else "hc-check/sierra-casm/v1")),
    ("scope", Json.str "complete"), ("kernel", Json.bool r.kernel),
    ("proof_scopes", Json.mkObj (r.scopes.map fun (key, n) => (key, Json.num n))),
    ("sierra_sha256", Json.str sierraDigest),
    ("casm_sha256", Json.str (Sha256.hexDigest casm)),
    ("certificate_sha256", Json.str (Sha256.hexDigest cert))] ++ gas)

/-- The range-check segment verdict of a complete acceptance (`Report.rcSegment`, decided by the
kernel's `rcSegmentB`). When `discharged`, `HairyCairoChecker.V1.check_rc` derives every
per-site `range_check` premise in `obligations` from the trusted AIR range-check builtin contract
`HairyCairoChecker.V1.RcAir`, so `open_obligations` (`Report.openUses`, `check_range_open`)
omits them. Otherwise `open_obligations` equals `obligations`. `runtime_return` names the second
trusted assumption, `HairyCairoChecker.V1.RcTail` under its own policy: when `required`
(`Report.rcTail`), the verdict also rests on the `ret` that the runner writes right after the
bytecode. -/
private def rangeSegmentJson (r : V1.Report) : Json :=
  Json.mkObj [("discharged", .bool r.rcSegment),
    ("theorem", .str "HairyCairoChecker.V1.check_rc"),
    ("receipt_theorem", .str "HairyCairoChecker.V1.check_range_open"),
    ("assumption", .str "HairyCairoChecker.V1.RcAir"),
    ("runtime_return", Json.mkObj [("required", .bool r.rcTail),
      ("assumption", .str "HairyCairoChecker.V1.RcTail"),
      ("policy", .str V1.Host.HostId.program_tail.label)]),
    ("open_obligations", .arr (r.openUses.map fun (i,o) => Json.arr #[.num i,.str o.label]).toArray)]

/-- The receipt of a complete acceptance, and the statement of each premise that it counts.
`HairyCairoChecker.V1.check_obligations` ties the list to the checked files, and
`HairyCairoChecker.V1.Report.scope_count` ties it to the counts. A row in `closed` is a premise that
`HairyCairoChecker.V1.Discharge.deferred_discharged` proves inside the model, so nobody has to supply it. A
diagnostic request is not such a row: the proof says that it changes nothing in the program, and nothing
about the output, which is what the premise is about. -/
private def placesJson (backend : Json) (p : V1.Sierra) (md : V1.Meta) (r : V1.Report) : Json :=
  let row (i : Nat) (o : V1.ProofScope) : Json := .arr #[.num i, .str o.label]
  Json.mkObj [("format", .str "hc-check/sierra-casm-places/v1"), ("backend", backend),
    ("premises", .arr (r.uses.map fun (i, o) => row i o).toArray),
    ("closed", .arr ((V1.Discharge.discharges p md r).filterMap fun (i, o, d) =>
      if d == .deferred_paired then some (row i o) else none).toArray)]

/-- What the two memory contracts are: premises about runs of the honest Cairo VM. An
execution that the step relation accepts can break both (`HairyCairoChecker.V1.Adversary`),
so a statement listed as `fresh` under them is discharged for honest runs only. -/
private def contractStatus : String := "assumed for honest Cairo VM runs, not enforced by a proof"

/-- What the arena condition is: a premise about the caller. The program's own code does not
contain the check, so an accepted run of it alone can break the condition
(`HairyCairoChecker.V1.Adversary.dict_read`). -/
private def arenaStatus : String := "assumed of the caller, not enforced by this program"

/-- Everything `HairyCairoSpec.Trust.ArenaCondition` assumes, each line under the name of
its clause. The wrapper's check is one of the clauses, so the name `SEGMENT-ARENA-VALIDATED`
alone would say too little: no run of the check implies `opened`, `field` or `real`.
`tools/check_trust_policy.lean` requires a line for each clause and no other. -/
private def arenaAssumes : List String :=
  [ "field: memory is indexed by field elements",
    "opened: the first arena record has a table below 2^64 and two zero counters",
    "accepted: the wrapper's arena check ran to its exit on the returned arena pointer",
    "real: every arena, dictionary and range-check pointer used and dictionary start is below 2^64",
    "real: the gas counter of each squash and the range-check cells it consumes are below 2^128" ]

/-- What the entry contract is about: the caller's arguments, and the pointers of an honest run. -/
private def entryStatus : String := "assumed of the caller and of honest Cairo VM runs, not enforced by this program"

/-- Every clause of `HairyCairoSpec.Trust.EntryContract`, each line under its name.
`tools/check_trust_policy.lean` requires a line for each clause and no other. -/
private def entryAssumes : List String :=
  [ "count: each array argument the entry function owns has one segment",
    "prior: the caller made these segments before the first step, outside program, stack and code",
    "apart: no two array arguments share a cell",
    "ends: each array ends inside its segment, a whole number of elements after its start",
    "held: every other pointer argument is in the entry frame",
    "arrays: a read through a pointer into an array argument stays in its segment",
    "opened: a read through a pointer into a segment the run allocated stays in that segment",
    "others: a read through any other pointer stays in memory made before the run and off the array arguments" ]

/-- What a run that starts in `f` asks of its caller: the frame cells of each
array it owns, as offsets of the start and end pointers from `fp` with the words
per element, and the offsets of its other pointers. -/
private def entryJson (p : V1.Sierra) (f : V1.SFunc) : Json :=
  let shape := V1.Calls.shapeOf p f
  let int (i : Int) : Json := Json.num i
  .arr #[Json.num (f.id : Nat),
    .arr (shape.arrays.map fun a => Json.arr #[int a.start.offset, int a.stop.offset, Json.num (a.width : Nat)]).toArray,
    .arr (shape.pointers.map fun c => int c.offset).toArray]

/-- The ownership receipt of an accepted program. `verified` is `Own.verifyProgram`;
`program_sound` then gives every live run a placed ledger of first heap accesses.
Without a trusted premise write freshness stays open (`open`). The separate
`contract` field records what the opt-in allocator contract `alloc.segments`
(`HairyCairoSpec.Trust.AllocatorContract`) discharges: when `verified` is true, which is
`Write.contractOk`, `Memory.writes_sound` proves that every allocation of every run is
fresh, non-wrapping and disjoint from the others, and proves the write
obligation of each statement in `fresh` (every `into_box`, `array_new` and
`blake2s`). The contract is stated for the allocation hints at `sites` and the
hints at `makers` (dictionaries, system calls and cheatcodes), both derived
from the artifact. `array_append` stays open there.
The `append` field records what the second opt-in contract `alloc.provenance`
(`HairyCairoSpec.Trust.SegmentProvenance`) adds to `alloc.segments`: when
`verified` is true, which is `Append.appendOk`, `Memory.memory_sound` proves, under both
contracts and in the same run, that every store of every `array_append` in
`fresh` is also to a fresh, non-wrapping, exclusively owned cell.
Both fields carry `contractStatus`.
The `arena` field records what the opt-in condition `arena.validated`
(`HairyCairoSpec.Trust.ArenaCondition`) discharges: when `verified` is true, which is
`Dictionaries.verify`, `Dictionaries.run_sound` proves for every halting run from the
functions in `entries` that each invocation in `sites` is explained by one ledger of
the run's dictionaries. The theorem's other outcome is an execution with an ill-typed
libfunc input (`alternative`). The condition is about the caller (`arenaStatus`), and `assumes` lists all of it.
The `calls` field records what the opt-in condition `alloc.entry`
(`HairyCairoSpec.Trust.EntryContract`) adds to the two memory contracts: when `verified` is
true, which is `Memory.callsOk`, `Memory.calls_sound` proves the append clause also for
arrays that functions pass to each other, for every call site and any recursion.
`entries` lists what a run that starts in each function asks of its caller. -/
private def ownershipJson (p : V1.Sierra) (c : V1.Casm) (t : V1.Cert) (md : V1.Meta) (r : V1.Report) : Json :=
  let nats (xs : List Nat) : Json := .arr (xs.map fun i => Json.num (i : Nat)).toArray
  let sites := V1.Alloc.allocSites c
  Json.mkObj [("format", .str "hc-check/ownership/v8"),
    ("theorem", .str "HairyCairoChecker.V1.Own.program_sound"),
    ("verified", .bool (V1.Own.verifyProgram p c t md r.envs)),
    ("premises", .arr #[.str "segment layout", .str "bounded addresses"]),
    ("open", .arr #[.str "write freshness"]),
    ("writes", nats (V1.Own.writeStatements p c t md)),
    ("contract", Json.mkObj [("id", .str V1.Write.AllocatorId.segments.label),
      ("premise", .str "HairyCairoSpec.Trust.AllocatorContract"),
      ("status", .str contractStatus),
      ("theorem", .str "HairyCairoChecker.V1.Memory.writes_sound"),
      ("discharges", .arr #[.str "write freshness"]),
      ("open", .arr #[.str "array_append provenance"]),
      ("verified", .bool (V1.Write.contractOk p c t md r.envs)),
      ("sites", if let some s := sites then nats (s.map (·.pc)) else .null),
      ("makers", if sites.isSome then nats (V1.Alloc.makerSites c) else .null),
      ("fresh", nats (V1.Write.freshStatements p c t md))]),
    ("append", Json.mkObj [("id", .str V1.Write.AllocatorId.provenance.label),
      ("premise", .str "HairyCairoSpec.Trust.SegmentProvenance"),
      ("status", .str contractStatus),
      ("requires", .arr #[.str V1.Write.AllocatorId.segments.label]),
      ("theorem", .str "HairyCairoChecker.V1.Memory.memory_sound"),
      ("discharges", .arr #[.str "array_append provenance"]),
      ("verified", .bool (V1.Append.appendOk p c t md r.envs)),
      ("fresh", nats (V1.Append.appendStatements p c t md))]),
    ("calls", Json.mkObj [("id", .str V1.Memory.EntryContractId.entry.label),
      ("premise", .str "HairyCairoSpec.Trust.EntryContract"),
      ("status", .str entryStatus),
      ("assumes", .arr (entryAssumes.map Json.str).toArray),
      ("requires", .arr #[.str V1.Write.AllocatorId.segments.label,
        .str V1.Write.AllocatorId.provenance.label]),
      ("theorem", .str "HairyCairoChecker.V1.Memory.calls_sound"),
      ("discharges", .arr #[.str "array_append provenance"]),
      ("verified", .bool (V1.Memory.callsOk p c t md r.envs)),
      ("entries", .arr (p.funcs.map (entryJson p)).toArray),
      ("fresh", nats (V1.Append.appendStatements p c t md))]),
    ("arena", Json.mkObj [("id", .str V1.Dictionaries.ArenaContractId.validated.label),
      ("name", .str "SEGMENT-ARENA-VALIDATED"),
      ("premise", .str "HairyCairoSpec.Trust.ArenaCondition"),
      ("status", .str arenaStatus),
      ("assumes", .arr (arenaAssumes.map Json.str).toArray),
      ("theorem", .str "HairyCairoChecker.V1.Dictionaries.run_sound"),
      ("discharges", .arr #[.str "dictionary identity"]),
      ("alternative", .str "ill-typed execution"),
      ("verified", .bool (V1.Dictionaries.verify p c t md r.envs)),
      ("entries", nats ((V1.Dictionaries.entries p).map (·.id))),
      ("sites", nats (V1.Dictionaries.sites p md))])]

private def readWord (s : String) : Except String HairyCairoSpec.Felt := do
  let some n := s.toNat? | throw "OBL-AUTO-RUN: invalid memory word"
  if h : n < HairyCairoSpec.PRIME then
    if toString n == s then return ⟨n, h⟩
  throw "OBL-AUTO-RUN: noncanonical memory word"

private def readExecution (j : Json) (sh ch th : String) :
    Except String (Array HairyCairoSpec.Felt × Nat × Option Nat × List HairyCairoSpec.Sierra.Value) := do
  let format ← j.getObjValAs? String "format"
  let opened := format == "hc-execution/open/v1"
  let fields := if opened then ["sierra_sha256","certificate_sha256","function_id","args"] else []
  V1.certFields j "execution" (["format","casm_sha256","steps","memory"] ++ fields)
  unless (opened || format == "hc-execution/closed/v1") && (← j.getObjValAs? String "casm_sha256") == ch do
    throw "OBL-AUTO-RUN: wrong witness format or CASM binding"
  let steps ← j.getObjValAs? Nat "steps"
  let raw ← j.getObjValAs? (Array String) "memory"
  unless steps ≤ 4096 && raw.size ≤ 65536 do throw "OBL-AUTO-RUN: replay limit"
  let image ← raw.mapM readWord
  unless opened do return (image, steps, none, [])
  unless (← j.getObjValAs? String "sierra_sha256") == sh &&
      (← j.getObjValAs? String "certificate_sha256") == th do throw "OBL-AUTO-RUN: input binding"
  let args ← j.getObjValAs? (List (List String)) "args"
  if args.isEmpty then throw "OBL-AUTO-RUN: expected open arguments"
  return (image, steps, some (← j.getObjValAs? Nat "function_id"), ← args.mapM (·.mapM readWord))

-- A signed immediate stays signed in the backend input. The relocated
-- memory contains its canonical field value. Opcodes stay nonnegative.
-- Instruction boundaries are checked even when a path skips the instruction.
private def executionLayout (j : Json) (c : V1.Casm) (signedImmediates := false)
    (codeSize : Nat := c.bytecode.size) : Except String Unit := do
  unless 0 < c.bytecode.size && c.bytecode.size ≤ 65533 do throw "invalid code length"
  for raw in ← V1.getList j "bytecode", n in c.bytecode, k in [:c.bytecode.size] do
    unless raw == .str (toString n) && n < HairyCairoSpec.PRIME &&
        (0 ≤ n || (signedImmediates && -(HairyCairoSpec.PRIME : Int) < n)) do
      throw s!"noncanonical word at pc {k}: {raw.compress}"
  let mut pc := 0
  for row in ← V1.getList j "instructions" do
    V1.certFields row "CASM instruction" ["pc","size","hints"] ["text"]
    if let .ok s := row.getObjVal? "text" then
      let _ ← s.getStr?
    let some w := c.bytecode[pc]? | throw "instruction outside code"
    if w < 0 then throw s!"negative opcode at pc {pc}: {w}"
    let some i := HairyCairoSpec.Casm.decode w.toNat | throw "invalid instruction"
    unless (← row.getObjValAs? Nat "pc") == pc && (← row.getObjValAs? Nat "size") == i.size do
      throw "instruction boundaries differ"
    pc := pc + i.size
  -- A complete backend proof independently reconstructs the constant
  -- segment after codeSize. The execution-only callers require pure text.
  unless pc == codeSize && codeSize ≤ c.bytecode.size do throw "incomplete instruction list"

-- A consumer supplies the source name and numerical target id independently.
-- Debug names, path names and artifact digests never select a proof.
private def readProduct (version fid sierra casm cert : String)
    (lowered : Option (String × String)) :
    IO (Json × Except String (Source.Infer.Product × List (String × Json))) := do
  let (sb,sj) ← captureJson sierra
  let (cb,cj) ← captureJson casm
  let (tb,tj) ← captureJson cert
  let lir ← lowered.mapM fun (l,w) => do pure (← captureJson l, ← captureJson w)
  let sh := Sha256.hexDigest sb
  return (sj, do
    let v := Source.Translation.target (← profile version)
    let some id := fid.toNat? | throw "expected numeric Sierra function id"
    checkVersion sj
    V1.certFields cj "CASM" ["bytecode","instructions"] ["producer"]
    let c ← V1.Casm.parse cj
    let t ← V1.Cert.parse tj
    unless t.upstream == v && c.upstream.all (· == v) do throw "profile mismatch"
    executionLayout cj c true t.codeSize
    let (p,extra) ← match lir with
      | none => pure (← V1.Sierra.parse sj, [])
      | some ((lb,lj),(wb,wj)) => do
        let lh := Sha256.hexDigest lb
        let tr ← LirSierra.check lj sj wj lh sh
        unless tr.source.upstream == v && !tr.source.metered do throw "LIR profile or gas mismatch"
        pure (tr.target,[("lir_sha256",Json.str lh),("lir_certificate_sha256",Json.str (Sha256.hexDigest wb))])
    let [f] := p.funcs.filter (·.id == id) | throw "expected one function with requested id"
    let md : V1.Meta := { gas := ← Gas.amountRows p (fun _ => pure 0) }
    let ⟨r,h⟩ ← V1.Automatic.attach (V1.Automatic.check p c t md)
    unless t.complete && r.kernel && r.uncertified.isEmpty do throw "incomplete backend"
    return (⟨p,c,t,md,r,f,h⟩,extra ++ [
      ("upstream",.str v.marker),("function_id",.num id),
      ("execution",.str "constructed-through-ret"),("soundness",.str "Automatic.Run"),
      ("backend",receiptJson sh cb tb none none r false false)]))

/-- Pairs the functions of a file with the functions of a Sierra program. This is a check of names only. -/
private def checkNames (source sierra : String) (home : Option String) : IO UInt32 := do
  let src ← IO.FS.readBinFile source
  let (bytes, j) ← captureJson sierra
  match Source.Pairing.pair src j home with
  | .ok t =>
    IO.println (t.json.mergeObj (Json.mkObj [("source_sha256", .str (Sha256.hexDigest src)),
      ("sierra_sha256", .str (Sha256.hexDigest bytes))])).compress
    return 0
  | .error e => IO.eprintln s!"rejected: {Source.Pairing.refusal}{e}"; return 1

/-- Checks a Cairo file against a Sierra program. One with a gas counter needs its costs. -/
private def checkSourceSierra (source sierra : String) (costs : Option String)
    (unmetered : ByteArray → Json → Except String Json :=
      fun src j => (V1.SourceSierra.accept src j).map (·.json)) : IO UInt32 := do
  let src ← IO.FS.readBinFile source
  let (bytes, sierra) ← captureJson sierra
  let digest := Sha256.hexDigest bytes
  let digests := [("source_sha256", Json.str (Sha256.hexDigest src)), ("sierra_sha256", Json.str digest)]
  let costs ← costs.mapM readJson
  let result : Except String Json := match costs with
    | none => unmetered src sierra
    | some k => do
      V1.SourceSierra.acceptMetered src sierra (← Gas.Costs.parse k .cairo222) digest
  match result with
  | .ok j => IO.println (j.mergeObj (Json.mkObj digests)).compress; return 0
  | .error e =>
    IO.println (Json.mkObj ([("result", .str "refused"), ("reason", .str e)] ++ digests)).compress
    return 1

/-- Checks a Cairo file against a compiled program down to its CASM. -/
private def checkSourceCasm (metered : Bool) (source sierra casm cert costs : String) :
    IO UInt32 := do
  let src ← IO.FS.readBinFile source
  let (sb, s) ← captureJson sierra
  let (cb, c) ← captureJson casm
  let (t, k) := (← readJson cert, ← readJson costs)
  let digest := Sha256.hexDigest sb
  let digests := [("source_sha256", Json.str (Sha256.hexDigest src)), ("sierra_sha256", Json.str digest),
    ("casm_sha256", Json.str (Sha256.hexDigest cb))]
  let result : Except String Json := do
    let p ← V1.Sierra.parse s
    let cert ← V1.Cert.parse t
    let (table, roles) ← V1.SourceSierra.suggested src s
    let costs ← Gas.Costs.parse k cert.upstream
    if metered && V1.SourceSierra.counted p then
      return (← V1.SourceSierra.acceptWholeMetered src p costs (← V1.Casm.parse c) cert digest
        table roles).json
    return (← V1.SourceSierra.acceptEvery src p costs (← V1.Casm.parse c) cert digest table roles).json
  match result with
  | .ok j => IO.println (j.mergeObj (Json.mkObj digests)).compress; return 0
  | .error e =>
    IO.println (Json.mkObj ([("result", .str "refused"), ("reason", .str e)] ++ digests)).compress
    return 1

/-- The external entry points and the constructor in a table of entry points. The theorem about calls that end is not about L1 handlers.
A table can list them, as `hc certify` does, and then their rows must be readable. Older tables have no such list. -/
private def callTables (entries : Json) : Except String (List V1.Starknet.Point × List V1.Starknet.Point) := do
  unless (entries.getObjVal? "l1_handler").isOk do return ← V1.Starknet.tables entries
  let (external, constructor, _) ← V1.Contract.tables entries
  return (external, constructor)

/-- Checks every entry point of a contract class. The answer has one row for each, with the premises of its
theorem or the reason against it. It is accepted if one row is. -/
private def checkClass (sierra casm cert costs entries : String) : IO UInt32 := do
  let (sb, s) ← captureJson sierra
  let (cb, c) ← captureJson casm
  let (tb, t) ← captureJson cert
  let (kb, k) ← captureJson costs
  let (eb, e) ← captureJson entries
  let digest := Sha256.hexDigest sb
  let result : Except String (Nat × Bool × Json) := do
    let p ← V1.Sierra.parse s
    let cert ← V1.Cert.parse t
    let table ← Gas.Costs.parse k cert.upstream
    unless table.sierraSha256 == digest do throw "OBL-COST-BIND: the gas costs belong to another Sierra program"
    let (external, constructor) ← callTables e
    V1.Starknet.answer p (← V1.Casm.parse c) cert table external constructor
  let (accepted, whole, rows, reason) := match result with
    | .ok (n, whole, rows) => (n != 0, whole, rows, if n != 0 then [] else ["no entry point is accepted"])
    | .error why => (false, false, .arr #[], [why])
  IO.println (Json.mkObj (reason.map (("reason", .str ·)) ++ [
    ("format", .str "hc-check/finished-calls/v1"), ("upstream", .str V1.Upstream.cairo222.marker),
    ("result", .str (if accepted then "accepted" else "refused")),
    ("scope", .str (if whole then "every-entry-point" else "accepted-entry-points")), ("entries", rows),
    ("theorem", .str "HairyCairoChecker.V1.Starknet.Certified.within"), ("production", .bool false),
    ("sierra_sha256", .str digest), ("casm_sha256", .str (Sha256.hexDigest cb)),
    ("certificate_sha256", .str (Sha256.hexDigest tb)), ("costs_sha256", .str (Sha256.hexDigest kb)),
    ("entries_sha256", .str (Sha256.hexDigest eb))])).compress
  return if accepted then 0 else 1

/-- What `contract-source` is asked about, besides the files of the class. -/
private structure SourceQuery where
  /-- The contract, if the file has several. -/
  name : Option String := none
  /-- The module of the first file. -/
  home : Option String := none
  /-- Other files with their modules. -/
  modules : List (String × String) := []
  /-- The files of the class that the official compiler makes from the same source. -/
  official : Option (List String) := none
  /-- The program from which the class was optimized: its Sierra and gas costs, and the types of the libfuncs. -/
  original : Option (String × String × String) := none
  /-- Entry points that must be accepted. -/
  needs : List String := []

/-- The options behind the files of `contract-source`. -/
private def sourceQuery (q : SourceQuery) : List String → Option SourceQuery
  | ["--json"] => some { q with modules := q.modules.reverse, needs := q.needs.reverse }
  | "--contract" :: x :: rest => if q.name.isNone then sourceQuery { q with name := some x } rest else none
  | "--at" :: x :: rest => if q.home.isNone then sourceQuery { q with home := some x } rest else none
  | "--require" :: x :: rest => sourceQuery { q with needs := x :: q.needs } rest
  | "--module" :: x :: file :: rest => sourceQuery { q with modules := (x, file) :: q.modules } rest
  | "--official" :: a :: b :: c :: d :: e :: rest =>
      if q.official.isNone then sourceQuery { q with official := some [a, b, c, d, e] } rest else none
  | "--original" :: a :: b :: c :: rest =>
      if q.original.isNone then sourceQuery { q with original := some (a, b, c) } rest else none
  | _ => none

/-- The program from which a class was optimized, and the digests of its files. -/
private structure OriginalProgram where
  /-- The Sierra program. -/
  sierra : Json
  /-- The gas costs of its libfuncs. -/
  costs : Json
  /-- The types of the libfuncs of the optimized program. -/
  signatures : Json
  /-- The digest of the Sierra file. -/
  digest : String
  /-- The digests for the receipt. -/
  digests : List (String × Json)

private def OriginalProgram.read (sierra costs signatures : String) : IO OriginalProgram := do
  let (sb, s) ← captureJson sierra
  let (kb, k) ← captureJson costs
  let (gb, g) ← captureJson signatures
  let digest := Sha256.hexDigest
  return ⟨s, k, g, digest sb, [("original_sierra_sha256", .str (digest sb)), ("original_costs_sha256", .str (digest kb)),
    ("signatures_sha256", .str (digest gb))]⟩

/-- What one class is found to do. -/
private structure ClassAnswer where
  /-- The entry points. -/
  verdict : Except String V1.Contract.Verdict
  /-- The comparison with the original program, if it ran. It is about the same Sierra, CASM, certificate and costs. -/
  original : Option (Except String Json)
  /-- The digests of the files of the class. -/
  digests : List (String × Json)

/-- The answer about one class. -/
private def sourceVerdict (q : SourceQuery) (files : List (String × ByteArray)) (sierra casm cert costs entries : String)
    (original : Option OriginalProgram := none) : IO ClassAnswer := do
  let (sb, s) ← captureJson sierra
  let (cb, c) ← captureJson casm
  let (tb, t) ← captureJson cert
  let (kb, k) ← captureJson costs
  let (eb, e) ← captureJson entries
  let digest := Sha256.hexDigest sb
  let result : Except String (V1.Contract.Verdict × Option (Except String Json)) := do
    let p ← V1.Sierra.parse s
    let cert ← V1.Cert.parse t
    let table ← Gas.Costs.parse k cert.upstream
    unless table.sierraSha256 == digest do throw "OBL-COST-BIND: the gas costs belong to another Sierra program"
    let (external, constructor, handlers) ← V1.Contract.tables e
    let casm ← V1.Casm.parse c
    let v ← V1.Contract.answerSource q.name (files.map fun (m, x) => (m.splitOn "::", x)) p casm cert table external constructor handlers
    let compared := original.map fun o => do
      let ⟨x, _⟩ ← Improve.accept (← V1.Sierra.parse o.sierra) p (← Gas.Costs.parse o.costs cert.upstream) table o.digest digest
        (← Improve.Signature.table o.signatures) casm cert
      return x.toJson
    return (compared.elim v v.compared, compared)
  let hash (name : String) (b : ByteArray) := (name, Json.str (Sha256.hexDigest b))
  return ⟨result.map (·.1), result.toOption.bind (·.2),
    [("sierra_sha256", .str digest), hash "casm_sha256" cb, hash "certificate_sha256" tb, hash "costs_sha256" kb,
      hash "entries_sha256" eb]⟩

/-- What the comparison with the original program adds. -/
private def originalText : String :=
  "Under the premises of this theorem, the CASM of this class also does what the original Sierra does and never costs more, up to \
where the original runs out of gas. What is said about the source does not depend on this. The comparison goes by function ids and does not look at the entry points of the original class."

/-- What the theorems about properties say. -/
private def propertiesText : String :=
  "At each accepted entry point, and under the premises in its row, a property that is proved for the source holds for every finished call \
of the CASM. That the text of the source means what our reader says is tested and not proved."

/-- The entry points that a source does not have, as JSON. -/
private def notInSource (v : V1.Contract.Verdict) : Json :=
  .arr (v.extra.map fun (k, x) => .mkObj [("kind", .str k), ("selector", .str x)]).toArray

/-- Compares the entry points of a contract in Cairo with a compiled class. It is accepted if one entry point is accepted
down to CASM, and with `--official` also for the second class. `--require` names entry points that must be accepted.
With `--original` the class must also fit the program from which it was optimized. -/
private def checkContract (q : SourceQuery) (source sierra casm cert costs entries : String) : IO UInt32 := do
  let files ← ((q.home.getD "crate", source) :: q.modules).mapM fun (m, file) => return (m, ← IO.FS.readBinFile file)
  let original ← q.original.mapM fun (s, k, g) => OriginalProgram.read s k g
  let ⟨first, compared, digests⟩ ← sourceVerdict q files sierra casm cert costs entries original
  let second ← match q.official with
    | some [a, b, c, d, e] => some <$> sourceVerdict q files a b c d e
    | _ => pure none
  let result := second.elim first fun w => first.map (·.crossed w.verdict)
  let paths : List (List String × ByteArray) := files.map fun (m, x) => (m.splitOn "::", x)
  let (v, reason) : V1.Contract.Verdict × List String := match result with
    | .ok v =>
      let v := v.summarized q.name paths fun a => (V1.Contract.OpenZeppelin.summaryOf a).map fun k => k.name
      (v, match v.accepted, v.missing q.needs with
        | 0, _ => ["no entry point is accepted"]
        | _, [] => []
        | _, names => [s!"required and not accepted: {", ".intercalate names}"])
    | .error why => (⟨false, [], [], []⟩, [why])
  let cross := match second with
    | none => []
    | some w => w.digests ++ match w.verdict with
      | .ok w => [("not_in_source", notInSource w)]
      | .error why => [("reason", .str why)]
  -- Only with `--original`.
  let comparison : List (String × Json) := match original with
    | some o => [("original", (match compared with
        | some (.ok x) => x.mergeObj (.mkObj [("result", .str "accepted"), ("meaning", .str originalText)])
        | some (.error why) => .mkObj [("result", .str "refused"), ("reason", .str why)]
        | none => .mkObj [("result", .str "not-run")]).mergeObj (.mkObj o.digests))]
    | none => []
  let accepted := reason.isEmpty
  let properties : List (String × Json) := if accepted then [("properties", .mkObj [("theorem", .str (toString ``V1.Contract.Link.carry)),
    ("summaries", .str (toString ``V1.Contract.OpenZeppelin.summarized)), ("meaning", .str propertiesText)])] else []
  let required : List (String × Json) := if q.needs.isEmpty then [] else [("required", Lean.toJson q.needs)]
  let modules := files.map fun (m, x) => (m, Json.str (Sha256.hexDigest x))
  IO.println (Json.mkObj (reason.map (("reason", .str ·)) ++ [
    ("format", .str "hc-check/contract-source/v1"), ("upstream", .str V1.Upstream.cairo222.marker),
    ("result", .str (if accepted then "accepted" else "refused")),
    ("scope", .str (if v.whole then "every-entry-point" else "accepted-entry-points")), ("entries", .arr (v.rows.map (·.json)).toArray),
    ("not_in_source", notInSource v),
    ("cross_check", .mkObj ([("ran", .bool second.isSome), ("meaning", .str (V1.Contract.crossText second.isSome))] ++ cross)),
    ("limits", .mkObj ((V1.Contract.limits ++ [V1.Contract.entriesLimit]).map fun (k, x) => (k, .str x))),
    ("unread", .mkObj (v.unread.map fun (x, r) => (x, .str r))), ("theorem", .str "HairyCairoChecker.V1.Contract.follows"), ("production", .bool false),
    ("source_sha256", .mkObj modules)] ++ properties ++ required ++ comparison ++ digests)).compress
  return if accepted then 0 else 1

/-- Reports what the steps from a Cairo file to CASM miss. No claim. -/
private def sourceGaps (source : String) (program : Option (String × Option String))
    (target : Option (String × String)) : IO UInt32 := do
  let reader := V1.SourceSierra.readerGap (← IO.FS.readBinFile source)
  let mut fields := [("reader", reader)]
  if let some (sierra, costs) := program then
    let digest := Sha256.hexDigest (← IO.FS.readBinFile sierra)
    let p ← IO.ofExcept (V1.Sierra.parse (← readJson sierra))
    let table ← costs.mapM fun path => do
      let k ← readJson path
      IO.ofExcept (do Gas.Costs.parse k (← V1.Upstream.parse k))
    fields := fields ++ [("steps", ← IO.ofExcept (V1.SourceSierra.gaps p table))]
    if let (some table, some (casm, cert)) := (table, target) then
      let c ← IO.ofExcept (V1.Casm.parse (← readJson casm))
      let t ← IO.ofExcept (V1.Cert.parse (← readJson cert))
      fields := fields ++ [("gates", V1.SourceSierra.gates p table c t digest)]
  IO.println (Json.mkObj fields).compress
  return 0

private def checkDerived (version fid sierra casm cert : String) (source : Option (String × String))
    (lowered : Option (String × String)) : IO UInt32 := do
  let src ← source.mapM fun (path,name) => do pure (← IO.FS.readBinFile path,name)
  let (sj,product) ← readProduct version fid sierra casm cert lowered
  let result : Except String Json := do
    let (a,extra) ← product
    let f := a.f
    let h := a.accepted
    let scope : Except String (Nat × List (String × Json)) := do
      match src with
      | none =>
        let proof ← Source.Infer.sierra h f
        return (proof.val,[("scope",.str "all-admissible-sierra-inputs")])
      | some (bytes,name) =>
        let proof ← Source.Infer.derive h f bytes name
        return (proof.val,[("scope",.str "all-source-field-inputs"),("entry",.str name),
          ("source_sha256",.str (Sha256.hexDigest bytes))])
    let (nodes,fields) ← scope.mapError fun e => s!"statement {f.entry}: {e}"
    if let some (bytes,name) := src then
      Source.Pairing.selects bytes sj ((← HairyCairoSpec.Source.FieldProgram.readAll bytes).map Prod.fst) name
        (a.p.funcs.findIdx (·.id == f.id))
    return Json.mkObj (fields ++ extra ++ [
      ("format",.str "hc-check/derived/v1"),("search_nodes",.num nodes),("production",.bool false)])
  match result with
  | .ok j => IO.println j.compress; return 0
  | .error e =>
    IO.eprintln (Json.mkObj [("scope",.str "refused"),("function",.str fid),
      ("entry",.str (source.map Prod.snd |>.getD fid)),("obligation",.str e)]).compress
    return 1

private def compareSourceProducts (whole : Bool) (version path entry policy lhs left rhs right : String) :
    IO UInt32 := do
  let bytes ← IO.FS.readBinFile path
  let load := fun id (dir : String) => Prod.snd <$> readProduct version id (dir ++ "/sierra.json")
    (dir ++ "/casm.json") (dir ++ "/cert.json") (some (dir ++ "/lir.json",dir ++ "/lir-cert.json"))
  let baseline ← load lhs left
  let candidate ← load rhs right
  let describe := fun (fields : List (String × Json)) (res : Source.Infer.Cover × Nat) =>
    let (lo,hi) := res.1.bounds
    Json.mkObj (fields ++ [("search_nodes",.num res.2),("min_steps",.num lo),("max_steps",.num hi)])
  let result : Except String Json := do
    let mode : Source.Infer.Policy ← match policy with
      | "equivalent" => pure .equivalent
      | "non-increasing" => pure .nonIncreasing
      | "strict" => pure .strict
      | _ => throw "unknown step policy"
    let (a,x) ← baseline.mapError ("baseline: " ++ ·)
    let (b,y) ← candidate.mapError ("candidate: " ++ ·)
    let common := [("format",Json.str "hc-check/products/v1"),
      ("source_sha256",.str (Sha256.hexDigest bytes)),("policy",.str policy),
      ("metric",.str "constructed-vm-steps-including-ret"),("production",.bool false)]
    if whole then
      let ⟨rows,_⟩ ← Source.Infer.compareAll a b bytes mode
      let table := rows.map fun (name,i,l,r) => Json.mkObj [
        ("entry",.str name),("function_id",.num i),
        ("baseline",describe [] l),("candidate",describe [] r)]
      let backend := fun (fields : List (String × Json)) =>
        Json.mkObj (fields.filter (·.1 != "function_id"))
      return Json.mkObj (common ++ [("scope",.str "all-declarations-all-field-inputs"),
        ("entries",.arr table.toArray),("baseline",backend x),("candidate",backend y)])
    let ⟨(l,r),_⟩ ← Source.Infer.compareProducts a b bytes entry mode
    return Json.mkObj (common ++ [("scope",.str "all-source-field-inputs"),("entry",.str entry),
      ("baseline",describe x l),("candidate",describe y r)])
  match result with
  | .ok j => IO.println j.compress; return 0
  | .error e =>
    IO.eprintln (Json.mkObj [("scope",.str "refused"),("entry",.str entry),("obligation",.str e)]).compress
    return 1

-- The unmetered and metered proof families use the same input reader.
private def checkExactSource (version source sierra casm cert : String)
    (pricing lowered : Option (String × String)) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile source
  let (sb, sj) ← captureJson sierra
  let (cb, cj) ← captureJson casm
  let (tb, tj) ← captureJson cert
  let gas ← pricing.mapM fun (m, k) => do pure (← captureJson m, ← captureJson k)
  let lir ← lowered.mapM fun (l, w) => do pure (← captureJson l, ← captureJson w)
  let sh := Sha256.hexDigest sb
  let result : Except String Json := do
    let v := Source.Translation.target (← profile version)
    checkVersion sj
    V1.certFields cj "CASM" ["bytecode","instructions"] ["producer"]
    let c ← V1.Casm.parse cj
    (executionLayout cj c gas.isSome).mapError fun e => s!"OBL-AUTO-CASM: {e}"
    let t ← V1.Cert.parse tj
    let render := fun (p : V1.Sierra) (r : V1.Report) (fields : List (String × Json)) =>
      let route := match lir with
        | none => [("route", Json.str "sierra")]
        | some ((lb, _), (wb, _)) =>
          [("route", .str "lir-sierra"), ("lir_sha256", .str (Sha256.hexDigest lb)),
           ("lir_certificate_sha256", .str (Sha256.hexDigest wb)),
           ("composition", .str (if gas.isSome then "HairyCairoChecker.Source.Metered.lowered"
             else "HairyCairoChecker.Source.AddTranslation.Verified.lir"))]
      Json.mkObj (route ++ fields ++ [
        ("scope", .str "exact-source-all-entries"), ("source_sha256", .str (Sha256.hexDigest bytes)),
        ("upstream", .str v.marker), ("functions", .num p.funcs.length), ("statements", .num p.stmts.size),
        ("sierra", .str "total-unique-on-admissible-inputs"), ("universal_scope", .str "Automatic.Run"),
        ("execution", .str "all-source-inputs-through-ret"),
        ("backend", receiptJson sh cb tb (gas.map Prod.fst) (gas.map Prod.snd) r false false),
        ("compatibility", .str "not-assessed"), ("producer_provenance", .str "not-attested"),
        ("production", .bool false)])
    let some (m, k) := gas | do
      let bits ← Source.AddTranslation.width bytes
      let openAdd := fun (p : V1.Sierra) (a : Source.AddTranslation.Verified v bits bytes p c t) => do
        Source.Pairing.inOrder bytes sj
        unless t.complete && a.r.kernel && a.r.uncertified.isEmpty &&
            a.r.uses == [(a.f.entry, V1.ProofScope.range_check)] do
          throw "OBL-SRC-SCOPE: incomplete proof or unexpected addition proof scopes"
        return render p a.r [("format", .str "hc-check/source-open/v1"), ("bits", .num bits),
          ("program", .str "overflowing_add"), ("function_id", .num a.f.id),
          ("theorem", .str "HairyCairoChecker.Source.AddTranslation.Verified.preserves")]
      match lir with
      | none =>
        let p ← V1.Sierra.parse sj
        let a ← (Source.AddTranslation.reference v bits bytes p c t).mapError
          fun msg => s!"OBL-SRC-TRANSLATION: {msg}"
        openAdd p a
      | some ((lb, lj), (_, wj)) =>
        let ⟨tr, a, _⟩ ← (Source.AddTranslation.native v bits bytes lj sj wj (Sha256.hexDigest lb) sh c t).mapError
          fun msg => s!"OBL-SRC-TRANSLATION: {msg}"
        openAdd tr.target a
    let metered := fun (p : V1.Sierra) (proof : Source.Metered.Receipt v bytes p c t sj m.2 k.2 sh) => do
      let b := proof.checked
      let ⟨calls,_⟩ ← (Source.Invocations.certify b).mapError fun e => s!"OBL-SRC-INVOCATION: {e}"
      -- The theorem numbers the functions as the file does. A stored file has no reader that lists them.
      let names ← match b.kind with
        | .derived .felt _ => (HairyCairoSpec.Source.Core.read bytes).map fun ds => some (ds.map Prod.fst)
        | .derived .int _ => (HairyCairoSpec.Source.Core.Int.read bytes).map fun ds => some (ds.map Prod.fst)
        | _ => pure none
      Source.Pairing.inOrder bytes sj names
      return render p (Source.Metered.report b.kind b.binding) ([
        ("format", .str "hc-check/source-metered/v2"), ("program", .str b.kind.name),
        ("direct_calls", .arr (calls.map fun (i,j) => Json.arr #[.num i, .num j]).toArray),
        ("every_invocation", .bool true),
        ("metering", .str b.kind.metering),
        ("theorem", .str "HairyCairoChecker.Source.Invocations.sound")] ++
        (b.kind.model?.map fun m => ("source_model", Json.str m)).toList)
    match lir with
    | none =>
      let ⟨p, parsed⟩ ← V1.Automatic.attach (V1.Sierra.parse sj)
      if label : c.upstream = some v then
        let proof ← Source.Metered.check v bytes p c t sj m.2 k.2 sh parsed (.pinned label)
        metered p proof
      else throw "OBL-SRC-PROFILE: expected reference CASM for the requested release"
    | some ((lb, lj), (_, wj)) =>
      let lh := Sha256.hexDigest lb
      let ⟨tr, replay⟩ ← V1.Automatic.attach (LirSierra.check lj sj wj lh sh)
      if h : tr.source.upstream = v ∧ tr.source.metered = true ∧ c.upstream = none then
        let proof ← Source.Metered.check v bytes tr.target c t sj m.2 k.2 sh
          (LirSierra.target_parsed replay) (.placed replay rfl h.1 h.2.1 h.2.2)
        metered tr.target proof
      else throw "OBL-SRC-PROFILE: expected metered LIR and native CASM for the requested release"
  match result with
  | .error reason => IO.eprintln s!"rejected: {reason}"; return 1
  | .ok j => IO.println j.compress; return 0

private def checkExecution (sierra casm cert execution : String)
    (source : Option (String × String)) (lowered : Option (String × String))
    (trace := false) (expected : Option Json := none) : IO UInt32 := do
  let input ← source.mapM fun (v, file) => do pure (v, ← IO.FS.readBinFile file)
  let (sb, sj) ← captureJson sierra
  let (cb, cj) ← captureJson casm
  let (tb, tj) ← captureJson cert
  let (wb, wj) ← captureJson execution
  let lir ← lowered.mapM fun (l,k) => do pure (← captureJson l, ← captureJson k)
  let sh := Sha256.hexDigest sb
  let result : Except String Json := do
    checkVersion sj
    V1.certFields cj "CASM" ["bytecode","instructions"] ["producer"]
    let c ← V1.Casm.parse cj
    let opened := input.isNone && (wj.getObjValAs? String "format").toOption == some "hc-execution/open/v1"
    (executionLayout cj c opened).mapError fun e => s!"OBL-AUTO-CASM: {e}"
    let t ← V1.Cert.parse tj
    let (image, steps, fid, args) ← readExecution wj sh (Sha256.hexDigest cb) (Sha256.hexDigest tb)
    if input.isSome && fid.isSome then throw "OBL-SRC-SCOPE: expected a closed execution"
    if (trace || expected.isSome) && fid.isNone then throw "OBL-AUTO-TRACE: expected an open execution"
    let offset := c.bytecode.size + args.flatten.length + 1
    let sentinel := image[offset]?
    unless image[0]? == some 0 && image[offset+1]? == sentinel &&
        sentinel.any (fun a => if fid.isSome then offset + 2 ≤ a.val && a.val ≤ image.size
          else a.val == image.size) do throw "OBL-AUTO-RUN: noncanonical relocated image"
    -- Explain a signed load mismatch before the general load test. The
    -- typed checker below still verifies every word against the original CASM.
    if fid.isSome then
      for n in c.bytecode, k in [:c.bytecode.size] do
        if n < 0 then
          let expected := HairyCairoSpec.Felt.ofInt n
          unless image[1+k]? == some expected do
            throw s!"OBL-AUTO-RUN: pc {k-1}, signed immediate {n} at word {k}, expected {expected.val} at address {1+k}"
    let (p, extra) ← match lir with
      | none => pure (← V1.Sierra.parse sj, [])
      | some ((lb,lj),(kb,kj)) => do
        let lh := Sha256.hexDigest lb
        let tr ← LirSierra.check lj sj kj lh sh
        unless tr.source.upstream == t.upstream && !tr.source.metered do
          throw "OBL-SRC-PROFILE: LIR profile or gas mode differs"
        pure (tr.target, [("lir_sha256", Json.str lh), ("lir_certificate_sha256", Json.str (Sha256.hexDigest kb))])
    let (r, fields) ← match input with
      | none => do
        let [f] := p.funcs.filter (fun f => fid.all (· == f.id)) | throw "OBL-AUTO-RUN: expected one function"
        let ⟨vs,accepted⟩ ← V1.Automatic.attach (V1.Automatic.checkRun p c t {} f image steps args)
        let report ← V1.Automatic.check p c t {}
        let observation ← if trace || expected.isSome then do
          let ⟨path,_⟩ ← V1.Automatic.Projection.record accepted
          let checked := path.receipt image
          if let some file := expected then
            let claim ← V1.Automatic.TraceReceipt.read file
            let _ ← checked.compare claim
          pure [("trace",checked.json)]
        else pure []
        let tag := if fid.isSome then
            [("format", Json.str "hc-check/sierra-casm-run-open/v1"), ("scope", .str "open-backend"),
             ("function_id", .num f.id), ("arguments", Lean.toJson (args.map (·.map (toString ·.val))))]
          else [("format", Json.str "hc-check/sierra-casm-run/v1"), ("scope", .str "closed-backend")]
        pure (report, tag ++ [("values", Lean.toJson (vs.flatten.map (toString ·.val)))] ++ observation)
      | some (version, bytes) => do
        let e ← Source.Translation.complete (← profile version) bytes p c t image steps
        Source.Pairing.inOrder bytes sj
        pure (e.report, [("format", Json.str "hc-check/source-closed/v1"),
          ("scope", Json.str "closed-comparisons"), ("source_sha256", Json.str (Sha256.hexDigest bytes)),
          ("compatibility", Json.str "not-assessed"), ("producer_provenance", Json.str "not-attested"),
          ("result", Lean.toJson e.src.result)])
    unless t.complete && r.kernel && r.uncertified.isEmpty do throw "OBL-COMPLETE: missing kernel proof"
    return Json.mkObj (fields ++ extra ++ [("upstream", .str t.upstream.marker),
      ("execution_sha256", .str (Sha256.hexDigest wb)), ("steps_including_ret", Lean.toJson (steps + 1)),
      ("backend", receiptJson sh cb tb none none r false false), ("production", .bool false),
      ("universal_scope", .str "Automatic.Run"),
      ("execution", .str (if fid.isSome then "open-vm-with-ret" else "closed-vm-with-ret"))])
  match result with
  | .error reason => IO.eprintln s!"rejected: {reason}"; return 1
  | .ok j => IO.println j.compress; return 0

/-- The stock backend can additionally report exactly one stronger analysis. -/
inductive Analysis where
  /-- Check only the selected backend guarantees. -/
  | backend
  /-- All functions have a unique raw return for each admissible input. -/
  | typed
  /-- Exact return families including an arbitrary allocation pointer. -/
  | outcomes
  /-- Check three total entries and a caller conditional on bitwise records. -/
  | byteBitwise
  /-- Total typed semantics, with the exact return family on both IRs. -/
  | semantic
  /-- Exact return families on an explicit counter domain. -/
  | funded
  /-- Safety and typed returns, without existence or uniqueness. -/
  | safe
  /-- Safe returns with an explicit storage-gas condition, without a source claim. -/
  | storageSafe
  /-- Diagnose specialization coverage for the standalone proofs. -/
  | operations
  /-- Measure the executable range-check plan. Discharges nothing. -/
  | rcPlan
  /-- The complete check, with the statement of each premise that its receipt counts. -/
  | places
  deriving BEq

/-- Checks a v1 certificate against its two programs and, if given, upstream's metadata. -/
def checkV1 (sierra casm cert : System.FilePath) (meta? : Option System.FilePath := none)
    (costs? : Option System.FilePath := none) (unmetered : Bool := false)
    (requireComplete : Bool := false) (receipt : Bool := false)
    (compact : Bool := false) (arithmetic : Bool := false) (analysis : Analysis := .backend)
    (placed : Option (String × String) := none) (runs : Option System.FilePath := none) :
    IO (Except String String) := do
  let trials ← runs.mapM captureJson
  let placement ← placed.mapM fun (l,w) => do pure (← captureJson l, ← captureJson w)
  let (sbytes, sj) ← captureJson sierra
  let sdigest := Sha256.hexDigest sbytes
  let (cbytes, cj) ← captureJson casm
  let (tbytes, tj) ← captureJson cert
  let metaFile ← meta?.mapM captureJson
  let costFile ← costs?.mapM captureJson
  let mj := metaFile.map Prod.snd
  let kj := costFile.map Prod.snd
  pure do
    if analysis != .backend && analysis != .places then
      checkVersion sj
      unless requireComplete && receipt && !(compact || arithmetic) do
        if analysis == .operations then
          throw "OBL-LF-REFINE: operation coverage requires complete stock mode and --json"
        if analysis == .byteBitwise then
          throw "OBL-AUTO-BYTE: bitwise verification requires complete stock mode and --json"
        if analysis == .outcomes then
          throw "OBL-AUTO-OUTCOME: outcome verification requires complete stock mode and --json"
        throw "OBL-AUTO-TYPE: typed verification requires complete stock mode and --json"
    let ⟨parsed, parsedEq⟩ ← V1.Automatic.attach (V1.Sierra.parse sj)
    if (compact || arithmetic) && !(requireComplete && receipt && metaFile.isSome && costFile.isSome) then
      throw "alternate arithmetic verification requires a complete metered proof and reference charges"
    let p := if compact || arithmetic then
      {parsed with compactProducts := true, compactDivisions := arithmetic} else parsed
    let c ← V1.Casm.parse cj
    let t ← V1.Cert.parse tj
    let supplied ← mj.mapM (fun j => parseMeta j sdigest t.upstream)
    let package : Σ m : V1.Meta, Option (Math.Redeposit.Pricing p m) ← match unmetered, kj, supplied with
      | true, none, none => pure ⟨{ gas := ← Gas.amountRows p (fun _ => pure 0) },none⟩
      | true, _, _ => throw "cannot mix unmetered and metered verification"
      | false, none, _ => pure ⟨supplied.getD {},none⟩
      | false, some k, _ => do
        let table ← Gas.Costs.parse k t.upstream
        -- Gas.settle always uses the reference AP schedule. The
        -- compact variant checks the actual (shorter) AP layout through
        -- the complete kernel separately from the reference charges.
        -- Its receipt has a distinct format. It cannot certify stock code.
        unless compact || arithmetic do
          for (i, ap) in table.apChanges do
            unless (t.stmts[i]?.map (·.align)) == some ap do
              throw s!"OBL-META-SOLVE: alignment differs at statement {i}"
        let ⟨md,paid⟩ ← Math.Redeposit.price p table sdigest
        let solved := md.gas
        let usages := md.usages
        if let some ext := supplied then
          let _ ← Gas.checkAmounts solved ext.gas
          unless usages.length == ext.usages.length &&
              usages.all (fun (i, u) => ext.usages.lookup i == some u) do
            throw "OBL-META-SOLVE: builtin counts disagree with the local cost table"
        pure ⟨md,some paid⟩
    let md := package.1
    if !md.usages.isEmpty then
      let actions ← Gas.amountRows p (fun _ => pure 0)
      unless md.usages.all (fun (i, _) => (actions.lookup i).isSome) do
        throw "OBL-META-BIND: builtin counts at a non-gas statement"
    if analysis == .semantic || analysis == .funded || analysis == .safe || analysis == .storageSafe then
      let original : PLift (p = parsed) ← if stock : (compact || arithmetic) = true then
        throw "OBL-SEMANTIC-PROFILE: expected stock code"
      else pure ⟨ite_eq_right stock⟩
      unless !unmetered && metaFile.isSome && costFile.isSome do
        throw "OBL-META-SOLVE: semantic certification requires metered metadata and costs"
      V1.certFields cj "CASM" ["bytecode","instructions"] ["producer"]
      (executionLayout cj c true t.codeSize).mapError fun e => s!"OBL-AUTO-CASM: {e}"
      let safeReport := fun (fields : List (String × Json)) => do
        if trials.isSome then throw "OBL-AUTO-SAFE: unexpected trial batch"
        let storage := analysis == .storageSafe
        let r ← (V1.AutomaticSafe.checkUnder storage p c t md).mapError fun first =>
          if analysis != .storageSafe then first else
          let others := (V1.AutomaticSafe.refusals p md (fun _ _ => none) storage).filter (· != first)
          String.intercalate "\n" (first :: others.take 15)
        unless t.complete && r.kernel && r.uncertified.isEmpty do
          throw "OBL-COMPLETE: safe typing receipt requires complete kernel acceptance"
        return (Json.mkObj (fields ++ [
          ("format", .str (if storage then "hc-check/storage-safe/v1" else "hc-check/safe-typing/v1")),
          ("upstream", .str t.upstream.marker),
          ("backend", receiptJson sdigest cbytes tbytes metaFile costFile r false false),
          ("scope", .str "all-functions"), ("functions", .num p.funcs.length),
          ("statements", .num p.stmts.size), ("exactness", .str V1.AutomaticSafe.label),
          ("return_exists", .bool false), ("return_unique", .bool false),
          ("opaque_types", .str "cell-count-only"),
          ("theorem", .str (toString (if storage then ``V1.AutomaticSafe.soundUnder else ``V1.AutomaticSafe.sound))),
          ("casm_theorem", .str (toString (if storage then ``V1.AutomaticSafe.machineUnder else ``V1.AutomaticSafe.machine))),
          ("casm", .str "conditional-on-Automatic.Run"), ("machine_existence", .bool false),
          ("source_preservation", .bool false), ("production", .bool false)])).compress
      if analysis == .storageSafe then
        -- The safety and machine theorems use checkComplete directly. No Release
        -- witness, lowering claim, or assumption about names is needed for them.
        unless c.upstream.isNone && placement.isNone do
          throw "OBL-AUTO-SAFE: expected native CASM without LIR"
        return ← safeReport [("route", .str "native-sierra"),
          ("requires", .str "external_storage_gas"),
          ("condition", .str (toString ``HairyCairoSpec.Refine.TypedFlow.Safe.StorageGas)),
          ("entries", .arr (p.funcs.toArray.map fun f => Json.mkObj
            [("id", .num f.id), ("statement", .num f.entry)]))]
      let issue := fun (release : Source.ProgramProof.Release t.upstream p c)
          (fields : List (String × Json)) => do
        if analysis == .funded then
          if trials.isSome then throw "OBL-FUNDED: unexpected trial batch"
          let some paid := package.2 | throw "OBL-FUNDED-PRICE: solver receipt required"
          let rates ← V1.Funded.fixed paid
          let ⟨r,a⟩ ← V1.Funded.check rates c t release
          unless t.complete && r.kernel && r.uncertified.isEmpty do
            throw "OBL-COMPLETE: funded receipt requires complete kernel acceptance"
          let rule := match a.policy with
            | .netRefund => "net-refund"
            | .entryReserve => "entry-reserve"
          return (Json.mkObj (fields ++ [
            ("format", .str "hc-check/funded/v1"), ("upstream", .str t.upstream.marker),
            ("backend", receiptJson sdigest cbytes tbytes metaFile costFile r false false),
            ("scope", .str "all-functions"), ("functions", .num p.funcs.length),
            ("statements", .num p.stmts.size), ("returns", .str "exact-family"),
            ("guard", .str "entry-counter-plus-headroom-lt-2^64"), ("policy", .str rule),
            ("limits", Lean.toJson a.entries),
            ("domain", .str "HairyCairoChecker.V1.Funded.Checked.entries_exact"),
            ("theorem", .str "HairyCairoChecker.V1.Funded.Checked.sound"),
            ("budget", .str "HairyCairoChecker.V1.Funded.Checked.funded"),
            ("casm", .str "conditional-on-Automatic.Run"), ("machine_existence", .bool false),
            ("source_preservation", .bool false), ("production", .bool false)])).compress
        if analysis == .safe then return ← safeReport fields
        let program := p
        let ⟨(mode,r),accepted⟩ ← V1.Semantic.check program c t md
        unless t.complete && r.kernel && r.uncertified.isEmpty do
          throw "OBL-COMPLETE: semantic receipt requires complete kernel acceptance"
        let result := match mode with
          | .deterministic => "unique-raw"
          | .family => "exact-family"
        -- The exactness label comes from the proof, not from the mode string.
        let contract : V1.Semantic.Contract program md := accepted.contract
        let semantic := Json.mkObj (fields ++ contract.fields ++ [
          ("format", .str "hc-check/semantic/v1"), ("upstream", .str t.upstream.marker),
          ("backend", receiptJson sdigest cbytes tbytes metaFile costFile r false false),
          ("scope", .str "all-functions"), ("functions", .num program.funcs.length),
          ("statements", .num program.stmts.size), ("returns", .str result),
          ("theorem", .str "HairyCairoChecker.V1.Semantic.Accepted.sound"),
          ("casm", .str "conditional-on-Automatic.Run"), ("machine_existence", .bool false),
          ("source_preservation", .bool false), ("production", .bool false)])
        let some (wb,wj) := trials | return semantic.compress
        let ⟨rows,_⟩ ← (V1.EntryRuns.certify accepted release semantic wj).mapError
          fun e => s!"OBL-ENTRY-RUN: {e}"
        let steps : Nat := rows.foldl (fun n w => n + w.steps + 1) 0
        let placementTheorem := if placement.isSome then
          Json.str "HairyCairoChecker.V1.EntryRuns.Covered.placed" else Json.null
        return (Json.mkObj [
          ("format",.str "hc-check/entry-runs/v2"), ("bindings",semantic),
          ("executions_sha256",.str (Sha256.hexDigest wb)), ("calls",.num rows.length),
          ("entries",.num program.funcs.length), ("steps_including_ret",.num steps),
          ("scope",.str "at-least-one-input-per-entry"), ("production",.bool false),
          ("theorem",.str "HairyCairoChecker.V1.EntryRuns.Batch.sound"),
          ("ownership",.str "HairyCairoChecker.V1.EntryRuns.Batch.owned"),
          ("linear",.str "HairyCairoChecker.V1.Semantic.Accepted.linear"),
          ("isolated_payloads",.num (rows.filter (·.word.isSome)).length),
          ("placement",placementTheorem)]).compress
      match placement with
      | none =>
        if label : c.upstream = some t.upstream then
          return ← issue (.pinned label) [("route", .str "sierra")]
        throw "OBL-SEMANTIC-PROFILE: expected a matching reference CASM label or placed LIR"
      | some ((lb, lj), (wb, wj)) =>
        let lh := Sha256.hexDigest lb
        let ⟨tr, replay⟩ ← V1.Automatic.attach (LirSierra.check lj sj wj lh sdigest)
        if h : tr.source.upstream = t.upstream ∧ tr.source.metered = true ∧ c.upstream = none then
          have target := Except.ok.inj ((LirSierra.target_parsed replay).symm.trans parsedEq)
          return ← issue (.placed replay (target.trans original.down.symm) h.1 h.2.1 h.2.2)
            [("route",.str "lir-sierra"), ("lir_sha256", .str lh),
             ("lir_certificate_sha256",.str (Sha256.hexDigest wb)),
             ("composition",.str (if analysis == .funded then "HairyCairoChecker.V1.Funded.Checked.placed"
                else if analysis == .safe then toString ``V1.AutomaticSafe.placed
                else "HairyCairoChecker.V1.Semantic.Accepted.placed"))]
        throw "OBL-SEMANTIC-PROFILE: expected matching metered LIR and native CASM"
    let (r, verified) ← if analysis == .operations then do
        let checked ← Math.LocalStore.verify p c t md
        pure (checked.val, some checked)
      else do
        let report ← if analysis == .typed then V1.Automatic.check p c t md
          else if analysis == .byteBitwise then (V1.AutomaticByte.check p c t md).map Prod.snd
          else if analysis == .outcomes then V1.AutomaticOutcome.check p c t md
          else if requireComplete then V1.checkComplete p c t md else V1.check p c t md
        pure (report, none)
    if receipt then
      unless requireComplete && t.complete && r.kernel && r.uncertified.isEmpty do
        throw "OBL-COMPLETE: receipt requires complete kernel acceptance"
      unless unmetered || (metaFile.isSome && costFile.isSome) do
        throw "OBL-META-SOLVE: metered receipt requires both --meta and --costs"
      let backend := receiptJson sdigest cbytes tbytes metaFile costFile r compact arithmetic
      if analysis == .places then return (placesJson backend p md r).compress
      if analysis == .operations then
        let rows := Math.Coverage.rows p c t md verified package.2
        -- Additive: each row is evaluated by V1.Discharge.discharges, sound by
        -- V1.Discharge.discharges_sound on this checkComplete acceptance.
        let found := V1.Discharge.discharges p md r
        let cited := [V1.Discharge.DischargeId.deferred_paired, .diagnostic].filter fun d =>
          found.any (·.2.2 == d)
        let air := V1.Provenance.contractRows (V1.Provenance.build p md).T p md r
        let host := V1.Host.hostRows p c t md r ++ V1.Host.returnedRows p md r
        -- One row per (statement, scope), in `r.uses` order: AIR rows are sound by
        -- V1.Provenance.contract_discharged, host rows by V1.Host.host_discharged
        -- (V1.Host.program_tail_discharged for the runner footer), returned-block
        -- rows by V1.Host.returned_discharged on this checkComplete acceptance.
        let contracts : List (Nat × V1.ProofScope × List (String × String)) :=
          r.uses.filterMap fun (i, o) =>
            match air.find? (fun x => x.1 == i && x.2.1 == o) with
            | some (_, _, ks) => some (i, o, ks.map fun K => (K.contractId, V1.Provenance.contractTheorem))
            | none => (host.find? (fun x => x.1 == i && x.2.1 == o)).map fun (_, _, d) =>
                (i, o, [(d.label, d.theoremName)])
        let usedIds := (HairyCairoSpec.Trust.Kind.all.map fun K => (K.contractId, V1.Provenance.contractTheorem)) ++
          (V1.Host.HostId.all.map fun d => (d.label, d.theoremName))
        let usedIds := usedIds.filter fun (ident, _) => contracts.any fun x => x.2.2.any (·.1 == ident)
        let digests := match metaFile, costFile with
          | some (m, _), some (k, _) => [("meta_sha256", Json.str (Sha256.hexDigest m)),
              ("costs_sha256", Json.str (Sha256.hexDigest k))]
          | _, _ => []
        let gasComposition : Json := match package.2 with
          | none => Json.mkObj [("status", .str "open"), ("reason", .str "OBL-GAS-COMPOSE: no pricing receipt")]
          | some paid => match Gas.Compose.check p md r paid with
            | .error reason => Json.mkObj [("status", .str "open"), ("reason", .str reason)]
            | .ok composed => match Gas.Tariff.check p c t md r composed with
              | .error reason => Json.mkObj [("status", .str "open"),
                  ("reason", .str s!"OBL-GAS-COMPOSE: {reason}")]
              | .ok _ => Json.mkObj ([("status", .str (if composed.host || composed.arena then Gas.Compose.conditionalStatus else "discharged")),
                ("theorem", .str Gas.Compose.theoremName), ("sierra_sha256", .str sdigest)] ++ digests ++
                [("sites", .arr (composed.discharged.map fun (i : Nat) =>
                    Json.arr #[.num (i : Lean.JsonNumber), .str "gas_metadata"]).toArray),
                ("entries", .arr (composed.entryWallets.map fun ((e : Nat), (v : Int), (tw : List Int)) =>
                    Json.arr #[.num (e : Lean.JsonNumber), .num (v : Lean.JsonNumber),
                      .arr (tw.map fun (x : Int) => Json.num (x : Lean.JsonNumber)).toArray]).toArray),
                ("precondition", .str Gas.Compose.precondition),
                ("price_cap", .num (HairyCairoSpec.Sierra.Price.cap : Lean.JsonNumber)),
                ("lf_cost", .str "ok"), ("lf_cost_theorem", .str Gas.Tariff.theoremName),
                ("lf_cost_scope", .str Gas.Tariff.scope)] ++
                (if composed.host then
                  [("host_assumption", .str HairyCairoSpec.Gas.syscallGasHostName),
                   ("host_predicate", .str Gas.Compose.hostPredicate),
                   ("host_contract", .str Gas.Compose.hostContract),
                   ("host_sites", .arr (composed.hostAt.map fun (i : Nat) =>
                      Json.num (i : Lean.JsonNumber)).toArray)]
                 else []) ++
                (if composed.arena then
                  [("arena_assumption", .str HairyCairoSpec.Gas.arenaName),
                   ("arena_predicate", .str Gas.Compose.arenaPredicate),
                   ("arena_contract", .str Gas.Compose.arenaContract),
                   ("arena_sites", .arr (composed.arenaAt.map fun (i : Nat) =>
                      Json.num (i : Lean.JsonNumber)).toArray)]
                 else []) ++
                (if composed.reserveAt.isEmpty then [] else
                  [("reserve_sites", .arr (composed.reserveAt.map fun (i : Nat) =>
                      Json.num (i : Lean.JsonNumber)).toArray)]))
        -- Two separate fields. No row of a direct call changes. Only the second one can make the
        -- release gate count a call, and never the source proof of its program.
        let some checked := verified | throw "OBL-COMPLETE: missing complete replay"
        -- The second field lists the calls that are also proved to return (V1.CallCounted).
        let direct := V1.CallReceipt.collect (V1.checkComplete_ok checked.property)
        let calls := direct.json
        let counted := V1.CallCounted.json direct
        return (Json.mkObj [("format", .str "hc-check/operation-coverage/v5"),
          ("upstream", .str t.upstream.marker), ("backend", backend), ("production", .bool false),
          ("scope", .str "standalone-specializations"), ("statements", .num p.stmts.size),
          ("every_invocation", .bool (rows.all Math.Coverage.Row.covered)),
          ("obligations", .arr (r.uses.map fun (i,o) => Json.arr #[.num i,.str o.label]).toArray),
          ("range_segment", rangeSegmentJson r),
          ("ownership", ownershipJson p c t md r),
          ("discharges", .arr (found.map fun (i,o,d) =>
            Json.arr #[.num i,.str o.label,.str d.label]).toArray),
          ("discharge_theorems", Json.mkObj (cited.map fun d => (d.label, Json.str d.theoremName))),
          -- Additive and separate from `discharges`: rows conditional on the
          -- opt-in AIR and host contracts (V1.Provenance.contractRows,
          -- V1.Host.hostRows). The gate counts them only under an explicit
          -- --assume policy.
          ("contract_discharges", .arr (contracts.map fun (i,o,ks) =>
            Json.arr #[.num i, .str o.label, .arr (ks.map fun k => Json.str k.1).toArray]).toArray),
          ("contract_theorems", Json.mkObj (usedIds.map fun (ident, thm) => (ident, Json.str thm))),
          ("assumed_contracts", Json.mkObj (usedIds.map fun (ident, _) =>
            (ident, Json.num (contracts.filter fun x => x.2.2.any (·.1 == ident)).length))),
          ("assurance", .str (if contracts.isEmpty then "in-model" else "conditional-on-contracts")),
          ("rows", .arr (rows.map Math.Coverage.Row.json).toArray),
          ("gas_composition", gasComposition), ("returned_calls", calls),
          ("counted_calls", counted)]).compress
      if analysis == .rcPlan then
        let generic := fun i => match p.stmts[i]? with
          | some (.invoke lf _ _) => ((p.libfuncs.lookup lf).map (·.generic)).getD "?"
          | some (.ret _) => "return"
          | none => "?"
        return (V1.RcPlan.report p (V1.annotOfF p c t md r.envs (V1.frmsOf p c t md r.envs)) r.rcTail generic
          r.rcSegment).compress
      if analysis == .byteBitwise then
        return (Json.mkObj [("format", .str "hc-check/sierra-casm-byte-bitwise/v1"),
          ("upstream", .str t.upstream.marker), ("backend", backend), ("production", .bool false),
          ("scope", .str "conditional-bitwise-caller"), ("functions", .num p.funcs.length),
          ("statements", .num p.stmts.size), ("records", .num 3), ("total_entries", .num 3),
          ("sierra", .str "safe-exact-record-relation"), ("casm", .str "conditional-on-Automatic.Run"),
          ("panic_contents", .str "not-modeled"),
          ("theorem", .str "HairyCairoChecker.V1.AutomaticByte.check_sound"),
          ("provision", .str "HairyCairoChecker.V1.AutomaticByte.provision"),
          ("memory", .str "HairyCairoChecker.V1.AutomaticByte.check_cells"),
          ("requires", .str "exact-bitwise-records-for-xor-on-success"),
          ("arithmetic", .str "HairyCairoChecker.V1.AutomaticByte.check_xor")]).compress
      if analysis == .outcomes then
        return (Json.mkObj [("format", .str "hc-check/sierra-casm-outcomes/v1"),
          ("upstream", .str t.upstream.marker), ("backend", backend), ("production", .bool false),
          ("scope", .str "all-functions-outcomes"), ("functions", .num p.funcs.length),
          ("statements", .num p.stmts.size), ("sierra", .str "total-exact-return-family"),
          ("casm", .str "conditional-on-Automatic.Run"), ("panic_contents", .str "not-modeled"),
          ("theorem", .str "HairyCairoChecker.V1.AutomaticOutcome.check_sound")]).compress
      if analysis == .typed then
        return (Json.mkObj [("format", .str "hc-check/sierra-casm-typed/v1"),
          ("upstream", .str t.upstream.marker), ("backend", backend), ("production", .bool false),
          ("scope", .str "all-functions-typed"), ("functions", .num p.funcs.length),
          ("sierra", .str "total-unique-on-admissible-inputs"),
          ("casm", .str "conditional-on-Automatic.Run")]).compress
      return backend.compress
    let used := if unmetered then s!"UNMETERED (zero charges for {md.gas.length} actions)"
      else match meta? with
      | some m => s!"gas metadata {m} ({md.gas.length} statements, bound to sierra sha256 \
          {sdigest})"
      | none => if costs?.isSome then "derived gas metadata" else "no gas metadata"
    let solved := match costs? with
      | none => ""
      | some path => s!", Lean wallet checked against {path} ({md.gas.length} amounts)"
    pure s!"{r.summary t.complete}; {used}{solved}"

/-- Checks a `casm-o2` certificate against upstream's CASM and the O2 CASM. -/
def checkCasmO2 (old new cert : System.FilePath) : IO (Except String String) := do
  pure (Opt.checkO2 (← readJson old) (← readJson new) (← readJson cert))

/-- Checks one file; `true` iff accepted. -/
def checkFile (path : System.FilePath) (meta? : Option System.FilePath) : IO Bool := do
  let text ← IO.FS.readFile path
  let result ← match Json.parse text with
    | .ok j =>
      if (j.getObjValAs? String "format").toOption == some "hc-cert/casm-o2/v0" then do
        let dir := path.parent.getD "."
        match (j.getObjVal? "inputs").bind fun i => do
            pure (← i.getObjValAs? String "casm", ← i.getObjValAs? String "optimised") with
        | .ok (c, o) => checkCasmO2 (dir / c) (dir / o) path
        | .error e => pure (.error s!"inputs: {e}")
      else if (j.getObjVal? "format").isOk then do
        let dir := path.parent.getD "."
        match (j.getObjVal? "inputs").bind fun i => do
            pure (← i.getObjValAs? String "sierra", ← i.getObjValAs? String "casm",
              (i.getObjVal? "meta").isOk) with
        | .ok (_, _, true) =>
          pure (.error "inputs.meta: the gas metadata is the verifier's input (hc-check --meta), \
            never the certificate's")
        | .ok (s, c, false) => checkV1 (dir / s) (dir / c) path meta?
        | .error e => pure (.error s!"inputs: {e}")
      else pure (checkText text)
    | .error e => pure (.error e)
  match result with
  | .ok summary => IO.println s!"{path}: {summary}"; pure true
  | .error reason => IO.eprintln s!"{path}: rejected: {reason}"; pure false

private def checkRewrite (old new cert : String) (check : Json → Json → Json → Except String String) :
    IO UInt32 := do
  match check (← readJson old) (← readJson new) (← readJson cert) with
  | .ok summary => IO.println s!"{cert}: {summary}"; return 0
  | .error reason => IO.eprintln s!"{cert}: rejected: {reason}"; return 1

-- The new program never costs more than the old one, up to the point where the old one runs out of
-- gas, by `Improve.improves_sound`. The verdict is
-- about the meaning of Sierra on values, not about the CASM that the class compiler emits.
private def checkImproves (old new costs costs' : String) : IO UInt32 := do
  let (ob, oj) ← captureJson old
  let (nb, nj) ← captureJson new
  let k ← readJson costs
  let k' ← readJson costs'
  let result : Except String Improve.Summary := do
    let x ← Improve.Pair.read (← V1.Sierra.parse oj) (← V1.Sierra.parse nj)
      (← Gas.Costs.parse k .cairo222) (← Gas.Costs.parse k' .cairo222) (Sha256.hexDigest ob)
      (Sha256.hexDigest nb)
    Improve.improves x
  match result with
  | .ok r =>
    IO.println s!"{new}: {r.text}"
    IO.println r.toJson.compress
    return 0
  | .error reason => IO.eprintln s!"{new}: rejected: {reason}"; return 1

-- The CASM of a new program against the original Sierra, by `Improve.Optimized.Valid.sound`. The receipt names every
-- input with its digest: both Sierra programs, both cost tables, the CASM, its certificate and the types of the libfuncs.
private def checkOptimizedCasm (old new casm cert costs costs' sigs : String) : IO UInt32 := do
  let (ob, oj) ← captureJson old
  let (nb, nj) ← captureJson new
  let (cb, cj) ← captureJson casm
  let (tb, tj) ← captureJson cert
  let (kb, kj) ← captureJson costs
  let (kb', kj') ← captureJson costs'
  let (gb, gj) ← captureJson sigs
  let digest (bytes : ByteArray) := Sha256.hexDigest bytes
  let result : Except String Json := do
    V1.certFields cj "CASM" ["bytecode","instructions"] ["producer"]
    let c ← V1.Casm.parse cj
    let t ← V1.Cert.parse tj
    unless t.upstream == .cairo222 && c.upstream.all (· == .cairo222) do throw "OBL-JOIN: expected Cairo 2.22.0"
    let ⟨x, _⟩ ← Improve.accept (← V1.Sierra.parse oj) (← V1.Sierra.parse nj) (← Gas.Costs.parse kj .cairo222)
      (← Gas.Costs.parse kj' .cairo222) (digest ob) (digest nb) (← Improve.Signature.table gj) c t
    return x.toJson.mergeObj (Json.mkObj ([("format", .str "hc-check/optimized-casm/v1"),
      ("upstream", .str t.upstream.marker), ("production", .bool false)] ++
      [("original_sierra_sha256", ob), ("original_costs_sha256", kb), ("sierra_sha256", nb), ("costs_sha256", kb'),
        ("casm_sha256", cb), ("certificate_sha256", tb), ("signatures_sha256", gb)].map fun (k, bytes) =>
          (k, .str (digest bytes))))
  match result with
  | .ok j => IO.println j.compress; return 0
  | .error reason => IO.eprintln s!"{casm}: rejected: {reason}"; return 1

-- Do functions of two programs do the same, apart from gas? Exit code 0 if all do, 2 if one is not
-- decided, 3 if a file cannot be read.
private def checkSame (old new : String) (pairs : List String) : IO UInt32 := do
  try
    let full := pairs.contains "explain"
    let scope : Same.Scope := { reads := if pairs.contains "steady-reads" then .steady else .calls
                                paid := pairs.contains "enough-gas"
                                quiet := pairs.contains "any-panic-data" }
    let words := ["explain", "steady-reads", "any-panic-data", "enough-gas"]
    let some pairs := (pairs.filter fun s => !words.contains s).mapM fun s => match (s.splitOn ":").map String.toNat? with
        | [some i, some j] => some (i, j)
        | _ => none
      | throw (IO.userError "expected pairs of positions such as 3:4")
    let oj ← readJson old
    let nj ← readJson new
    let result : Except String (Bool × Json) := do
      Same.report scope (← V1.Sierra.parse oj) (← V1.Sierra.parse nj) pairs full
    match result with
    | .ok (all, j) => IO.println j.compress; return if all then 0 else 2
    | .error reason => IO.eprintln reason; return 3
  catch e => IO.eprintln e.toString; return 3

-- Which system calls can functions of a program make? Exit codes as above.
private def checkEffects (program : String) (functions : List String) : IO UInt32 := do
  try
    let some functions := functions.mapM String.toNat?
      | throw (IO.userError "expected positions of functions such as 3")
    let j ← readJson program
    match (V1.Sierra.parse j).bind (Effects.report · functions) with
    | .ok (all, j) => IO.println j.compress; return if all then 0 else 2
    | .error reason => IO.eprintln reason; return 3
  catch e => IO.eprintln e.toString; return 3

-- One certificate for all the rewrites of `hc optimize`. The files are in the folder of the
-- certificate. The prices are the verifier's input.
private def checkOptimization (cert : String) (costs : Option (String × String)) : IO UInt32 := do
  let dir := (System.FilePath.mk cert).parent.getD "."
  let j ← readJson cert
  let names := match j.getObjVal? "steps" with
    | .ok (.arr steps) => steps.toList.flatMap fun s =>
        ["old", "new", "witness", "sierra"].filterMap fun k => (s.getObjVal? k).toOption
    | _ => []
  let ends := ["program", "sierra"].filterMap fun k =>
    ((j.getObjVal? "source").bind (·.getObjVal? k)).toOption
  let result := (j.getObjVal? "result").toOption.toList
  let mut files : List (String × ByteArray) := []
  for f in names ++ ends ++ result do
    let .ok name := f.getObjValAs? String "file" | continue
    if (System.FilePath.mk name).components != [name] then
      throw (IO.userError s!"{cert}: unexpected path {name}")
    unless files.any (·.1 == name) do
      files := (name, ← IO.FS.readBinFile (dir / name)) :: files
  let prices ← costs.mapM fun (a, b) => return (← readJson a, ← readJson b)
  match Optimization.check (fun name => files.lookup name) j prices with
  | .ok v =>
    let gas := match v.improved with
      | none => ""
      | some r => s!", {r.text}"
    IO.println s!"{cert}: accepted: optimization, {v.steps} steps{gas}"
    IO.println (v.toJson j).compress
    return 0
  | .error reason => IO.eprintln s!"{cert}: rejected: {reason}"; return 1

-- Test data only: the value-level reference machine on u128 arguments.
private def runValues (sierra index : String) (args : List String) : IO UInt32 := do
  let p ← readJson sierra
  match (do
    let some i := index.toNat? | throw "expected a function index"
    let some xs := args.mapM String.toNat? | throw "expected decimal words"
    Improve.runWords (← V1.Sierra.parse p) i xs : Except String (List Nat)) with
  | .ok out => IO.println (toString out); return 0
  | .error reason => IO.eprintln s!"{sierra}: rejected: {reason}"; return 1

-- How the improvement checker reads each libfunc of a program, for `hc rule`. One line each, with
-- the id. It decides nothing.
private def showMeanings (sierra : String) : IO UInt32 := do
  match V1.Sierra.parse (← readJson sierra) with
  | .error reason => IO.eprintln s!"{sierra}: rejected: {reason}"; return 1
  | .ok p =>
    for (id, kind) in Improve.kinds p do IO.println s!"{id} {kind}"
    return 0

-- Contract qualification of one execution (issue #44). The memory image and
-- the declared builtin segments are bound by sha256; the verdict is the
-- proved `segmentValidB` (`HairyCairoChecker.V1.Qualify.segmentValidB_sound`).
-- The receipt field `contract_qualification` covers this execution only and
-- discharges no release row by itself.
private def qualifyRun (casm execution segments : String) : IO UInt32 := do
  let (cb, _) ← captureJson casm
  let (wb, wj) ← captureJson execution
  let (gb, gj) ← captureJson segments
  let result : Except String Json := do
    let format ← wj.getObjValAs? String "format"
    unless (format == "hc-execution/closed/v1" || format == "hc-execution/open/v1") &&
        (← wj.getObjValAs? String "casm_sha256") == Sha256.hexDigest cb do
      throw "OBL-QUALIFY: wrong witness format or CASM binding"
    let raw ← wj.getObjValAs? (Array String) "memory"
    unless raw.size ≤ 65536 do throw "OBL-QUALIFY: image limit"
    let image ← raw.mapM readWord
    V1.certFields gj "segments file" ["format", "execution_sha256", "segments"]
    unless (← gj.getObjValAs? String "format") == "hc-builtin-segments/v1" &&
        (← gj.getObjValAs? String "execution_sha256") == Sha256.hexDigest wb do
      throw "OBL-QUALIFY: wrong segments format or execution binding"
    let segs ← gj.getObjVal? "segments"
    V1.certFields segs "segments" [] (HairyCairoSpec.Trust.Kind.all.map (·.typeName))
    let mut table : List (HairyCairoSpec.Trust.Kind × Nat × Nat) := []
    for K in HairyCairoSpec.Trust.Kind.all do
      match segs.getObjVal? K.typeName with
      | .ok seg =>
        V1.certFields seg "segment" ["base", "rows"]
        table := table ++ [(K, ← seg.getObjValAs? Nat "base", ← seg.getObjValAs? Nat "rows")]
      | .error _ => table := table ++ [(K, 0, 0)]
    let b := fun K => ((table.find? (·.1 == K)).map (·.2.1)).getD 0
    let n := fun K => ((table.find? (·.1 == K)).map (·.2.2)).getD 0
    let ok := V1.Qualify.segmentValidB image b n
    let kinds := HairyCairoSpec.Trust.Kind.all.filter (n · != 0) |>.map fun K =>
      (K.typeName, Json.mkObj [("base", Json.num (b K)), ("rows", Json.num (n K)),
        ("contract", Json.str K.contractId), ("valid", Json.bool (V1.Qualify.kindOk image b n K))])
    return Json.mkObj [("format", .str "hc-check/contract-qualification/v1"),
      ("casm_sha256", .str (Sha256.hexDigest cb)), ("execution_sha256", .str (Sha256.hexDigest wb)),
      ("segments_sha256", .str (Sha256.hexDigest gb)),
      ("contract_qualification", Json.mkObj [
        ("model", .str V1.Qualify.modelId), ("status", .str (if ok then "pass" else "fail")),
        ("scope", .str "this-execution"), ("discharges", Json.arr #[]),
        ("checker", .str "HairyCairoChecker.V1.Qualify.segmentValidB_sound"),
        ("reduction", .str "HairyCairoSpec.Trust.contracts_of_valid"),
        ("composition", .str "HairyCairoChecker.V1.Qualify.lifted_of_model"),
        ("implies", Json.arr (V1.Qualify.modelImplies.map Json.str).toArray),
        ("hash_identity", .str "not-claimed"), ("segments", Json.mkObj kinds)])]
  match result with
  | .error reason => IO.eprintln s!"rejected: {reason}"; return 1
  | .ok j => IO.println j.compress; return (if (j.getObjValD "contract_qualification").getObjValD "status" == .str "pass" then 0 else 1)

/-- Check the limits that `hc bound` proposes for the gas of each function. -/
private def checkGasLimit (sierra costs limits : String) : IO UInt32 := do
  let (sb, sj) ← captureJson sierra
  let (kb, kj) ← captureJson costs
  let (qb, qj) ← captureJson limits
  let result := do
    -- Gas limits require the version tag and the tables consumed by Gas.Limit.
    unless (← sj.getObjValAs? Nat "version") == 1 do throw "OBL-GAS-LIMIT: expected Sierra JSON v1"
    Gas.Limit.receipt sj kj qj (Sha256.hexDigest sb) (Sha256.hexDigest kb) (Sha256.hexDigest qb)
  match result with
  | .ok j => IO.println j.compress; return 0
  | .error reason => IO.eprintln s!"{limits}: rejected: {reason}"; return 1

/-- Use the same names to advertise and dispatch the recorded source-to-Sierra checks. -/
private def recordedChecks : List (String × (ByteArray → Json → Except String Json)) :=
  [("source-sierra-transfer", V1.SourceSierra.Transfer.accept),
   ("source-sierra-split", V1.SourceSierra.Fees.accept .split),
   ("source-sierra-surcharge", V1.SourceSierra.Fees.accept .surcharge)]

/-- Entry point. -/
def main (args : List String) : IO UInt32 := do
  try
    if let [cmd, file, s, "--no-gas", "--json"] := args then
      if let some (_, check) := recordedChecks.find? (·.1 == cmd) then
        return ← checkSourceSierra file s none check
    match args with
    | ["capabilities", "--json"] =>
      let names := recordedChecks.map fun entry => Json.str entry.1
      IO.println (Json.mkObj [("commands", .arr names.toArray),
        ("format", .str "hc-check-capabilities/v1")]).compress
      return 0
    | "capabilities" :: _ =>
      IO.eprintln "usage: hc-check capabilities --json"
      return 2
    | ["suggest-field",src] =>
      match Source.Factor.suggest (← IO.FS.readBinFile src) with
      | .ok proposal => IO.println proposal; return 0
      | .error e => IO.eprintln e; return 1
    | ["entry-compare",v,src,name,policy,a,x,b,y,"--no-gas","--json"] =>
      compareSourceProducts false v src name policy a x b y
    | ["unit-compare",v,src,policy,x,y,"--no-gas","--json"] =>
      compareSourceProducts true v src "*" policy "0" x "0" y
    | ["source-prove",v,src,name,id,s,c,t,"--no-gas","--json"] =>
      checkDerived v id s c t (some (src,name)) none
    | ["source-prove",v,src,name,id,s,c,t,"--lir",l,w,"--no-gas","--json"] =>
      checkDerived v id s c t (some (src,name)) (some (l,w))
    | ["sierra-casm-prove",v,id,s,c,t,"--no-gas","--json"] =>
      checkDerived v id s c t none none
    | [] =>
      IO.eprintln "usage: hc-check [--meta <m>] <certificate.json>... \
        | hc-check suggest-field <source> \
        | hc-check capabilities --json \
        | hc-check unit-compare <target> <source> <policy> <dir> <dir> --no-gas --json \
        | hc-check entry-compare <target> <source> <entry> <policy> <id> <dir> <id> <dir> --no-gas --json \
        | hc-check source-prove <target> <source> <entry> <id> <sierra> <casm> <cert> [--lir <l> <w>] --no-gas --json \
        | hc-check sierra-casm-prove <target> <id> <sierra> <casm> <cert> --no-gas --json \
        | hc-check source-eval <target> <source> \
        | hc-check source-compare <target> <policy> <source> <candidate-run> <reference-run> \
        | hc-check source-names <source> <sierra> [--module <path>] --json \
        | hc-check source-sierra-transfer <source> <sierra> --no-gas --json \
        | hc-check source-sierra-split <source> <sierra> --no-gas --json \
        | hc-check source-sierra-surcharge <source> <sierra> --no-gas --json \
        | hc-check source-sierra <source> <sierra> (--no-gas | --costs <costs>) --json \
        | hc-check source-casm <source> <sierra> <casm> <cert> <costs> [--no-gas] --json \
        | hc-check finished-calls <sierra> <casm> <cert> <costs> <entries> --json \
        | hc-check contract-source <source> <sierra> <casm> <cert> <costs> <entries> [--contract NAME] [--at MODULE] [--module MODULE FILE].. \
          [--official SIERRA CASM CERT COSTS ENTRIES] [--original SIERRA COSTS SIGNATURES] [--require NAME].. --json \
        | hc-check source-gaps <source> [<sierra> (--no-gas | --costs <costs> | <casm> <cert> <costs>)] --json \
        | hc-check source-check <target> <source> <sierra> <casm> <cert> <execution> [--lir <lir> <lir-cert>] --no-gas --json \
        | hc-check source-check-open <target> <source> <sierra> <casm> <cert> [--lir <lir> <lir-cert>] --no-gas --json \
        | hc-check source-check-metered <target> <source> <sierra> <casm> <cert> [--lir <lir> <lir-cert>] --meta <m> --costs <k> --json \
        | hc-check sierra-casm-run <sierra> <casm> <cert> <execution> [--trace | --expect-trace FILE] --no-gas --json \
        | hc-check qualify <casm> <execution> <segments> --json \
        | hc-check lir-sierra <lir> <sierra> <cert> [--json] \
        | hc-check sierra-casm-arithmetic <sierra> <casm> <cert> --meta <m> --costs <c> --json \
        | hc-check sierra-casm-products <sierra> <casm> <cert> --meta <m> --costs <c> --json \
        | hc-check sierra-tail <source> <candidate> <cert> \
        | hc-check sierra-share <source> <candidate> <cert> \
        | hc-check sierra-narrow <source> <candidate> <cert> \
        | hc-check sierra-inline <source> <candidate> <cert> \
        | hc-check sierra-branches <source> <candidate> <cert> \
        | hc-check sierra-hash <source> <candidate> <cert> \
        | hc-check sierra-traces <source> <candidate> <cert> \
        | hc-check sierra-values <sierra> <function index> <word>... \
        | hc-check optimization <cert> [--costs <source-costs> <result-costs>] \
        | hc-check sierra-improves <source> <candidate> <costs> <candidate-costs> \
        | hc-check optimized-casm <original> <sierra> <casm> <cert> <original-costs> <costs> <signatures> --json \
        | hc-check sierra-meanings <sierra> \
        | hc-check sierra-same <old sierra> <new sierra> <position>:<position>... [explain] [steady-reads] \
          [any-panic-data] [enough-gas] \
        | hc-check sierra-effects <sierra> <position>... \
        | hc-check sierra-declarations <sierra> [steady-reads] [enough-gas] \
        | hc-check sierra-casm-funded <sierra> <casm> <cert> [--lir <lir> <lir-cert>] --meta <m> --costs <c> --json \
        | hc-check sierra-casm-safe <sierra> <casm> <cert> [--lir <lir> <lir-cert>] --meta <m> --costs <c> --json \
        | hc-check sierra-casm-storage-safe <sierra> <casm> <cert> --meta <m> --costs <c> --json \
        | hc-check sierra-casm-semantic <sierra> <casm> <cert> [--lir <lir> <lir-cert>] [--runs <batch>] --meta <m> --costs <c> --json \
        | hc-check sierra-casm-typed <sierra> <casm> <cert> [--meta <m> --costs <c> | --no-gas] --json \
        | hc-check sierra-casm-outcomes <sierra> <casm> <cert> [--meta <m> --costs <c> | --no-gas] --json \
        | hc-check sierra-casm-byte-bitwise <sierra> <casm> <cert> [--meta <m> --costs <c> | --no-gas] --json \
        | hc-check sierra-casm-math-report <sierra> <casm> <cert> [--meta <m> --costs <c> | --no-gas] --json \
        | hc-check sierra-casm-complete <sierra> <casm> <cert> [--meta <m> --costs <c> | --no-gas] [--json] \
        | hc-check sierra-casm <sierra> <casm> <cert> [--meta <m>] [--costs <c>] \
        | hc-check casm-o2 <upstream casm> <o2 casm> <cert> \
        | hc-check plan-product <sierra> <old> \
        | hc-check casm-product <sierra> <old> <new> <cert> \
        | hc-check plan-fold <sierra> \
        | hc-check casm-fold <sierra> <old> <new> <cert> \
        | hc-check casm-unroll <sierra> <old> <new> <cert> \
        | hc-check casm-power <sierra> <old> <new> <cert> [--target-cairo VERSION] \
        | hc-check o1-loop <upstream casm> <o1 casm> \
        | hc-check casm-superopt <sierra> <old casm> <new casm> <cert> \
        | hc-check casm-so <old casm> <superoptimised casm> <cert> \
        | hc-check cyclic-convolution [--full] TARGET N ARTIFACT CERT \
        | hc-check type-sizes <sierra>"
      return 2
    | ["source-eval", v, file] => sourceProbe v file none
    | ["source-check-open", v, file, s, c, t, "--no-gas", "--json"] =>
      checkExactSource v file s c t none none
    | ["source-check-open", v, file, s, c, t, "--lir", l, w, "--no-gas", "--json"] =>
      checkExactSource v file s c t none (some (l, w))
    | ["source-check-metered", v, file, s, c, t, "--meta", m, "--costs", k, "--json"] =>
      checkExactSource v file s c t (some (m, k)) none
    | ["source-check-metered", v, file, s, c, t, "--lir", l, w, "--meta", m, "--costs", k, "--json"] =>
      checkExactSource v file s c t (some (m, k)) (some (l, w))
    | ["source-check", v, file, s, c, t, w, "--no-gas", "--json"] =>
      checkExecution s c t w (some (v,file)) none
    | ["source-check", v, file, s, c, t, w, "--lir", l, k, "--no-gas", "--json"] =>
      checkExecution s c t w (some (v,file)) (some (l,k))
    | ["sierra-casm-run", s, c, t, w, "--no-gas", "--json"] => checkExecution s c t w none none
    | ["sierra-casm-run", s, c, t, w, "--trace", "--no-gas", "--json"] =>
      checkExecution s c t w none none true
    | ["sierra-casm-run", s, c, t, w, "--expect-trace", file, "--no-gas", "--json"] =>
      checkExecution s c t w none none true (some (← readJson file))
    | ["source-names", file, s, "--json"] => checkNames file s none
    | ["source-names", file, s, "--module", m, "--json"] => checkNames file s (some m)
    | ["source-sierra", file, s, "--no-gas", "--json"] => checkSourceSierra file s none
    | ["source-sierra", file, s, "--costs", k, "--json"] => checkSourceSierra file s (some k)
    | ["source-casm", file, s, c, t, k, "--no-gas", "--json"] => checkSourceCasm false file s c t k
    | ["source-casm", file, s, c, t, k, "--json"] => checkSourceCasm true file s c t k
    | ["finished-calls", s, c, t, k, e, "--json"] => checkClass s c t k e
    | "contract-source" :: file :: s :: c :: t :: k :: e :: options => match sourceQuery {} options with
        | some q => checkContract q file s c t k e
        | none => IO.eprintln "hc-check contract-source: unknown options" *> return 2
    | ["source-gaps", file, "--json"] => sourceGaps file none none
    | ["source-gaps", file, s, "--no-gas", "--json"] => sourceGaps file (some (s, none)) none
    | ["source-gaps", file, s, "--costs", k, "--json"] => sourceGaps file (some (s, some k)) none
    | ["source-gaps", file, s, c, t, k, "--json"] => sourceGaps file (some (s, some k)) (some (c, t))
    | ["qualify", c, w, g, "--json"] => qualifyRun c w g
    | "source-compare" :: v :: mode :: file :: a :: b :: opts =>
      sourceProbe v file (some (mode, opts, ← readJson a, ← readJson b))
    | "source-eval" :: _ | "source-compare" :: _ | "source-check" :: _ | "source-check-metered" :: _
    | "source-check-open" :: _ | "sierra-casm-run" :: _ =>
      IO.eprintln "OBL-SRC-SCOPE: missing inputs or unsupported options. Production verification is unavailable."
      return 2
    | ["lir-sierra", l, s, c] => checkLir l s c false
    | ["lir-sierra", l, s, c, "--json"] => checkLir l s c true
    | "lir-sierra" :: _ =>
      IO.eprintln "usage: hc-check lir-sierra <lir> <sierra> <cert> [--json]"
      return 2
    | "cyclic-convolution" :: rest => Opt.Convolution.run rest
    | ["gas-limit", s, k, q, "--json"] => checkGasLimit s k q
    | ["type-sizes", s] =>
      match V1.Sierra.parse (← readJson s) with
      | .ok p =>
        let sized := p.types.filterMap fun (id, _) => (p.typeSize id).map fun n => (toString id, n)
        IO.println (Json.mkObj (sized.map fun (k, n) => (k, Json.num n))).compress
        return 0
      | .error e => IO.eprintln s!"{s}: {e}"; return 1
    | ["plan-product", s, old] =>
      match Opt.Product.plan (← readJson s) (← readJson old) with
      | .ok plan => IO.println plan.compress; return 0
      | .error reason => IO.eprintln s!"{s}: declined: {reason}"; return 3
    | ["casm-product", s, old, new, cert] => checkRewrite old new cert (Opt.Product.check (← readJson s))
    | ["plan-fold", s] =>
      match Opt.Fold.plan (← readJson s) with
      | .ok plan => IO.println plan.json.compress; return 0
      | .error reason => IO.eprintln s!"{s}: declined: {reason}"; return 3
    | ["casm-fold", s, old, new, cert] => checkRewrite old new cert (Opt.Fold.check (← readJson s))
    | ["casm-unroll", s, old, new, cert] => checkRewrite old new cert (Opt.Unroll.check (← readJson s))
    | ["casm-power", s, old, new, cert, "--target-cairo", target] =>
      match Opt.Power.checkBound target (← IO.FS.readBinFile s) (← IO.FS.readBinFile old)
          (← IO.FS.readBinFile new) (← readJson cert) with
      | .ok summary => IO.println s!"{cert}: {summary}"; return 0
      | .error reason => IO.eprintln s!"{cert}: rejected: {reason}"; return 1
    | ["casm-power", s, old, new, cert] => checkRewrite old new cert (Opt.Power.check (← readJson s))
    | ["o1-loop", base, o1] =>
      match Opt.checkO1 (← readJson base) (← readJson o1) with
      | .ok summary => IO.println s!"{o1}: {summary}"; return 0
      | .error reason => IO.eprintln s!"{o1}: rejected: {reason}"; return 1
    | ["casm-superopt", s, old, new, cert] => checkRewrite old new cert (Opt.Superopt.check (← readJson s))
    | ["casm-so", old, new, cert] => checkRewrite old new cert Opt.checkSo
    | ["sierra-tail", old, new, cert] => checkRewrite old new cert Opt.SierraTail.check
    | ["sierra-share", old, new, cert] => checkRewrite old new cert Opt.SierraShare.check
    | ["sierra-narrow", old, new, cert] => checkRewrite old new cert Opt.SierraNarrow.check
    | ["sierra-inline", old, new, cert] => checkRewrite old new cert Opt.SierraInline.check
    | ["sierra-branches", old, new, cert] => checkRewrite old new cert Opt.SierraBranches.check
    | ["sierra-hash", old, new, cert] => checkRewrite old new cert Opt.SierraHash.check
    | ["sierra-traces", old, new, cert] => checkRewrite old new cert Opt.SierraTraces.check
    | "sierra-values" :: sierra :: index :: args => runValues sierra index args
    | ["optimization", cert] => checkOptimization cert none
    | ["optimization", cert, "--costs", old, new] => checkOptimization cert (some (old, new))
    | ["sierra-meanings", sierra] => showMeanings sierra
    | "sierra-same" :: old :: new :: pairs => checkSame old new pairs
    | "sierra-effects" :: program :: functions => checkEffects program functions
    | "sierra-declarations" :: path :: words =>
      let view : Same.View := { reads := if words.contains "steady-reads" then .steady else .calls
                                paid := words.contains "enough-gas" }
      IO.println (Same.declarations view (← IO.ofExcept (V1.Sierra.parse (← readJson path)))).compress
      return 0
    | ["sierra-improves", old, new, costs, costs'] => checkImproves old new costs costs'
    | ["optimized-casm", old, new, casm, cert, costs, costs', sigs, "--json"] =>
      checkOptimizedCasm old new casm cert costs costs' sigs
    | ["casm-o2", old, new, cert] =>
      match ← checkCasmO2 old new cert with
      | .ok summary => IO.println s!"{cert}: {summary}"; return 0
      | .error reason => IO.eprintln s!"{cert}: rejected: {reason}"; return 1
    | "sierra-casm-funded" :: s :: c :: t :: rest
    | "sierra-casm-storage-safe" :: s :: c :: t :: rest
    | "sierra-casm-safe" :: s :: c :: t :: rest
    | "sierra-casm-semantic" :: s :: c :: t :: rest =>
      let (placed,options) := match rest with
        | "--lir" :: l :: k :: tail => (some (l,k), tail)
        | _ => (none,rest)
      let (runs,flags) := match options with
        | "--runs" :: path :: tail => (some (System.FilePath.mk path),tail)
        | _ => (none,options)
      let ["--meta",m,"--costs",k,"--json"] := flags
        | throw (IO.userError "expected [--lir lir cert] [--runs batch] --meta meta --costs costs --json")
      let policy := match args.head? with
        | some "sierra-casm-funded" => Analysis.funded
        | some "sierra-casm-storage-safe" => Analysis.storageSafe
        | some "sierra-casm-safe" => Analysis.safe
        | _ => Analysis.semantic
      match ← checkV1 s c t (some m) (some k) false true true false false policy placed runs with
      | .ok result => IO.println result; return 0
      | .error reason => IO.eprintln s!"{t}: rejected: {reason}"; return 1
    | "sierra-casm" :: s :: c :: t :: rest | "sierra-casm-complete" :: s :: c :: t :: rest
    | "sierra-casm-typed" :: s :: c :: t :: rest
    | "sierra-casm-outcomes" :: s :: c :: t :: rest
    | "sierra-casm-byte-bitwise" :: s :: c :: t :: rest
    | "sierra-casm-math-report" :: s :: c :: t :: rest
    | "sierra-casm-rc-plan" :: s :: c :: t :: rest
    | "sierra-casm-arithmetic" :: s :: c :: t :: rest
    | "sierra-casm-products" :: s :: c :: t :: rest =>
      let receipt := rest.getLast? == some "--json"
      let rest := if receipt then rest.dropLast else rest
      let places := receipt && args.head? == some "sierra-casm-complete" && rest.getLast? == some "--places"
      let rest := if places then rest.dropLast else rest
      let (meta?, costs?) ← match rest with
        | [] | ["--no-gas"] => pure (none, none)
        | ["--meta", m] => pure (some (System.FilePath.mk m), none)
        | ["--costs", k] => pure (none, some (System.FilePath.mk k))
        | ["--meta", m, "--costs", k] | ["--costs", k, "--meta", m] =>
          pure (some (System.FilePath.mk m), some (System.FilePath.mk k))
        | _ => throw (IO.userError "usage: hc-check sierra-casm <sierra> <casm> <cert> [--meta <gas-meta.json>] [--costs <local-costs.json>] | --no-gas")
      let arithmetic := args.head? == some "sierra-casm-arithmetic"
      let compact := args.head? == some "sierra-casm-products"
      let analysis : Analysis := match args.head? with
        | some "sierra-casm-typed" => .typed
        | some "sierra-casm-outcomes" => .outcomes
        | some "sierra-casm-byte-bitwise" => .byteBitwise
        | some "sierra-casm-math-report" => .operations
        | some "sierra-casm-rc-plan" => .rcPlan
        | _ => if places then .places else .backend
      match ← checkV1 s c t meta? costs? (rest == ["--no-gas"])
          (analysis != .backend || compact || arithmetic || args.head? == some "sierra-casm-complete")
          receipt compact arithmetic analysis with
      | .ok summary =>
        IO.println (if receipt then summary else s!"{t}: {summary}")
        return 0
      | .error reason => IO.eprintln s!"{t}: rejected: {reason}"; return 1
    | args =>
      let (meta?, files) := match args with
        | "--meta" :: m :: fs => (some (System.FilePath.mk m), fs)
        | fs => (none, fs)
      if files.isEmpty then
        IO.eprintln "usage: hc-check [--meta <gas-meta.json>] <certificate.json>..."
        return 2
      let mut allAccepted := true
      for f in files do
        unless (← checkFile f meta?) do allAccepted := false
      return if allAccepted then 0 else 1
  catch e =>
    IO.eprintln s!"error: {e}"
    return 2
