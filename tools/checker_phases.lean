import HairyCairoChecker.SierraCasm.Closed
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Sha256

/-! Diagnostic phase timings for REQ-PERF-5.

Run through tools/check_checker_scale.py. Every row must already have a
complete metered hc-check receipt. This interpreter probe measures library
operations on those same bytes. It derives metadata from the prices, skips
the CLI's comparison with supplied metadata, and cannot issue a receipt.
-/

open Lean (Json toJson)
open HairyCairoChecker

private def jsonBytes (bytes : ByteArray) : IO Json := do
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
  IO.ofExcept (Json.parse text)

private def readData (path : String) : IO Json := do
  jsonBytes (← IO.FS.readBinFile path)

-- Small untimed controls for the two indexed passes. The program provides
-- only a type-size table. The control-flow graph and declarations below
-- are entirely synthetic and never used for an acceptance verdict.
private def controls (p : V1.Sierra) : Except String Unit := do
  let source : V1.Sierra := {p with
    funcs := [⟨11, 0, [], []⟩, ⟨12, 4, [], []⟩]
    libfuncs := [(0, ⟨"alloc_local", []⟩), (1, ⟨"finalize_locals", []⟩),
                 (0, ⟨"drop", []⟩)]
    stmts := #[.invoke 0 [] [⟨none, []⟩], .invoke 0 [] [⟨none, []⟩],
               .invoke 1 [] [⟨none, []⟩], .ret [],
               .invoke 0 [] [⟨none, []⟩], .invoke 1 [] [⟨none, []⟩], .ret []]}
  let finalRows := [(5, 1), (2, 3)]
  let canonical := [(4, 0, 1), (1, 2, 1), (0, 0, 2)]
  V1.checkFrames source canonical finalRows
  V1.checkFrames source [(4, 0, 1), (1, 0, 1), (0, 1, 2)] finalRows
  unless V1.slotsDescending 3 canonical.tail && !V1.slotsDescending 3 [(1, 0, 1), (0, 1, 2)] do
    throw "slot fast path did not distinguish ordering"
  let refuse (rows : List (Nat × Nat × Nat)) (msg : String) : Except String Unit := do
    match V1.checkFrames source rows finalRows with
    | .ok _ => throw s!"expected frame refusal: {msg}"
    | .error err => unless err == "OBL-GLUE-FRAME: " ++ msg do throw err
  refuse [(4, 0, 1), (1, 1, 1), (0, 0, 2)] "statements 0 and 1: locals overlap"
  refuse [(1, 1, 0), (0, 0, 2)] "statements 0 and 1: locals overlap"
  refuse [(0, 0, 1)] "function 11: statement 1 (`alloc_local`) is uncertified while the function certifies a local"
  refuse [(1, 2, 2), (0, 0, 4)] "statement 1: the local [fp + 2] .. [fp + 3] is outside the 3 cells finalize_locals reserves"
  let calls := {source with funcs := [⟨1, 0, [], []⟩, ⟨2, 2, [], []⟩, ⟨3, 4, [], []⟩]}
  let chain : Array V1.Flow := #[.edges [(1, .call 2)], .ret, .edges [(3, .call 3)], .ret, .ret]
  let cycle := chain.set! 2 (.edges [(3, .call 1)])
  let unknown := chain.set! 0 (.edges [(1, .unknown)])
  unless V1.functionApChanges calls chain == [(1, .known 4), (2, .known 2), (3, .known 0)] &&
      V1.functionApChanges calls cycle == [(1, .unknown), (2, .unknown), (3, .known 0)] &&
      V1.functionApChanges calls unknown == [(1, .unknown), (2, .known 2), (3, .known 0)] do
    throw "AP summaries changed for a chain, recursion or an unknown offset"

private def timePhases (input : Json) : IO Json := do
  let name ← IO.ofExcept (input.getObjValAs? String "name")
  let source ← IO.ofExcept (input.getObjValAs? String "sierra")
  let code ← IO.ofExcept (input.getObjValAs? String "casm")
  let proof ← IO.ofExcept (input.getObjValAs? String "certificate")
  let costs ← IO.ofExcept (input.getObjValAs? String "costs")
  let start ← IO.monoNanosNow
  let bytes ← IO.FS.readBinFile source
  let p ← IO.ofExcept (V1.Sierra.parse (← jsonBytes bytes))
  let c ← IO.ofExcept (V1.Casm.parse (← readData code))
  let t ← IO.ofExcept (V1.Cert.parse (← readData proof))
  let table ← IO.ofExcept (Gas.Costs.parse (← readData costs) t.upstream)
  unless t.complete do throw (IO.userError s!"{name}: expected complete registry certificate")
  let parsed ← IO.monoNanosNow
  unless Sha256.hexDigest bytes == table.sierraSha256 do
    throw (IO.userError s!"{name}: mismatched price table")
  let hashed ← IO.monoNanosNow
  let gas ← IO.ofExcept (Gas.solveMeta p table table.sierraSha256)
  let usages := table.usages.filter fun row => row.2.any (· != 0)
  let md : V1.Meta := {gas, usages}
  let solved ← IO.monoNanosNow
  let r ← IO.ofExcept (V1.checkGlue p c t md)
  let glued ← IO.monoNanosNow
  unless r.uncertified.isEmpty && V1.entriesOkB p t false && V1.entriesOkB p t true do
    throw (IO.userError s!"{name}: entry or claim mismatch")
  let free := p.callFree md
  unless !free || V1.kernel p c t md r.envs do
    throw (IO.userError s!"{name}: call-free kernel rejected")
  let basic ← IO.monoNanosNow
  unless V1.kernelC p c t md r.envs do throw (IO.userError s!"{name}: kernel rejected")
  let done ← IO.monoNanosNow
  return Json.mkObj [
    ("name", toJson name), ("statements", toJson p.stmts.size),
    ("certified", toJson r.certified), ("glue", toJson r.glue), ("call_free", toJson free),
    ("proof_scopes", Json.mkObj (r.scopes.map fun (key, n) => (key, Json.num n))),
    ("phases_ns", Json.mkObj [
      ("read_parse", toJson (parsed - start)), ("sierra_hash", toJson (hashed - parsed)),
      ("gas_solver", toJson (solved - hashed)), ("glue", toJson (glued - solved)),
      ("entries_and_call_free", toJson (basic - glued)), ("kernel_with_calls", toJson (done - basic))])]

/-- Print a timing row per input. The caller interleaves sizes and records a warmup. -/
def main (argv : List String) : IO UInt32 := do
  let [path] := argv | throw (IO.userError "expected a JSON array file")
  let cases ← IO.ofExcept (← readData path).getArr?
  let some first := cases[0]? | throw (IO.userError "empty phase inventory")
  let initial ← IO.ofExcept (first.getObjValAs? String "sierra")
  IO.ofExcept (controls (← IO.ofExcept (V1.Sierra.parse (← readData initial))))
  for input in cases do
    let row ← timePhases input
    IO.println row.compress
  return 0
