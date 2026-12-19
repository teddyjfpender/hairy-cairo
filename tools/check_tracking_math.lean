import HairyCairoChecker.Math.Coverage

/-! Exercise AP tracking separately from the arithmetic effect on AP. -/

open HairyCairoChecker HairyCairoChecker.Math HairyCairoChecker.Math.Tracking
open HairyCairoSpec HairyCairoSpec.Math.Tracking HairyCairoSpec.Refine.MathTracking
open HairyCairoSpec.Casm

private def require (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError s!"[OBL-LF-REFINE] AP tracking: {msg}")

private def casesToCheck : List (Op × String × Impl × Option Nat × Nat × Nat) :=
  [(.enable, "enable_ap_tracking", .passthrough, some 0, 21, 34),
   (.disable, "disable_ap_tracking", .passthrough, some 0, 47, 295),
   (.revoke, "revoke_ap_tracking", .revokeAp, none, 1, 1)]

private def program (d : V1.Decl) (args : List Nat) (bs : List V1.SBranch) : V1.Sierra :=
  { types := [], funcs := [], sizes := [], libfuncs := [(1, d)], stmts := #[.invoke 1 args bs, .ret []] }

private def fixtures (op : Op) (name : String) (expected : Impl) (marker : Option Nat) : IO Unit := do
  let d : V1.Decl := ⟨name, []⟩
  let bs : List V1.SBranch := [⟨none, []⟩]
  let first : V1.CStmt := ⟨2, expected.certName, 0, [⟨marker, []⟩], []⟩
  let next : V1.CStmt := ⟨2, "return", 0, [], []⟩
  let t : V1.Cert := ⟨.cairo222, true, 3, [], [], #[first, next]⟩
  let c : V1.Casm := ⟨none, #[17, 19, 23], [(2, ["hint at next instruction"])]⟩
  let passes := fun a args branches image cert =>
    match Coverage.rows (program a args branches) image cert {} with
    | [.invoked 1 generic (some rules), .returned] => generic == a.generic && rules == version
    | _ => false
  let p := program d [] bs
  let ctx := V1.implCtx {} c t 0
  require (passes d [] bs c t && (Coverage.classify p d ctx).isNone) "placement evidence"
  require (ofName name == some op && p.implFor d ctx == some expected &&
    Executable.run ⟨fun _ => none, 0⟩ 0 expected [] == some (0, [])) "registry/evaluator"
  let some code := expected.build (-19) [] | throw (IO.userError "empty builder refused")
  require (code.size == 0 && code.rcBase.isNone && code.rcUses == 0 &&
    code.branches.length == 1) "nonempty code or builtin"
  let claim := check version d ctx op [] answer
  for s in [Registers.mk 0 0 0, ⟨2, 27, 13⟩, ⟨2^64-1, 2^64-1, 2^64-1⟩] do
    require (claim s s 0 marker && !claim s s 1 marker) "step count"
    for wrong in [{s with pc := s.pc+1}, {s with ap := s.ap+1}, {s with fp := s.fp+1}] do
      require (!claim s wrong 0 marker) "changed register"
    for ap in [some 1, none, some 0] do
      require (claim s s 0 ap == (ap == marker)) "wrong AP report"
    require (!check version d ctx op [[]] answer s s 0 marker &&
      !check version d ctx op [] ⟨0, [[]]⟩ s s 0 marker &&
      !check version d ctx op [] ⟨1, []⟩ s s 0 marker &&
      !check "hc-math/ap-tracking/v0" d ctx op [] answer s s 0 marker) "bad tuple or version"
  for bad in [⟨name, [.null]⟩, ⟨name ++ "_extra", []⟩, ⟨"passthrough", []⟩] do
    require (!(passes bad [] bs c t)) "wrong declaration"
  require (!(passes d [1] bs c t)) "input"
  for bad in [[], bs ++ bs, [⟨some 1, []⟩], [⟨none, [1]⟩]] do
    require (!(passes d [] bad c t)) "wrong branch"
  for bad in [{first with pc := 1}, {first with hints := [(2, "stale")]},
      {first with align := 1}, {first with impl := "uncertified"}, {first with branches := []},
      {first with branches := first.branches ++ first.branches},
      {first with branches := [⟨marker, [[]]⟩]},
      {first with branches := [⟨if marker.isSome then none else some 0, []⟩]},
      {first with branches := [⟨some 1, []⟩]}] do
    require (!(passes d [] bs c {t with stmts := #[bad, next]})) "stale metadata"
  for bad in [{t with codeSize := 2}, {t with codeSize := 4}, {t with stmts := #[first]},
      {t with stmts := #[first, {next with pc := 1}]}] do
    require (!(passes d [] bs c bad)) "missing successor or invalid position"

private def artifacts (dir cert : System.FilePath) (upstream : V1.Upstream)
    (p : V1.Sierra) : IO (Array Coverage.Row) := do
  let c ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "program.casm.json")) >>= V1.Casm.parse)
  let t ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile cert) >>= V1.Cert.parse)
  require (c.upstream == some upstream && t.upstream == upstream) "wrong producer"
  return (Coverage.rows p c t {}).toArray

private def profile (root : String) (versionName : String) (upstream : V1.Upstream)
    (certs : Option System.FilePath) : IO Unit := do
  let mut declarations := []
  let mut uses := []
  for entry in ← System.FilePath.readDir root do
    let file := entry.path / "program.sierra.json"
    unless ← file.pathExists do continue
    let p ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file) >>= V1.Sierra.parse)
    let names := p.libfuncs.filter fun (_, d) => (ofName d.generic).isSome
    if names.isEmpty then continue
    for (_, d) in names do
      require d.args.isEmpty "type parameters"
      declarations := d.generic :: declarations
    let rows ← match certs with
      | some dir => artifacts entry.path (dir / versionName / entry.fileName / "cert.json") upstream p
      | none => pure #[]
    for i in [:p.stmts.size] do
      let some (.invoke id args bs) := p.stmts[i]? | continue
      let some d := names.lookup id | continue
      let [⟨none, []⟩] := bs | throw (IO.userError "nonempty continuation")
      require (args.isEmpty && i+1 < p.stmts.size) "wrong input or missing successor"
      if certs.isSome then
        let some (.invoked j name (some rules)) := rows[i]?
          | throw (IO.userError s!"missing placement in {entry.fileName} at {i}")
        require (j == id && name == d.generic && rules == version) "artifact classification"
      uses := d.generic :: uses
  for (_, name, _, _, count, calls) in casesToCheck do
    require (declarations.count name == count && uses.count name == calls) s!"{name} counts"
  IO.println s!"{version} {versionName} checked {declarations.length} declarations and {uses.length} uses. Certificate replay {certs.isSome}."

/-- The optional certificate tree is grouped by release and program name. -/
def main (args : List String) : IO Unit := do
  let certs ← match args with
    | [] | ["--require-latest"] => pure none
    | ["--certificates", dir] => pure (some (System.FilePath.mk dir))
    | _ => throw (IO.userError "expected --require-latest or --certificates directory")
  require (version == "hc-math/ap-tracking/v1") "version"
  for (op, name, kind, marker, _, _) in casesToCheck do fixtures op name kind marker
  profile "../conformance/corpus" "2.19.6" .cairo219 certs
  let latest := "../build/targets/2.22.0/corpus"
  if !args.isEmpty || (← System.FilePath.pathExists latest) then
    profile latest "2.22.0" .cairo222 certs
