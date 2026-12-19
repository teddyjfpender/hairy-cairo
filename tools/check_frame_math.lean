import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.SierraCasm.AutomaticRun

/-! Exercise genuine frame prefixes with uninitialized cells, and reject
changes to entry ownership, layouts, offsets or AP reservation. -/

open HairyCairoChecker HairyCairoChecker.Math HairyCairoChecker.Math.Frame
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Math.Frame MathFrame

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError s!"[OBL-LF-REFINE] local frame: {msg}")

private def arg (n : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson n)])]

private def unary (name : String) (n : Nat) : V1.Decl := ⟨name, [arg n]⟩

private def controls (n : Nat) : List V1.SBranch := [⟨none, [n]⟩]
private def empty : List V1.SBranch := [⟨none, []⟩]

private def fixture : V1.Sierra :=
  { types := [(1, ⟨"felt252", []⟩), (3, unary "Array" 1), (5, unary "Uninitialized" 1),
      (7, unary "Uninitialized" 3)],
    sizes := [(1, ⟨1, true⟩), (3, ⟨2, true⟩), (5, ⟨1, false⟩), (7, ⟨2, false⟩)],
    funcs := [⟨17, 0, [], []⟩, ⟨23, 1, [], []⟩],
    libfuncs := [(0, unary "alloc_local" 1), (1, unary "alloc_local" 3),
      (2, ⟨"finalize_locals", []⟩), (3, ⟨"jump", []⟩), (4, ⟨"disable_ap_tracking", []⟩)],
    stmts := #[.ret [], .invoke 0 [] (controls 8), .invoke 1 [] (controls 9),
      .invoke 2 [] empty, .ret []] }

private def cert : V1.Cert :=
  ⟨.cairo222, true, 4, [[], []], [some 0, some 1], #[
    ⟨0, "return", 0, [], []⟩,
    ⟨1, "alloc_local", 0, [⟨some 0, [localCells 0 1]⟩], []⟩,
    ⟨1, "alloc_local", 0, [⟨some 0, [localCells 1 2]⟩], []⟩,
    ⟨1, "finalize_locals", 0, [⟨some 3, []⟩], []⟩, ⟨3, "return", 0, [], []⟩]⟩

private def casm : V1.Casm :=
  ⟨none, ([17] ++ wordsOf (reservation 3).code ++ [29]).toArray, []⟩

private def hits (p : V1.Sierra) (c : V1.Casm) (t : V1.Cert) :=
  (Coverage.rows p c t {}).filterMap fun r => match r with
    | .invoked id _ (some v) => if v == version then some id else none
    | _ => none

private def synthetic : IO Unit := do
  let p := fixture
  let c := casm
  let t := cert
  require (hits p c t == [0, 1, 2]) "valid two-slot frame"
  let closed := fun program => (hits program c t).isEmpty
  for i in [1, 2, 3] do
    for j in [0, 4] do
      let jump := V1.SStmt.invoke 3 [] [⟨some i, []⟩]
      require (closed {p with stmts := p.stmts.set! j jump}) "branch into prefix"
    require (closed {p with funcs := p.funcs ++ [⟨89, i, [], []⟩]}) "overlapping owner"
    require ((hits p c {t with stmts := t.stmts.set! i {t.stmts[i]! with pc := 0}}).isEmpty)
      "broken prefix PC"
  for (i, st) in [(0, V1.SStmt.invoke 4 [] empty), (1, .invoke 0 [7] (controls 8)),
      (2, .invoke 1 [] (controls 8)), (2, .invoke 1 [] [⟨some 3, [9]⟩]),
      (2, .invoke 0 [] (controls 9)), (3, .invoke 2 [8] empty), (3, .invoke 2 [] (controls 10)),
      (4, .invoke 2 [] empty), (4, .invoke 0 [] (controls 12))] do
    require (closed {p with stmts := p.stmts.set! i st}) "successor, arity, variable or type"
  for bad in [{p with funcs := []}, {p with funcs := [⟨17, 0, [], []⟩, ⟨23, 1, [(9,1)], []⟩]},
      {p with sizes := p.sizes ++ [(1, ⟨2, true⟩)]}, {p with declared := [(3, [true,true,true,false])]},
      {p with declared := [(7, [false,true,true,false])]},
      {p with types := p.types ++ [(13, unary "Uninitialized" 3)]},
      {p with types := p.types ++ [(13, unary "Array" 1)]},
      {p with types := p.types.set 3 (7, unary "Uninitialized" 1)},
      {p with types := p.types.set 3 (7, unary "NonZero" 3)},
      {p with types := p.types.set 1 (3, unary "Array" 3)},
      {p with types := p.types.set 1 (3, unary "Array" 7)},
      {p with libfuncs := p.libfuncs.set 1 (1, ⟨"alloc_local", [arg 3, arg 1]⟩)},
      {p with libfuncs := p.libfuncs.set 2 (2, unary "finalize_locals" 1)}] do
    require (closed bad) "alias, unsupported type or false layout"
  for refs in [localCells 0 2, localCells 2 2, localCells 1 1, (localCells 1 2).reverse,
      [.deref ⟨.fp, -1⟩, .deref ⟨.fp, 0⟩], [.deref ⟨.ap, 1⟩, .deref ⟨.ap, 2⟩]] do
    let bad := {t.stmts[2]! with branches := [⟨some 0, [refs]⟩]}
    require ((hits p c {t with stmts := t.stmts.set! 2 bad}).isEmpty) "stale FP reference"
  for bad in [{t with entries := [some 0, some 2]}, {t with entries := [some 0, none]},
      {t with stmts := t.stmts.set! 0 {t.stmts[0]! with pc := 2}},
      {t with stmts := t.stmts.set! 3 {t.stmts[3]! with branches := [⟨some 4, []⟩]}},
      {t with stmts := t.stmts.set! 2 {t.stmts[2]! with impl := "uncertified"}},
      {t with stmts := t.stmts.set! 1 {t.stmts[1]! with hints := [(1,"extra")]}}] do
    require ((hits p c bad).isEmpty) "certificate entry, PC, AP or instruction"
  for i in [1, 2] do
    require ((hits p {c with hints := [(i, ["extra"])]} t).isEmpty) "hint"
    for delta in [(1 : Int), -1, PRIME, -PRIME] do
      let changed := c.bytecode.set! i (c.bytecode[i]! + delta)
      require ((hits p {c with bytecode := changed} t).isEmpty) "signed instruction word"

private def machine : IO Unit := do
  let x : Local := ⟨2, 5, 8, 1⟩
  let y : Local := ⟨3, 7, 9, 2⟩
  require (decide (Admitted [x,y]) && offset [x,y] 1 == 1 && size [x,y] == 3 &&
    !decide (Admitted [x,x]) && !decide (Admitted [{x with width := 0}, y]) &&
    !decide (Admitted [{x with width := 32766}, y])) "frame bounds"
  for n in [1, 2, 3, 17, 255, 256, 32767] do
    require (decide (Admitted [{x with width := n}])) "positive frame"
    let start : Registers := ⟨0, 16, 16⟩
    let mem := image n 0 [9, 11]
    let some step := V1.Automatic.hop mem start | throw (IO.userError "reservation did not execute")
    require (step.val == ⟨2, 16+n, 16⟩ && (wordsOf (reservation n).code).length == 2) "actual VM step"
  for raw in [([0, 0] : List Felt), [1, 2], [Felt.ofInt (-1), 31]] do
    let mem := image 3 1 raw
    require ((localCells 1 2).eval mem ⟨0,16,16⟩ == some raw &&
      erase y 0 [raw] == token y && erase y 1 [raw] != token y && erase y 0 [[1]] != token y)
      "uninitialized cells or token width"

private def names := ["alloc_local", "finalize_locals", "store_local"]

private def profile (root release : String) (target : V1.Upstream)
    (certs : Option System.FilePath) : IO Unit := do
  let mut decls := []
  let mut uses := []
  for entry in ← System.FilePath.readDir root do
    let file := entry.path / "program.sierra.json"
    unless ← file.pathExists do continue
    let p ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file) >>= V1.Sierra.parse)
    let locals := p.libfuncs.filter fun (_, d) => names.contains d.generic
    if locals.isEmpty then continue
    for (_, d) in locals do
      decls := d.generic :: decls
      if d.generic == "finalize_locals" then require d.args.isEmpty "generic arguments"
      else require (((argument d).bind (storage p)).isSome) "unsupported storage"
    let mut actual := #[]
    if let some dir := certs then
      let c ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (entry.path / "program.casm.json")) >>= V1.Casm.parse)
      let f := dir / release / entry.fileName / "cert.json"
      let t ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile f) >>= V1.Cert.parse)
      require (c.upstream == some target && t.upstream == target) "producer version"
      actual := (Coverage.rows p c t {}).toArray
    for i in [:p.stmts.size] do
      let some (.invoke id args bs) := p.stmts[i]? | continue
      let some d := locals.lookup id | continue
      let store := d.generic == "store_local"
      let [⟨none, results⟩] := bs | throw (IO.userError "non-fallthrough local")
      require (args.length == (if store then 2 else 0) &&
        results.length == (if d.generic == "finalize_locals" then 0 else 1)) "arity"
      if certs.isSome then
        let some (.invoked j name rules) := actual[i]? | throw (IO.userError "missing row")
        require (j == id && name == d.generic && (rules == some version) == !store)
          s!"wrong frame claim in {entry.fileName} at {i}"
      uses := d.generic :: uses
  require (names.map decls.count == [67,23,67] && names.map uses.count == [137,46,137]) "coverage drift"
  IO.println s!"{version} {release} 137 allocations, 46 reservations and 137 stores outside this rule. Certificate replay {certs.isSome}."

/-- Optional certificate replay uses the release and program directory names. -/
def main (args : List String) : IO Unit := do
  let certs ← match args with
    | [] | ["--require-latest"] => pure none
    | ["--certificates", dir] => pure (some (System.FilePath.mk dir))
    | _ => throw (IO.userError "expected --require-latest or --certificates directory")
  require (version == "hc-math/frame/v1") "version"
  synthetic
  machine
  profile "../conformance/corpus" "2.19.6" .cairo219 certs
  let latest := "../build/targets/2.22.0/corpus"
  if !args.isEmpty || (← System.FilePath.pathExists latest) then
    profile latest "2.22.0" .cairo222 certs
