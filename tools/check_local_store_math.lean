import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Sha256

open HairyCairoChecker HairyCairoChecker.Math HairyCairoChecker.Math.LocalStore
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Math.LocalStore MathLocalStore

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError s!"[OBL-LF-REFINE] store_local: {msg}")

private def arg (n : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson n)])]

private def unary (name : String) (n : Nat) : V1.Decl := ⟨name, [arg n]⟩

private def out (results : List Nat) : List V1.SBranch := [⟨none, results⟩]

-- A second push moves the first stack reference. This exercises the
-- reference shift in a successful complete function on each profile.
private def fixture : V1.Sierra :=
  { types := [(1, ⟨"felt252", []⟩), (2, unary "Uninitialized" 1), (3,⟨"u32", []⟩)],
    sizes := [(1, ⟨1, true⟩), (2, ⟨1, false⟩), (3, ⟨1, true⟩)],
    funcs := [⟨0, 0, [(6,1),(7,1)], [1,1]⟩],
    libfuncs := [(0, unary "alloc_local" 1), (1, ⟨"finalize_locals", []⟩),
      (2, unary "store_temp" 1), (3, unary "store_local" 1), (4, unary "store_temp" 3)],
    stmts := #[.invoke 0 [] (out [8]), .invoke 1 [] (out []), .invoke 2 [6] (out [9]),
      .invoke 2 [7] (out [10]), .invoke 3 [8,9] (out [11]), .invoke 2 [11] (out [12]),
      .ret [10,12]] }

private def cert (target : V1.Upstream) : V1.Cert :=
  ⟨target, true, 7, [[[.deref ⟨.fp,-4⟩], [.deref ⟨.fp,-3⟩]]], [some 0], #[
    ⟨0, "alloc_local", 0, [⟨some 0, [localCells 0 1]⟩], []⟩,
    ⟨0, "finalize_locals", 0, [⟨some 1, []⟩], []⟩,
    ⟨2, "store_temp", 0, [⟨some 1, [stackRef 1]⟩], []⟩,
    ⟨3, "store_temp", 0, [⟨some 1, [stackRef 1]⟩], []⟩,
    ⟨4, "store_local", 0, [⟨some 0, [localCells 0 1]⟩], []⟩,
    ⟨5, "store_temp", 0, [⟨some 1, [stackRef 1]⟩], []⟩,
    ⟨6, "return", 0, [], []⟩]⟩

private def casm (target : V1.Upstream) : V1.Casm :=
  let push := fun (offset : Int) => (⟨.assertEq ⟨.ap, 0⟩ (.deref ⟨.fp, offset⟩), true⟩ : Instr)
  ⟨some target, (wordsOf ((MathFrame.reservation 1).code ++
    [push (-4), push (-3), instruction ⟨1,0,2⟩, push 0, retInstr])).toArray, []⟩

private def covered (rows : List Coverage.Row) (i : Nat) : Bool :=
  match rows[i]? with
  | some (Coverage.Row.invoked _ "store_local" (some v)) => v == version
  | _ => false

private def synthetic (target : V1.Upstream) : IO Unit := do
  let c := casm target
  let t := cert target
  let p := fixture
  let h ← IO.ofExcept (verify p c t {})
  require (covered (Coverage.rows p c t {} (some h)) 4 && !covered (Coverage.rows p c t {}) 4)
    "complete and unchecked modes"
  let wrong := {p with stmts := p.stmts.set! 2 (.invoke 4 [6] (out [9]))}
  let other ← IO.ofExcept (verify wrong c t {})
  require (!covered (Coverage.rows wrong c t {} (some other)) 4) "same-size nominal source swap"
  let s : Site := ⟨c, t, 4, [8,9], out [11]⟩
  let receipt : Bound p (some s) := ⟨s, rfl, {}, h⟩
  let ctx := V1.implCtx {} c t 4
  let d := unary "store_local" 1
  let some selected := resolve p d ctx receipt | throw (IO.userError "no store instance")
  let q := selected.val
  require (q.access == ⟨1,0,2⟩ && q.source == ⟨9,2,0⟩ && q.key.item.wrapper == 2)
    "allocation, AP reference or source position"
  let r := h.val
  for bad in [unary "store_local" 3, unary "store_local" 2, unary "store_temp" 1,
      ⟨"store_local", [arg 1, arg 1]⟩, ⟨"store_local", []⟩] do
    require ((resolve p bad ctx receipt).isNone) "declaration or nominal argument"
  for bad in [{q.source with position := 1}, {q.source with producer := 3},
      {q.source with var := 10}, {q.source with var := 8}] do
    require (!decide (Ready p d s r {q with source := bad})) "source identity"
  let edits := fun i st => {p with stmts := p.stmts.set! i st}
  for bad in [edits 4 (.invoke 3 [9,8] (out [11])), edits 4 (.invoke 3 [8,8] (out [11])),
      edits 4 (.invoke 3 [8,9] (out [8])), edits 3 (.invoke 2 [8] (out [10])),
      edits 3 (.invoke 2 [9] (out [10])), edits 3 (.invoke 2 [7] (out [9])),
      edits 2 (.invoke 2 [6] [⟨none,[9]⟩, ⟨some 4,[]⟩]),
      edits 1 (.invoke 1 [] [⟨none,[]⟩, ⟨some 5,[]⟩]),
      edits 5 (.invoke 3 [8,11] (out [12])), edits 6 (.ret [8,12])] do
    let some (V1.SStmt.invoke _ args branches) := bad.stmts[4]? | throw (IO.userError "missing mutation")
    require (!decide (Ready bad d {s with args, branches} r q)) "duplicate, dropped, redefined or joined"
  let atStore := fun a => {r with envs := r.envs.set! 4 (some a)}
  for bad in [atStore [(8,localCells 0 1),(9,stackRef 1)],
      atStore [(8,localCells 1 1),(9,[.deref ⟨.ap,-2⟩])],
      atStore [(9,[.deref ⟨.ap,-2⟩])], {r with envs := r.envs.set! 2 (some [])}] do
    require (!decide (Ready p d s bad q)) "stale reference or lost token"
  for depth in [0,1,3,32769] do
    require (!decide (PlacedAt p d ctx s r {q with depth})) "wrong AP displacement"
  for delta in [(1 : Int), -1, PRIME, -PRIME] do
    let bad := {c with bytecode := c.bytecode.set! 4 (c.bytecode[4]! + delta)}
    require (!decide (PlacedAt p d ctx {s with image := bad} r q)) "changed signed word"
  let hints := {c with hints := [(4,["extra"])]}
  require (!decide (PlacedAt p d ctx {s with image := hints} r q)) "unexpected hint"
  for bad in [{t with complete := false}, {t with entries := [none]},
      {t with stmts := t.stmts.set! 4 {t.stmts[4]! with pc := 3}},
      {t with stmts := t.stmts.set! 4 {t.stmts[4]! with branches := [⟨some 1,[localCells 0 1]⟩]}},
      {t with stmts := t.stmts.set! 2 {t.stmts[2]! with branches := [⟨some 1,[localCells 0 1]⟩]}}] do
    require ((verify p c bad {}).toOption.isNone) "incomplete or incorrect certificate"

  -- Isolate the token accounting check. The second arm explicitly drops
  -- the token and then returns. This synthetic edit earns no receipt.
  let branch := edits 2 (.invoke 2 [6] [⟨none,[9]⟩, ⟨some 7,[]⟩])
  let cleanup := {branch with
    libfuncs := (5, unary "drop" 2) :: p.libfuncs
    stmts := branch.stmts ++ #[.invoke 5 [8] (out []), .ret []]}
  let paths := {r with envs := r.envs ++ #[some [(8,localCells 0 1)], some []]}
  require (decide (Balanced cleanup paths q.key)) "valid alternate cleanup"
  for op in [unary "drop" 1, unary "dup" 2, unary "store_local" 1] do
    require (!decide (Balanced {cleanup with libfuncs := (5,op) :: p.libfuncs} paths q.key))
      "alternate cleanup type or operation"

  for x in [(0 : Felt),1,127, Felt.ofInt (-1)] do
    let claim := check version q [(2,[x]), (1,[x])]
    let a := result 1 x
    let v := start q.access
    let w := {v with pc := 3}
    require (claim a v w 1 && !claim a v w 0 && !claim a v {w with ap := w.ap+1} 1 &&
      !claim a v {w with fp := w.fp+1} 1 && !claim a v {w with pc := 2} 1 &&
      !claim a {v with ap := v.ap-1} {w with ap := w.ap-1} 1) "registers, placement or step count"
    for bad in [(1, a.2), result 1 (x+1), result 3 x, (0, [])] do
      require (!claim bad v w 1) "nominal result, value or branch"
    for xs in [[(1,[x]), (2,[x])], [(2,[]),(1,[x])], [(2,[x+1]),(1,[x])],
        [(2,[x]),(3,[x])], [(2,[x]),(1,[x,x])]] do
      require (!check version q xs a v w 1) "physical contents, type or arity"

private def machine : IO Unit := do
  for a in [(⟨1,0,1⟩ : Access), ⟨7,4,9⟩, ⟨32767,32766,32768⟩] do
    let x := Felt.ofInt (-1)
    let mem := image a x
    let v := start a
    let some next := V1.Automatic.hop mem v | throw (IO.userError "store did not execute")
    require (next.val == {v with pc := 3} && mem (16+a.slot) == some x &&
      mem (v.ap-a.depth) == some x) "execution, source or destination"
    for address in [16+a.slot, v.ap-a.depth] do
      let bad := fun i => if i = address then some 0 else mem i
      require ((V1.Automatic.hop bad v).isNone) "unsatisfied memory equality"
  for a in [(⟨0,0,1⟩ : Access), ⟨2,2,1⟩, ⟨32768,0,1⟩, ⟨1,0,0⟩, ⟨1,0,32769⟩] do
    require (!decide (Fits a)) "frame, slot or AP depth"

private def boxProgram : V1.Sierra :=
  let user := Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson [7])])]
  { types := [(1, ⟨"felt252", []⟩), (2, ⟨"u32", []⟩), (3, ⟨"Struct", [user,arg 1,arg 2]⟩),
      (4, unary "Uninitialized" 3), (5, unary "Box" 3)],
    sizes := [(1, ⟨1,true⟩), (2, ⟨1,true⟩), (3, ⟨2,true⟩), (4, ⟨2,false⟩), (5, ⟨1,true⟩)],
    funcs := [⟨0,0,[(7,5)],[3]⟩],
    libfuncs := [(0, unary "alloc_local" 3), (1, ⟨"finalize_locals", []⟩),
      (2, unary "unbox" 3), (3, unary "store_local" 3), (4, unary "store_temp" 3)],
    stmts := #[.invoke 0 [] (out [8]), .invoke 1 [] (out []), .invoke 2 [7] (out [9]),
      .invoke 3 [8,9] (out [10]), .invoke 4 [10] (out [11]), .ret [11]] }

private def boxCert (target : V1.Upstream) : V1.Cert :=
  ⟨target, true, 7, [[paramCells 1]], [some 0], #[
    ⟨0, "alloc_local", 0, [⟨some 0, [localCells 0 2]⟩], []⟩,
    ⟨0, "finalize_locals", 0, [⟨some 2, []⟩], []⟩,
    ⟨2, "unbox", 0, [⟨some 0, [unboxRef ⟨.fp,-3⟩ 2]⟩], []⟩,
    ⟨2, "store_local", 0, [⟨some 0, [localCells 0 2]⟩], []⟩,
    ⟨4, "store_temp", 0, [⟨some 2, [stackRef 2]⟩], []⟩,
    ⟨6, "return", 0, [], []⟩]⟩

private def boxImage (target : V1.Upstream) : V1.Casm :=
  let push := fun (i : Int) => (⟨.assertEq ⟨.ap,0⟩ (.deref ⟨.fp,i⟩), true⟩ : Instr)
  let init := fun (i : Int) => (⟨.assertEq ⟨.fp,i⟩ (.doubleDeref ⟨.fp,-3⟩ i), false⟩ : Instr)
  ⟨some target, (wordsOf ((MathFrame.reservation 2).code ++
    [init 0,init 1,push 0,push 1,retInstr])).toArray, []⟩

private def boxSynthetic (target : V1.Upstream) : IO Unit := do
  let p := boxProgram
  let c := boxImage target
  let t := boxCert target
  let checked ← IO.ofExcept (verify p c t {})
  require (covered (Coverage.rows p c t {} (some checked)) 3 && !covered (Coverage.rows p c t {}) 3)
    "box initialization requires a complete proof"
  let s : Site := ⟨c, t, 3, [8,9], out [10]⟩
  let b : Bound p (some s) := ⟨s, rfl, {}, checked⟩
  let ctx := V1.implCtx {} c t 3
  let d := unary "store_local" 3
  let some resolved := LocalBox.resolve p d ctx b | throw (IO.userError "no box specialization")
  let q := resolved.val
  require (q.access == ⟨2,0,2,3⟩ && q.box == 5 && q.ptrVar == 7) "box declaration and offsets"
  let r := checked.val
  for bad in [{q with ptrVar := 9}, {q with box := 4}, {q with depth := 4},
      {q with source := {q.source with position := 1}}] do
    require (!decide (LocalBox.Ready p d {} s r bad)) "wrong box argument, pointer or result"
  for bad in [{p with funcs := [⟨0,0,[(7,1)],[3]⟩]}, {p with types := p.types.set 4 (5,unary "Box" 2)},
      {p with types := p.types ++ [(6,unary "Box" 3)]},
      {p with sizes := p.sizes.set 4 (5,⟨2,true⟩)},
      {p with libfuncs := p.libfuncs.set 2 (2,unary "unbox" 2)},
      {p with libfuncs := p.libfuncs.set 2 (2,unary "rename" 3)}] do
    require (!decide (LocalBox.Ready bad d {} s r q)) "wrong producer or box declaration"
  let raw := unboxRef ⟨.fp,-3⟩ 2
  for src in [raw.reverse, raw.take 1, raw ++ raw, unboxRef ⟨.ap,-3⟩ 2, unboxRef ⟨.fp,-4⟩ 2] do
    let bad := {t.stmts[2]! with branches := [⟨some 0,[src]⟩]}
    let atProducer := {s with cert := {t with stmts := t.stmts.set! 2 bad}}
    require (!decide (LocalBox.Ready p d {} atProducer r q)) "wrong order, register or width"
  let addresses := [2,3]
  for j in addresses do
    for delta in [(1 : Int), -1, PRIME, -PRIME] do
      let changed := {c with bytecode := c.bytecode.set! j (c.bytecode[j]! + delta)}
      require (!decide (LocalBox.PlacedAt p d ctx {s with image := changed} r q)) "box store word"
    let hinted := {c with hints := [(j,["extra"])]}
    require (!decide (LocalBox.PlacedAt p d ctx {s with image := hinted} r q)) "box store hint"
  let a := q.access
  let x := [Felt.ofInt (-1), Felt.ofNat' (2^32-1)]
  let y := [Felt.ofInt (-1), Felt.ofNat' (2^32)]
  let v := MathLocalBox.state a 0
  let w := MathLocalBox.state a 2
  let ptr := Felt.ofNat' (MathLocalBox.base a)
  let claim := LocalBox.check version q ptr [(4,x),(3,x)]
  let answer := HairyCairoSpec.Math.LocalBox.result 3 x
  require (claim answer v w 2 && !claim answer v w 1 && !claim answer v {w with ap := w.ap+1} 2 &&
    !claim (0,[(3,x.reverse)]) v w 2 && !claim (1,answer.2) v w 2) "ordered result or transfer"
  let physical := fun p old xs => LocalBox.check version q p [(4,old),(3,xs)]
    (HairyCairoSpec.Math.LocalBox.result 3 xs) v w 2
  require (!physical ptr x.reverse x && !physical ptr y y && !physical ptr (x.take 1) (x.take 1) &&
    !physical (Felt.ofNat' v.fp) x x && !physical (Felt.ofNat' (2^64-2)) x x)
    "filler, bounded payload or overlapping heap"
  let mem := MathLocalBox.image a x
  for j in [:2] do
    let before := MathLocalBox.state a j
    let after := MathLocalBox.state a (j+1)
    require ((V1.Automatic.hop mem before).any (·.val == after)) "indirect assertion"
    for cell in [v.fp+j, ptr.val+j, v.fp-a.depth] do
      let bad := fun i => if i = cell then some 0 else mem i
      require ((V1.Automatic.hop bad before).isNone) "mismatched destination, heap or pointer"
  for bad in [{a with depth := 2}, {a with width := 1}, {a with slot := 1},
      {a with frame := 32768}, {a with depth := 32769}] do
    require (!decide (HairyCairoSpec.Math.LocalBox.Fits bad)) "address bounds"


private def boxes : List (String × Nat × Nat × Nat × Nat × Nat) :=
  [("tx_nonce_hash",239,238,6,4,5), ("tx_nonce_hash",477,476,10,4,7),
    ("tx_nonce_hash",749,748,9,4,6), ("tx_nonce_hash",1021,1020,15,4,8),
    ("account_multisig",590,582,9,2,9)]

-- Pin positions and actual AP depths, including the one ordinary AP input
-- where another branch can enter the source suffix and coverage must fail.
private def expected (target : V1.Upstream) : List (String × Nat × Nat) :=
  [("sha512_block", if target == .cairo219 then 61 else 65, 6), ("dict_entry",51,6),
   ("erc20_allowance",311,7), ("erc20_transfer",179,8), ("serde_roundtrip",108,2),
   ("range_signed",52,5), ("generics_traits",28,7), ("tx_nonce_hash",72,7),
   ("tx_nonce_hash",73,6), ("tx_nonce_hash",74,5), ("multicall_calldata",475,10),
   ("merkle_claim",197,9), ("merkle_claim",215,12), ("account_multisig",65,5),
   ("account_multisig",151,6), ("account_multisig",330,16), ("option_result",132,8),
   ("boxes_spans",154,27), ("boxes_spans",155,8), ("range_iterator",53,5),
   ("range_iterator",63,5), ("recursion_fib",51,4), ("recursion_fib",114,4),
   ("sn_calls",475,5), ("sn_calls",484,5), ("sn_calls",493,5), ("sn_calls",502,5),
   ("sn_calls",512,5)]

private def replay (file dir : System.FilePath) (name : String) (p : V1.Sierra)
    (target : V1.Upstream) : IO (List String) := do
  let read := fun path => do IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let c ← IO.ofExcept (V1.Casm.parse (← read (file / "program.casm.json")))
  let t ← IO.ofExcept (V1.Cert.parse (← read (dir / "cert.json")))
  require (t.upstream == target && c.upstream == some target) "profile mismatch"
  let costs ← IO.ofExcept (Gas.Costs.parse (← read (dir / "costs.json")) target)
  for (i, ap) in costs.apChanges do
    require (t.stmts[i]?.map (·.align) == some ap) "statement AP alignment"
  let digest := Sha256.hexDigest (← IO.FS.readBinFile (file / "program.sierra.json"))
  let gas ← IO.ofExcept (Gas.solveMeta p costs digest)
  let m : V1.Meta := {gas, usages := costs.usages.filter fun row => row.2.any (· != 0)}
  let checked ← IO.ofExcept (verify p c t m)
  let rows := (Coverage.rows p c t m (some checked)).toArray
  let mut kinds := []
  for i in [:p.stmts.size] do
    let some (.invoke id args bs) := p.stmts[i]? | continue
    let some d := p.libfuncs.lookup id | continue
    unless d.generic == "store_local" do continue
    let some (Coverage.Row.invoked actual op rules) := rows[i]? | throw (IO.userError "missing row")
    require (id == actual && op == d.generic) "wrong row identity"
    let some e := V1.envAt checked.val.envs i | throw (IO.userError "missing environment")
    let some [dest, value] := Refine.Env.get e args | throw (IO.userError "missing arguments")
    let tag := s!"{name} at {i}"
    let s : Site := ⟨c,t,i,args,bs⟩
    let h : Bound p (some s) := ⟨s,rfl,m,checked⟩
    let ctx := V1.implCtx m c t i
    let kind ← if dest.length != 1 then do
        if let some selected := LocalBox.resolve p d ctx h then
          let q := selected.val
          require (boxes.contains (name,i,q.source.producer,q.access.slot,q.access.width,q.depth))
            s!"unexpected box source in {tag}"
          pure "box"
        else pure "multi"
      else if (Store.resolve p ⟨"store_temp",d.args⟩).isNone then pure "opaque"
      else if let [.deref ⟨.ap, off⟩] := value then do
        require ((expected target).contains (name, i, (-off).toNat)) s!"AP reference changed in {tag}"
        let selected := resolve p d ctx h
        if name == "option_result" then
          require (selected.isNone) "unresolved incoming branch"
          pure "join"
        else
          require (selected.isSome) s!"missing evidence in {tag}"
          pure "covered"
      else pure "deferred"
    require (rules == (if kind == "covered" || kind == "box" then some version else none)) s!"wrong rule in {tag}"
    kinds := kind :: kinds
  return kinds

private def profile (root release : String) (target : V1.Upstream)
    (certs : Option System.FilePath) : IO Unit := do
  let mut decls := 0
  let mut count := 0
  let mut sites := 0
  let mut kinds := []
  for entry in ← System.FilePath.readDir root do
    let file := entry.path / "program.sierra.json"
    unless ← file.pathExists do continue
    let p ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file) >>= V1.Sierra.parse)
    let localDecls := p.libfuncs.filter fun (_, d) => d.generic == "store_local"
    if localDecls.isEmpty then continue
    decls := decls + localDecls.length
    for i in [:p.stmts.size] do
      let some (.invoke id args bs) := p.stmts[i]? | continue
      let some d := localDecls.lookup id | continue
      count := count+1
      let [v,x] := args | throw (IO.userError "wrong arguments")
      let [⟨none,[_]⟩] := bs | throw (IO.userError "wrong result")
      let some ty := Frame.argument d | throw (IO.userError "wrong type")
      require (v != x && (Frame.storage p ty).isSome) "allocation declaration"
      if (expected target).any (fun a => a.1 == entry.fileName && a.2.1 == i) then
        sites := sites+1
        require ((Store.resolve p ⟨"store_temp",d.args⟩).isSome &&
          (p.sizes.lookup ty).any (·.size == 1)) "lost ordinary payload"
    if let some dir := certs then
      kinds := (← replay entry.path (dir / release / entry.fileName) entry.fileName p target) ++ kinds
  require (decls == 67 && count == 137 && sites == 28) "declaration or position drift"
  if certs.isSome then
    require (["covered","box","multi","opaque","deferred","join"].map kinds.count == [27,5,53,30,21,1])
      "coverage or refusal drift"
    IO.println s!"{version} {release} 27 direct and 5 boxed stores checked. 53 other multi-cell, 30 opaque, 21 deferred and one source join excluded."
  else
    IO.println s!"{version} {release} 67 declarations, 137 stores. No artifact coverage claimed without receipts."

/-- Pass --certificates DIR for DIR/release/program/{cert,costs}.json. -/
def main (args : List String) : IO Unit := do
  let certs ← match args with
    | [] | ["--require-latest"] => pure none
    | ["--certificates", dir] => pure (some (System.FilePath.mk dir))
    | _ => throw (IO.userError "expected --require-latest or --certificates directory")
  require (version == "hc-math/local-store/v1") "version"
  machine
  boxSynthetic .cairo219
  boxSynthetic .cairo222
  synthetic .cairo219
  synthetic .cairo222
  profile "../conformance/corpus" "2.19.6" .cairo219 certs
  let latest := "../build/targets/2.22.0/corpus"
  if !args.isEmpty || (← System.FilePath.pathExists latest) then
    profile latest "2.22.0" .cairo222 certs
