import HairyCairoChecker.SierraCasm.Terminal
import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.LirSierra
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Sha256

/-! Metered checks of narrowing, address conversion and terminal control flow.
Both routes require a checked receipt. The native route additionally
replays the LIR certificate. The altered inputs below exercise the local
mathematical guard independently of the outer file and gas checks.
-/

open HairyCairoChecker HairyCairoChecker.Math HairyCairoChecker.V1
open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Casm
open Lean (Json)

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError s!"[OBL-LF-REFINE] narrowing: {msg}")

private def load (path : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

private def metered (p : V1.Sierra) (t : Cert) (m k : Json) (sh : String) : Except String Meta := do
  certFields m "metadata" ["format","sierra_sha256","upstream","gas"]
  t.upstream.require m "metadata profile"
  unless (← m.getObjValAs? String "format") == "hc-meta/gas/v1" &&
      (← m.getObjValAs? String "sierra_sha256") == sh &&
      (← m.getObjValAs? (Array Json) "gas").isEmpty do throw "metadata or digest"
  let table ← Gas.Costs.parse k t.upstream
  let solved ← Gas.solveMeta p table sh
  unless solved.isEmpty && table.usages.isEmpty && table.entries.isEmpty do throw "unexpected gas"
  for (i,amount) in table.apChanges do
    unless (t.stmts[i]?.map (·.align)) == some amount do throw s!"alignment at {i}"
  return {gas := solved, usages := table.usages}

private structure Bundle where
  p : V1.Sierra
  c : V1.Casm
  t : Cert
  m : Meta

private def bundle (version : String) (program work : System.FilePath) (native : Bool) :
    IO Bundle := do
  let (sj,sh) ← load (program / "program.sierra.json")
  let (cj,_) ← load (program / "program.casm.json")
  let (tj,_) ← load (work / "cert.json")
  let (metadata,_) ← load (work / "meta.json")
  let (costs,_) ← load (work / "costs.json")
  let c ← IO.ofExcept (V1.Casm.parse cj)
  let t ← IO.ofExcept (Cert.parse tj)
  let producer ← IO.ofExcept (cj.getObjValAs? String "producer")
  require (t.complete && t.upstream.marker == "cairo-lang-" ++ version) "wrong certificate profile"
  let p ← if native then do
      require (c.upstream.isNone && producer == "hc 0.0.0") "wrong native producer"
      let (lj,lh) ← load (work / "lir.json")
      let (wj,_) ← load (work / "lir-cert.json")
      let tr ← IO.ofExcept (LirSierra.check lj sj wj lh sh)
      require (tr.source.metered && tr.source.upstream == t.upstream) "wrong LIR profile"
      pure tr.target
    else do
      require (c.upstream == some t.upstream && producer == "cairo-lang " ++ version) "wrong producer"
      IO.ofExcept (certFields sj "Sierra" ["version","type_declarations","libfunc_declarations",
        "statements","funcs"])
      require ((← IO.ofExcept (sj.getObjValAs? Nat "version")) == 1) "wrong Sierra version"
      IO.ofExcept (LirSierra.typedShape sj)
      IO.ofExcept (V1.Sierra.parse sj)
  let m ← IO.ofExcept (metered p t metadata costs sh)
  return ⟨p,c,t,m⟩

private def declaration (p : V1.Sierra) (i : Nat) : IO (Nat × V1.Decl) := do
  let some (.invoke id _ _) := p.stmts[i]? | throw (IO.userError "not an invocation")
  let some d := p.libfuncs.lookup id | throw (IO.userError "missing declaration")
  return (id,d)

private def alter (p : V1.Sierra) (i : Nat) (update : V1.Decl → V1.Decl) : IO V1.Sierra := do
  let (id,_) ← declaration p i
  return {p with libfuncs := p.libfuncs.map fun (n,d) => (n,if n == id then update d else d)}

private def uncovered (rows : List Coverage.Row) (i : Nat) : Bool :=
  match rows[i]? with
  | some (.invoked _ _ none) => true
  | _ => false

-- This control requires a successful physical receipt. Rejecting a
-- malformed JSON file or losing the invocation does not count.
private def denied (b : Bundle) (p : V1.Sierra) (i : Nat) (reason : String) : IO Unit := do
  let checked ← IO.ofExcept (LocalStore.verify p b.c b.t b.m)
  require (uncovered (Coverage.rows p b.c b.t b.m (some checked)) i) reason

private def placement (b : Bundle) (r : Report) (i : Nat) (op : Impl)
    (refs : List RefExpr) (target : Nat) (code : Compiled) (hints : NarrowSite.Hints) : IO Unit := do
  let some (.invoke _ args bs) := b.p.stmts[i]? | throw (IO.userError "no actual invocation")
  let some row := NarrowSite.read b.p i | throw (IO.userError "not a cast")
  let s : Site := ⟨b.c,b.t,i,args,bs⟩
  let ctx := implCtx b.m b.c b.t i
  let placed := fun a => decide (NarrowSite.Placed b.p ctx b.m a r row op refs target code hints)
  require (placed s) s!"unrecognized physical layout at {i}"
  let some w := b.c.bytecode[s.pc+1]? | throw (IO.userError "missing conditional jump")
  let alias := {b.c with bytecode := b.c.bytecode.set! (s.pc+1) (w + PRIME)}
  require (!placed {s with image := alias}) "equal residue with a different signed word"
  for (offset,_) in hints.entries do
    let changed := {b.c with hints := b.c.hints.map fun (pc,hs) =>
      (pc,if pc == s.pc+offset then ["altered"] else hs)}
    require (!placed {s with image := changed}) "changed hint text"
  let certAt := fun idx update => {b.t with stmts := b.t.stmts.modify idx update}
  let wrong := certAt row.target fun st => {st with pc := st.pc + 1}
  require (!placed {s with cert := wrong}) "changed failure displacement"
  for n in [0,1] do
    let ap := certAt i fun st => {st with branches := st.branches.modify n fun br =>
      {br with apChange := some (br.apChange.getD 0 + 1)}}
    let omitted := certAt i fun st => {st with branches := st.branches.modify n fun br =>
      {br with refsOut := br.refsOut.tail}}
    require (!placed {s with cert := ap} && !placed {s with cert := omitted})
      "AP mismatch or omitted output reference"

private def arg (n : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson n)])]

private def conversions (b : Bundle) (r : Report) : IO Unit := do
  let p := b.p
  let some u64 := NarrowSource.scalarId p "u64" true | throw (IO.userError "missing u64")
  for (i,bits,layout) in [(1,8,MathDowncast.Layout.initial),(13,32,.joined),(25,64,.joined)] do
    let (_,d) ← declaration p i
    let some sig := Downcast.signature p d | throw (IO.userError "unsigned signature")
    let k := sig.val
    require (k.input == 128 && k.output == bits) "mistyped unsigned narrowing"
    placement b r i k.op (MathDowncast.refs layout) 17
      (MathDowncast.compiled layout (2^bits)) (Downcast.hints (2^bits))
    let some row := NarrowSite.read p i | throw (IO.userError "missing cast")
    let u : NarrowSource.Context := ⟨p,b.c,b.t,b.m,r,Downcast.producers p⟩
    require (!NarrowSource.verify u (i+1) i row.x u64) "one-cell value substituted for u128"
    let bad := {p with stmts := p.stmts.modify (i-1) fun stmt => match stmt with
      | .invoke id xs _ => .invoke id xs [⟨none,[]⟩]
      | .ret xs => .ret xs}
    require (!NarrowSource.verify {u with p := bad} (i+1) i row.x k.src) "missing dup results"
    let swapped ← alter p (i-1) fun a => {a with args := [arg u64]}
    denied b swapped i "same-width unsigned dup producer"
    if i > 1 then
      -- Change just one of the two stores feeding this join.
      for j in [i-9, i-3] do
        let some (.invoke _ xs bs) := p.stmts[j]? | throw (IO.userError "missing incoming edge")
        let some (other,_) := p.libfuncs.find? fun (_,f) => f.generic == "store_temp" &&
          NarrowSource.types f == some [u64] | throw (IO.userError "missing u64 store")
        let badStore := {p with stmts := p.stmts.set! j (.invoke other xs bs)}
        denied b badStore i "wrong nominal store on one incoming edge"

private def addresses (b : Bundle) (r : Report) : IO Unit := do
  for (i,other) in [(0,"class_hash"),(11,"contract_address")] do
    placement b r i (.wideInterval (2^251)) MathAddress.refs 28 MathAddress.compiled Address.hints
    let swap ← alter b.p i fun a => {a with generic := other ++ "_try_from_felt252"}
    denied b swap (i+2) "projecting the wrong successful address kind"
    let some q := Address.project b.p r (i+2) | throw (IO.userError "missing projection")
    require (q.layout == .parameter) "checked address cell changed"
  for (i,n,other) in [(22,2748,"class_hash_const"),(24,3567,"contract_address_const")] do
    let swap ← alter b.p i fun a => {a with generic := other}
    denied b swap (i+1) "projecting the wrong address literal"
    let some q := Address.project b.p r (i+1) | throw (IO.userError "missing literal")
    require (q.layout == .literal n) "wrong literal at projection"

private def route (b : Bundle) (name : String) : IO Unit := do
  let replay ← IO.ofExcept (LocalStore.verify b.p b.c b.t b.m)
  require (replay.val.kernel && replay.val.uncertified.isEmpty) "incomplete backend"
  let verified := Coverage.rows b.p b.c b.t b.m (some replay)
  let missing := Coverage.rows b.p b.c b.t b.m
  let expected := if name == "conversions" then [(1,"downcast"),(13,"downcast"),(25,"downcast")]
    else [(0,"contract_address_try_from_felt252"),(2,"contract_address_to_felt252"),
      (11,"class_hash_try_from_felt252"),(13,"class_hash_to_felt252"),
      (23,"contract_address_to_felt252"),(25,"class_hash_to_felt252")]
  let mut actual := []
  for i in [:verified.length] do
    let some (.invoked _ generic version) := verified[i]? | continue
    unless generic == "downcast" || (Address.family generic).isSome do continue
    let v := if generic == "downcast" then "hc-math/downcast/v1" else "hc-math/address/v1"
    require (version == some v && uncovered missing i) s!"row {i} or receipt bypass"
    actual := actual ++ [(i,generic)]
  require (actual == expected) s!"unexpected {name} slots {actual}"
  if name == "conversions" then conversions b replay.val else addresses b replay.val

-- An actual terminal branch prevents total acceptance of the helper
-- even though the closed caller never exercises that branch.
private def terminal (b : Bundle) : IO Unit := do
  let checked ← IO.ofExcept (Terminal.check b.p b.c b.t b.m)
  require (checked.val.kernel && checked.val.uncertified.isEmpty) "terminal backend"
  let [helper,caller] := b.p.funcs | throw (IO.userError "unexpected terminal entry table")
  let run := Terminal.evaluate b.p b.m helper
  let .none ← IO.ofExcept (run [[0]]) | throw (IO.userError "terminal input returned")
  for x in [1,13,PRIME-1] do
    let xs := [[Felt.ofNat' x]]
    require ((← IO.ofExcept (run xs)) == some xs) "nonzero branch"
  require ((← IO.ofExcept (Terminal.evaluate b.p b.m caller [])) == some [[Felt.ofNat' 13]])
    "closed caller"
  require (!(run []).isOk && !(run [[0,0]]).isOk) "bad input became a panic"
  let altered ← alter b.p 3 fun d => {d with generic := "branch_align"}
  require (!(Terminal.analyse altered b.m helper).isOk) "empty branch table without panic"
  let some (.invoke lf args _) := b.p.stmts[(3 : Nat)]? | throw (IO.userError "missing panic")
  let changed := {b.p with stmts := b.p.stmts.setIfInBounds 3 (.invoke lf args [⟨none,[]⟩])}
  require (!(Terminal.analyse changed b.m helper).isOk) "panic gained a continuation"
  require (!(Semantic.check b.p b.c b.t b.m).isOk) "terminal function accepted as total"

/-- Exact paired metered controls for all three programs. -/
def main (args : List String) : IO Unit := do
  let [version,root,work] := args | throw (IO.userError "expected version base scratch")
  require (["2.19.6","2.22.0"].contains version) "unknown version"
  for name in ["conversions","sn_addresses"] do
    let dir := System.FilePath.mk work / name
    let native := dir / "native"
    let a ← bundle version (System.FilePath.mk root / name) dir false
    let b ← bundle version native native true
    require (a.c.bytecode == b.c.bytecode && a.c.hints == b.c.hints) "paired artifact mismatch"
    route a name
    route b name
  let dir := System.FilePath.mk work / "unreachable_branch"
  terminal (← bundle version (System.FilePath.mk root / "unreachable_branch") dir false)
  terminal (← bundle version (dir / "native") (dir / "native") true)
  IO.println s!"{version} checked 18 unsigned and address conversion sites and both terminal programs"
