import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.LirSierra
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Sha256

/-! Metered checks of nominal packet operations on actual native and upstream images.
Both routes require a checked receipt. The native route additionally
replays the LIR certificate. The altered inputs below exercise the local
mathematical guard independently of the outer file and gas checks.
-/

open HairyCairoChecker HairyCairoChecker.Math HairyCairoChecker.V1
open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Casm
open Lean (Json)

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError s!"[OBL-LF-REFINE] packets: {msg}")

private def load (path : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

private def metered (p : V1.Sierra) (t : Cert) (m k : Json) (sh : String) : Except String Meta := do
  certFields m "metadata" ["format","sierra_sha256","upstream","gas"]
  t.upstream.require m "metadata profile"
  unless (← m.getObjValAs? String "format") == "hc-meta/gas/v1" &&
      (← m.getObjValAs? String "sierra_sha256") == sh do throw "metadata or digest"
  let supplied ← (← m.getObjValAs? (List Json) "gas").mapM fun row => do
    certFields row "gas" ["statement","amount"]
    pure ((← row.getObjValAs? Nat "statement"), (← row.getObjValAs? Nat "amount"))
  let table ← Gas.Costs.parse k t.upstream
  let solved ← Gas.solveMeta p table sh
  discard <| Gas.checkAmounts solved supplied
  for (i,amount) in table.apChanges do
    unless (t.stmts[i]?.map (·.align)) == some amount do throw s!"alignment at {i}"
  return {gas := solved, usages := table.usages.filter fun row => row.2.any (· != 0)}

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

-- Mutations of names and nominal slot identities must be rejected even
-- when the physical kernel proof still exists on all the original words.
private def denied (b : Bundle) (p : V1.Sierra) (i : Nat) (reason : String) : IO Unit := do
  let r ← IO.ofExcept (LocalStore.verify p b.c b.t b.m)
  let some (.invoke lf args bs) := p.stmts[i]? | throw (IO.userError "lost invocation")
  let some d := p.libfuncs.lookup lf | throw (IO.userError "lost specialization")
  let s : Site := ⟨b.c,b.t,i,args,bs⟩
  let receipt : LocalStore.Bound p (some s) := ⟨s,rfl,b.m,r⟩
  let result := Coverage.classify p d (implCtx b.m b.c b.t i)
    (Jump.edge p b.t i args bs) (some s) (some receipt)
  require result.isNone reason

private def substitute (b : Bundle) (i j target : Nat) (reason : String) : IO Unit := do
  let some (.invoke _ args bs) := b.p.stmts[i]? | throw (IO.userError "no old statement")
  let some (.invoke lf _ _) := b.p.stmts[j]? | throw (IO.userError "no new specialization")
  denied b {b.p with stmts := b.p.stmts.set! i (.invoke lf args bs)} target reason

private def mismatches (b : Bundle) : IO Unit := do
  substitute b 1 54 4 "wrong same-width struct producer"
  substitute b 10 11 10 "drop on another two-cell type"
  let p := b.p
  let some (.invoke lf args [⟨none,[x,y]⟩]) := p.stmts[(52 : Nat)]? | throw (IO.userError "snapshot shape")
  let swapped := {p with stmts := p.stmts.set! 52 (.invoke lf args [⟨none,[y,x]⟩])}
  denied b swapped 53 "read-only alias substituted for array owner"
  denied b swapped 54 "owner substituted for read-only alias"
  let some (.invoke sid _ _) := p.stmts[(9 : Nat)]? | throw (IO.userError "missing deconstruction")
  let some (_, [.ty id]) := (p.libfuncs.lookup sid).bind Composite.key |
    throw (IO.userError "missing layout")
  let some ("Struct",.user _ :: .ty first :: .ty second :: _) := (p.types.lookup id).bind Composite.key |
    throw (IO.userError "expected nominal members")
  require (first != second && p.typeSize first == some 2 && p.typeSize second == some 2)
    "expected two distinct two-cell members"
  let reordered := {p with types := p.types.map fun (n,d) =>
    match d.args with
    | tag::a::z::as => (n, if n == id then {d with args := tag::z::a::as} else d)
    | _ => (n,d)}
  denied b reordered 10 "swapped first two-cell member"
  denied b reordered 11 "swapped second two-cell member"
  let wrongEntry := {p with funcs := p.funcs.map fun f =>
    if f.entry == 0 then {f with params := f.params.modify 2 fun pair => (pair.1,second)} else f}
  denied b wrongEntry 4 "same-width source parameter of another type"

private def physical (b : Bundle) (r : Report) (q : Composite.Instance) (s : Site) : IO Unit := do
  let u : Composite.Scope b.p := ⟨Composite.graph b.p,s,b.m,r⟩
  let ctx := implCtx b.m b.c b.t s.index
  let valid := fun loc => decide (Composite.Placed {u with site := loc} ctx q)
  require (valid s) "missing verified placement"
  let bad := fun update => {s with cert := {s.cert with stmts := s.cert.stmts.modify s.index fun st =>
    {st with branches := st.branches.modify 0 update}}}
  require (!valid (bad fun br => {br with refsOut := br.refsOut.tail})) "missing result slot"
  require (!valid (bad fun br => {br with apChange := some (br.apChange.getD 0 + 1)})) "bad AP"
  if s.index == 30 then
    require (q.compiled.size > 0) "expected a physical store"
    let some word := b.c.bytecode[s.pc]? | throw (IO.userError "no signed instruction")
    let changed := {b.c with bytecode := b.c.bytecode.set! s.pc (word + PRIME)}
    require (!valid {s with image := changed}) "different signed word with same residue"
  if s.index == 54 then
    let need := Composite.required s q.rule
    let marks := Composite.candidate u need
    require (decide (Composite.Verified u marks need)) "positive source closure"
    for j in [52,53,54] do
      require (!decide (Composite.Verified u (marks.setIfInBounds j []) need))
        s!"omission of required demand {j}"
    let injected := {b.p with stmts := b.p.stmts.modify 51 fun stmt => match stmt with
      | .invoke id xs bs => .invoke id xs (bs ++ [⟨some 54,[]⟩])
      | .ret ys => .ret ys}
    let other : Composite.Scope injected := ⟨Composite.graph injected,s,b.m,r⟩
    require (!decide (Composite.Verified other marks need)) "unchecked extra predecessor"

private def constructor (q : Composite.Instance) (i : Nat) : IO Unit := do
  let .inject v := q.rule | throw (IO.userError "expected injection")
  let (index,tag,cells) := match i with
    | 29 => (0,7,[19])
    | 37 => (1,5,[])
    | 45 => (2,3,[])
    | _ => (3,1,[19])
  require (v.count == 4 && v.index == index && v.member.2 == cells.length && v.capacity == 1)
    "variant or nominal payload changed"
  let xs := [(v.member.1,cells.map Felt.ofNat')]
  let admits := fun (n data : Nat) => Composite.check "hc-math/packet-enum/v1" q.rule xs
    ⟨0,[(v.id,[Felt.ofNat' n,Felt.ofNat' data])],[],0,0⟩
  let payload := cells.headD 0
  require (admits tag payload && !admits (tag+1) payload && !admits tag (payload+1))
    "wrong selector, zero fill or payload"

-- Exact supported and refused rows including statement, generic ID and both
-- physical width lists. This is an additional regression pin. Ten one-cell
-- store_temp sites per profile (array_ops 1, byte_array 1, nested_arrays 3 on
-- each route) store a Box<u32> or Box<bytes31>. The opaque Box domain gives them
-- a direct movement rule, so the initial classification covers them first. The proof
-- replay and the refusal checks above do not use the digest.
private def pin (program : String) (native : Bool) : Nat × String :=
  match program,native with
  | "enum_payloads",false => (89,"9536f76603f44c47ecc5398ec2342f074916adb0758e109f40282b54c5750d2c")
  | "enum_payloads",true => (91,"2c30c7f30971623975564ac15d4d0ad2cc238381d909dc167a0d52e49585c4b1")
  | "array_ops",false => (69,"de0a6f83ec51002eac22ac0895dbfd6ada956e613364bdb5daa20c82ff84bfb9")
  | "array_ops",true => (68,"7fb2a3e612d4d806b9057a32c9b94c8d90fd82bc2e0299ec8f6731f4c93e137b")
  | "match_enum",false => (19,"37069f0de2e3a335049c692926227ac666c6abe4df9fdb8c6c6e5fad65191ce8")
  | "match_enum",true => (19,"37069f0de2e3a335049c692926227ac666c6abe4df9fdb8c6c6e5fad65191ce8")
  | "forward_snapshots",false => (14,"47a46f045c6a22c6d4943f08e0fc21857792689341a00aa2a0a4bcc14d8193da")
  | "forward_snapshots",true => (15,"750c10cdd76b19424b4ac90ac67cc0921f92b93a50df71908e55637db38191ca")
  | "byte_array",false => (96,"3190514b33f3f7cdf44de89d6a16d9756cf5c0763de43dcd51ed6a6b1b16b773")
  | "byte_array",true => (101,"faeb727589a110e0326bd82dcf3c5668bf4bb08b1ce7f3b209351e329390db1d")
  | "nested_arrays",false => (172,"84d9a4d0d86f96a8034fb97b763e9192c9c1f849757ab71b3a949060952895f4")
  | "nested_arrays",true => (166,"9c40d7f8a6d2ed4e39039a513d32d77bc532ca9152575d2374f8f3bcf8536e7d")
  | _,_ => (0,"")

private def route (b : Bundle) (name : String) (native : Bool) : IO Unit := do
  let p := b.p
  let r ← IO.ofExcept (LocalStore.verify p b.c b.t b.m)
  require (r.val.kernel && r.val.uncertified.isEmpty) "incomplete replay"
  let graph := Composite.graph p
  let mut count := 0
  let mut profile := ""
  if name == "enum_payloads" then mismatches b
  for i in [:p.stmts.size] do
    let some (.invoke lf args bs) := p.stmts[i]? | continue
    let some d := p.libfuncs.lookup lf | throw (IO.userError "missing declaration")
    unless Composite.families.contains d.generic && !StoreCursor.applies p d do continue
    let ctx := implCtx b.m b.c b.t i
    let s : Site := ⟨b.c,b.t,i,args,bs⟩
    let receipt : LocalStore.Bound p (some s) := ⟨s,rfl,b.m,r⟩
    let position := Jump.edge p b.t i args bs
    let initial := Coverage.classify p d ctx position (some s) none none graph
    if let some free := initial then
      require (!Coverage.receiptBound.contains free.val) s!"receipt-free row reported as receipt-bound at {i}"
      continue
    let credited := Coverage.classify p d ctx position (some s) (some receipt) none graph
    let some row := credited | do
      profile := profile ++ s!"MISS {i} {d.generic}\n"
      continue
    let some q := Composite.resolve p d ctx receipt graph | throw (IO.userError "unbound row")
    require (row.val == Composite.version q.val.rule) s!"wrong version at {i}"
    require (Coverage.receiptBound.contains row.val) s!"packet row reported as receipt-free at {i}"
    if name == "enum_payloads" then
      if [29,37,45,49].contains i then constructor q.val i
      if [4,9,30,52,54].contains i then physical b r.val q.val s
    let left := q.val.inputs.map List.length
    let right := q.val.outputs.map List.length
    profile := profile ++ s!"ROW {i} {d.generic} {left} {right}\n"
    count := count + 1
  let (expected,digest) := pin name native
  require (count == expected && Sha256.hexDigest profile.toUTF8 == digest)
    s!"{name} (native {native}) changed packet coverage or layout ({count})"

/-- Real-profile metered packet checks. -/
def main (argv : List String) : IO Unit := do
  let [version,root,work] := argv | throw (IO.userError "expected version base scratch")
  require (["2.19.6","2.22.0"].contains version) "unknown release"
  for name in ["enum_payloads","array_ops","match_enum","forward_snapshots","byte_array","nested_arrays"] do
    let dir := System.FilePath.mk work / name
    let native := dir / "native"
    route (← bundle version (System.FilePath.mk root / name) dir false) name false
    route (← bundle version native native true) name true
  IO.println s!"{version} checked 459 reference and 460 native packet sites in six metered programs"
