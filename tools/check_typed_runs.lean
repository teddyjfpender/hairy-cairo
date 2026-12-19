import HairyCairoChecker.SierraCasm.TypedRuns
import HairyCairoChecker.Sha256

/-! Replay the deterministic invocation suite, including each helper. The
upstream main observation is an additional regression control. No source
or all-input execution theorem is claimed for the sampled invocations. -/

open HairyCairoSpec
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.V1.TypedRuns
open HairyCairoChecker.Source.ProgramProof
open Lean (Json)

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError s!"typed runs: {what}")

private def load (path : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

private def metered (version : String) (p : V1.Sierra) (t : Cert)
    (s m k : Json) (sh : String) : Except String Meta := do
  certFields s "Sierra" ["version","type_declarations","libfunc_declarations","statements","funcs"]
  unless (← s.getObjValAs? Nat "version") == 1 do throw "Sierra version"
  LirSierra.typedShape s
  certFields m "metadata" ["format","sierra_sha256","upstream","gas"]
  t.upstream.require m "metadata profile"
  unless t.upstream.marker == "cairo-lang-" ++ version &&
      (← m.getObjValAs? String "format") == "hc-meta/gas/v1" &&
      (← m.getObjValAs? String "sierra_sha256") == sh do throw "metadata binding"
  let supplied ← (← m.getObjValAs? (List Json) "gas").mapM fun row => do
    certFields row "gas row" ["statement","amount"]
    pure ((← row.getObjValAs? Nat "statement"), (← row.getObjValAs? Nat "amount"))
  let table ← Gas.Costs.parse k t.upstream
  let solved ← Gas.solveMeta p table sh
  let _ ← Gas.checkAmounts solved supplied
  unless table.usages.all (fun row => row.2.all (· == 0)) do throw "unexpected token costs"
  for (i,amount) in table.apChanges do
    unless (t.stmts[i]?.map (·.align)) == some amount do throw s!"alignment at {i}"
  return {gas := solved}

private structure Proposal where
  index : Nat
  fid : Nat
  sierra : Nat
  entry : Nat
  args : List (List Nat)
  results : List (List Nat)
  cells : List (Nat × Nat)
  steps : Nat
  pc : Nat
  ap : Nat
  fp : Nat
  deriving Lean.FromJson

private def decode (j : Json) : Except String Trial := do
  certFields j "trial" ["index","fid","sierra","entry","args","results","cells","steps","pc","ap","fp"]
  let x : Proposal ← Lean.fromJson? j
  unless x.args.flatten.all (· < PRIME) && x.results.flatten.all (· < PRIME) &&
    x.steps < 3000 && x.fp ≤ x.ap && x.ap < 4096 do throw "invalid argument, result or frame bounds"
  let mut image := Array.replicate 5120 (0 : Felt)
  let mut last := 0
  for (i,v) in x.cells do
    unless last < i && i < image.size && v < PRIME do throw "noncanonical cell"
    last := i
    image := image.setIfInBounds i (Felt.ofNat' v)
  return ⟨x.index, x.fid, x.sierra, x.entry, x.args.map (·.map Felt.ofNat'),
    x.results.map (·.map Felt.ofNat'), image, x.steps, ⟨x.pc,x.ap,x.fp⟩⟩

private def controls {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta} {r : Report}
    {rows : List Trial} (batch : Batch p c t md r rows) : IO Unit := do
  let w :: _ := rows | throw (IO.userError "empty invocation set")
  require (!(checkCoverage p (w :: rows)).isOk && !(checkCoverage p []).isOk) "duplicate or empty"
  for i in [:p.funcs.length] do
    require (!(checkCoverage p (rows.filter (·.index != i))).isOk) "omitted entry"
  let bad := fun x => !(checkOne batch.accepted x).isOk
  let alter := fun (xs : List Sierra.Value) => xs.map fun group => group.map (· + 1)
  let short := rows.foldl (fun a b => if a.steps < b.steps then a else b) w
  require (bad {w with index := p.funcs.length} && bad {w with fid := w.fid+1} &&
    bad {w with sierra := w.sierra+1} && bad {w with entry := w.entry+1}) "entry identity"
  require (bad {w with args := [] :: w.args} && bad {w with results := [] :: w.results} &&
    bad {w with results := alter w.results}) "output or grouping"
  if let some y := rows.find? (fun x => !x.args.flatten.isEmpty) then
    require (bad {y with args := alter y.args}) "changed inputs"
  if short.steps > 0 then require (bad {short with steps := short.steps-1}) "truncated trace"
  require (bad {short with steps := short.steps+1} &&
    bad {short with stop := {short.stop with pc := short.stop.pc+1}}) "step or register"
  for i in [short.entry+1,short.stop.fp-2,short.stop.fp-1,short.stop.ap-1] do
    require (bad {short with image := short.image.modify i (·+1)}) s!"changed machine cell {i}"
  if let some y := rows.find? (fun x => x.args.head? == some [4096] &&
      ((x.results.head?.bind List.head?).map Fin.val).getD 0 > 4096) then
    require (bad {y with image := y.image.setIfInBounds 4096 (Felt.ofNat' (2^128))}) "invalid range cell"

private def observe (name : String) (obs : Json) (c : V1.Casm) (rows : List Trial) : IO Unit := do
  let main := match name with
    | "gas_balance" => 0
    | "ap_revocation" | "conversions" | "u512_divmod" => 1
    | "i128_ops" => 2
    | "int_consts" | "sn_addresses" => 3
    | "sint_ops" => 5
    | _ => rows.length
  let some x := rows.find? (·.index == main) | throw (IO.userError "missing main")
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let resources ← IO.ofExcept (obs.getObjVal? "resources")
  let steps ← IO.ofExcept (resources.getObjValAs? Nat "steps")
  let words ← IO.ofExcept (resources.getObjValAs? Nat "bytecode_len")
  let counts ← IO.ofExcept (resources.getObjVal? "builtins")
  let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  let data ← values.mapM fun s => do
    let some n := s.toNat? | throw (IO.userError "invalid main result")
    pure n
  require (status == "success" && words == c.bytecode.size && steps == x.steps+1 &&
    data.all (· < PRIME) && values == data.map toString) "main resources"
  let args := x.args.map (·.map Fin.val)
  let out := x.results.map (·.map Fin.val)
  if name == "gas_balance" then
    require (counts == Json.mkObj [] && args == [[2^40-300]] && out == args ++ [data]) "gas main"
  else if name == "int_consts" || name == "ap_revocation" then
    require (counts == Json.mkObj [] && args == [] && out == [data]) "plain main"
  else
    let rc ← IO.ofExcept (counts.getObjValAs? Nat "range_check_builtin")
    let result := if name == "u512_divmod" then 0 :: data else data
    require (counts == Json.mkObj [("range_check_builtin",.num rc)] &&
      args == [[4096]] && out == [[4096+rc],result]) "range-check main"

private def release {s : Json} {p : V1.Sierra} (parsed : V1.Sierra.parse s = .ok p)
    (c : V1.Casm) (t : Cert) (sh : String) (work : System.FilePath) (native : Bool) :
    IO {_j : Json // Release t.upstream p c} := do
  if native then
    let (l,lh) ← load (work / "lir.json")
    let (w,wh) ← load (work / "lir-cert.json")
    let (receipt,rh) ← load (work / "lir-receipt.json")
    let ⟨tr,checked⟩ ← IO.ofExcept (Automatic.attach (LirSierra.check l s w lh sh))
    let src := tr.source
    let target := Except.ok.inj ((LirSierra.target_parsed checked).symm.trans parsed)
    require (receipt == Json.mkObj [
      ("format", .str "hc-check/lir-sierra/v1"), ("upstream", .str src.upstream.marker),
      ("metered", .bool src.metered), ("lir_sha256", .str lh), ("sierra_sha256", .str sh),
      ("certificate_sha256", .str wh), ("functions", .num src.functions.length),
      ("blocks", .num src.blockCount), ("statements", .num src.rows.size),
      ("fragment", .str "linear-blocks-v1"), ("theorem", .str "HairyCairoChecker.LirSierra.backward"),
      ("composition", .str "HairyCairoChecker.LirSierra.check_sound_typed")]) "stale LIR receipt"
    require (!(LirSierra.check l s w sh lh).isOk) "stale LIR binding"
    if h : tr.source.upstream = t.upstream ∧ tr.source.metered = true ∧ c.upstream = none then
      return ⟨Json.mkObj [("lir",.str lh),("certificate",.str wh),("receipt",.str rh),
        ("theorem",.str "HairyCairoChecker.V1.TypedRuns.Batch.native")],
        .placed checked target h.1 h.2.1 h.2.2⟩
    else throw (IO.userError "wrong placed target or metadata")
  else if h : c.upstream = some t.upstream then return ⟨.null,.pinned h⟩
  else throw (IO.userError "missing pinned upstream")

private def execute (version name : String) (base work : System.FilePath) (obs : Json)
    (oh : String) (native : Bool) : IO (Json × List Trial) := do
  let (s,sh) ← load (base / "program.sierra.json")
  let (code,ch) ← load (base / "program.casm.json")
  let (claims,th) ← load (work / "cert.json")
  let (m,mh) ← load (work / "meta.json")
  let (k,kh) ← load (work / "costs.json")
  let (j,digest) ← load (work / "typed-runs.json")
  let ⟨p,parsed⟩ ← IO.ofExcept (Automatic.attach (V1.Sierra.parse s))
  let c ← IO.ofExcept (V1.Casm.parse code)
  let t ← IO.ofExcept (Cert.parse claims)
  let md ← IO.ofExcept (metered version p t s m k sh)
  let ⟨lir,valid⟩ ← release parsed c t sh work native
  let items ← IO.ofExcept j.getArr?
  let rows ← IO.ofExcept (items.toList.mapM decode)
  let ⟨_,batch⟩ ← IO.ofExcept (TypedRuns.check p c t md valid rows)
  controls batch
  unless native do observe name obs c rows
  let steps : Nat := rows.foldl (fun n x => n+x.steps+1) 0
  let hashes := Json.mkObj [("sierra",.str sh),("casm",.str ch),("certificate",.str th),
    ("meta",.str mh),("costs",.str kh),("observation",.str oh),("trials",.str digest)]
  return (Json.mkObj [("case",.str name),("profile",.str version),("sha256",hashes),
    ("entries",.num p.funcs.length),("statements",.num p.stmts.size),("runs",.num rows.length),
    ("steps",.num steps),("lir",lir),("theorem",.str "HairyCairoChecker.V1.TypedRuns.Realized.total"),
    ("coverage",.str "HairyCairoChecker.V1.TypedRuns.Batch.total")], rows)

def main (args : List String) : IO Unit := do
  let version :: base :: root :: mode :: names := args
    | throw (IO.userError "expected profile, roots, proof mode and programs")
  require ((mode == "--reference" || mode == "--paired") && !names.isEmpty) "proof selection"
  for name in names do
    let dir := System.FilePath.mk base / name
    let work := System.FilePath.mk root / name
    let (obs,oh) ← load (dir / "run.json")
    let (reference,rows) ← execute version name dir work obs oh false
    IO.println reference.compress
    if mode == "--paired" && name != "u512_divmod" then
      let (report,other) ← execute version name (work / "native") (work / "native") obs oh true
      let calls := fun (x : Trial) => (x.key,x.results)
      require (other.map calls == rows.map calls) "different grouped invocations or results"
      IO.println report.compress
