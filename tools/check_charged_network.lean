import HairyCairoChecker.SierraCasm.ChargedNetworkRun
import HairyCairoChecker.Sha256

/-! Checked recursive exits for all entries. The current profile requires
explicit external headroom and a funded wallet for the metered statements. -/

open HairyCairoSpec
open HairyCairoChecker HairyCairoChecker.V1
open HairyCairoChecker.V1.EntryRuns (Claim)
open HairyCairoChecker.Source.ProgramProof
open Lean (Json)

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError s!"charged: {what}")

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
        ("theorem",.str "HairyCairoChecker.V1.Charged.Network.placed")],
        .placed checked target h.1 h.2.1 h.2.2⟩
    else throw (IO.userError "wrong placed target or metadata")
  else if h : c.upstream = some t.upstream then return ⟨.null,.pinned h⟩
  else throw (IO.userError "missing pinned upstream")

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
  pointer : Nat
  word : Option Nat
  deriving Lean.FromJson

/-- A claimed payload must occur explicitly even if its value is zero. -/
private def decode (j : Lean.Json) : Except String Claim := do
  certFields j "execution" ["index","fid","sierra","entry","args","results",
    "cells","steps","pc","ap","fp","pointer","word"]
  let x : Proposal ← Lean.fromJson? j
  unless x.args.flatten.all (· < PRIME) && x.results.flatten.all (· < PRIME) &&
    x.steps ≤ 5000 && x.fp ≤ x.ap && x.ap < 4096 && x.pc < 4096 &&
    (x.pointer == if x.word.isSome then 5120 else 0) && x.word.all (· < PRIME) do throw "argument, result or frame bounds"
  if let some v := x.word then
    unless x.cells.contains (x.pointer,v) do throw "missing explicit payload"
  -- Test images reserve [8192,10240) for range cells. The VM checks the maximum
  -- branch consumption even if the chosen path writes fewer cells.
  let size := 10240
  let mut image := Array.replicate size (0 : Felt)
  let mut last := 0
  for (i,v) in x.cells do
    unless last < i && i < size && v < PRIME &&
        (i < x.ap || i ≥ 8192 || (i == 5120 && x.word.isSome)) do throw "noncanonical cell"
    last := i
    image := image.setIfInBounds i (Felt.ofNat' v)
  return ⟨⟨x.index,x.fid,x.sierra,x.entry,x.args.map (·.map Felt.ofNat'),
    x.results.map (·.map Felt.ofNat'),image,x.steps,⟨x.pc,x.ap,x.fp⟩⟩,
    Felt.ofNat' x.pointer,x.word.map Felt.ofNat'⟩


private def controls {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta}
    {rates : Charged.Pricing p md} {r : Report} {calls : List Claim}
    (done : Charged.Network.Batch p c t md rates r calls) (l : Charged.Network.Layout) : IO Unit := do
  let some w := calls.head? | throw (IO.userError "no network runs")
  require (w.index == 0 && w.word.isSome && Refine.Charged.counter w.args == 0) "first withdrawal"
  let some hi := calls.find? (fun x => Refine.Charged.counter x.args > 2^63)
    | throw (IO.userError "no large counter")
  let some f := p.funcs[hi.index]? | throw (IO.userError "missing high entry")
  let paid := (Charged.reserve rates f).toNat
  require (hi.word.isNone && paid > 0 && Refine.Charged.counter hi.args+paid+1 == 2^64 &&
    Refine.Charged.counter hi.results < 2^64) "last admitted counter"
  for gas in [2^64-paid,2^64-1,2^64] do
    require (!(Charged.Network.evaluate rates f (hi.args.set 1 [Felt.ofNat' gas])).isOk)
      "missing external reserve or 64-bit guard"
  require (!(Charged.Network.evaluate rates f (hi.args.set 1 [])).isOk) "missing live counter"
  let wrong := {l with book := l.book.map fun s => {s with room := 0}}
  let missing := {l with book := l.book.filter (·.entry != f.entry)}
  let broken := {l with ends := l.ends.map fun (i,_) => (i,i+1)}
  require (!(Charged.Network.compile rates wrong).isOk && !(Charged.Network.compile rates broken).isOk)
    "unverified refund or cross-function transfer"
  require (!(Charged.Network.compile rates missing).isOk) "missing dependency"
  require (!(Charged.price p md rates.table (rates.digest ++ "0")).isOk &&
    !(Charged.price p {md with usages := rates.table.usages} rates.table rates.digest).isOk &&
    !(Charged.price p md {rates.table with usages := []} rates.digest).isOk) "detached pricing"
  let bad := fun x => !(Charged.Network.checkOne done.accepted x).isOk
  require (bad {w with fid := w.fid+1} && bad {w with entry := w.entry+1} &&
    bad {w with sierra := w.sierra+1} && bad {w with index := p.funcs.length}) "entry identity"
  require (bad {w with args := w.args.set 1 [1]} && bad {w with args := []::w.args} &&
    bad {w with results := w.results.set 1 [1]} && bad {w with results := w.results.reverse})
    "arguments or grouped return"
  require (bad {w with steps := w.steps-1} && bad {w with steps := w.steps+1} &&
    bad {w with stop := {w.stop with ap := w.stop.ap+1}}) "truncated replay or frame"
  require (bad {w with pointer := 0} && bad {w with word := none} &&
    bad {w with image := w.image.modify w.pointer.val (·+1)}) "panic claim"
  for i in [w.entry+1,w.stop.fp-2,w.stop.fp-1,w.stop.ap-1] do
    require (bad {w with image := w.image.modify i (·+1)}) s!"machine cell {i}"
  require (bad {w with image := w.image.setIfInBounds 8192 (Felt.ofNat' (2^128))}) "range cell"
  require (!(Charged.Network.batch done.accepted done.release (w::calls)).isOk &&
    !(Charged.Network.batch done.accepted done.release []).isOk) "duplicate or empty suite"
  for i in [:p.funcs.length] do
    require (!(Charged.Network.batch done.accepted done.release (calls.filter (·.index != i))).isOk)
      "omitted entry"

private def execute (version name : String) (base work : System.FilePath)
    (native : Bool) : IO (Json × List Claim) := do
  let (s,sh) ← load (base / "program.sierra.json")
  let (code,ch) ← load (base / "program.casm.json")
  let (claims,th) ← load (work / "cert.json")
  let (m,mh) ← load (work / "meta.json")
  let (k,kh) ← load (work / "costs.json")
  let ⟨p,parsed⟩ ← IO.ofExcept (Automatic.attach (V1.Sierra.parse s))
  let c ← IO.ofExcept (V1.Casm.parse code)
  let t ← IO.ofExcept (Cert.parse claims)
  let md ← IO.ofExcept (metered version p t s m k sh)
  let ⟨lir,valid⟩ ← release parsed c t sh work native
  let table ← IO.ofExcept (Gas.Costs.parse k t.upstream)
  let rates ← IO.ofExcept (Charged.price p md table sh)
  let ⟨_,accepted⟩ ← IO.ofExcept (Automatic.attach (Charged.Network.check p c t md rates))
  -- The book proves the unguarded outcomes separately. No check makes them deterministic.
  require (!(Automatic.check p c t md).isOk) "unguarded determinism"
  require (AutomaticOutcome.check p c t md).isOk "missing unguarded outcome proof"

  let some l := Charged.Network.layout rates | throw (IO.userError "missing layout")
  let funds := p.funcs.map (Charged.reserve rates)
  let (j,digest) ← load (work / "charged-network.json")
  let raw ← IO.ofExcept j.getArr?
  let calls ← IO.ofExcept (raw.toList.mapM decode)
  let ⟨done⟩ ← IO.ofExcept (Charged.Network.batch accepted valid calls)
  controls done l
  let steps : Nat := calls.foldl (fun n x => n+x.steps+1) 0
  let words := (calls.filter fun w => w.word.isSome).length
  let hashes := Json.mkObj [("sierra",.str sh),("casm",.str ch),("certificate",.str th),
    ("meta",.str mh),("costs",.str kh),("trials",.str digest)]
  return (Json.mkObj [("case",.str name),("profile",.str version),("sha256",hashes),
    ("entries",.num p.funcs.length),("statements",.num p.stmts.size),("runs",.num calls.length),
    ("steps",.num steps),("allocations",.num words),("lir",lir),("reserve",Lean.toJson funds),
    ("guard",.str "entry-counter-plus-headroom-lt-2^64"),
    ("theorem",.str "HairyCairoChecker.V1.Charged.Network.progress"),
    ("machine",.str "HairyCairoChecker.V1.Charged.Network.Realized.total"),
    ("coverage",.str "HairyCairoChecker.V1.Charged.Network.Batch.total")],calls)

def main (args : List String) : IO Unit := do
  let version :: base :: root :: mode :: names := args
    | throw (IO.userError "expected profile, roots, proof mode and programs")
  require ((mode == "--reference" || mode == "--paired") && !names.isEmpty) "proof selection"
  for name in names do
    let dir := System.FilePath.mk base / name
    let work := System.FilePath.mk root / name
    let (report,calls) ← execute version name dir work false
    IO.println report.compress
    if mode == "--paired" then
      let (other,native) ← execute version name (work / "native") (work / "native") true
      -- Only closure captures are reordered by the native compilation.
      let ordered := fun (w : Claim) =>
        if name == "closures" && w.index == 2 then
          w.args.take 2 ++ w.args.drop 3 ++ (w.args.drop 2).take 1
        else if name == "closures" && w.index == 3 then
          w.args.take 3 ++ w.args.drop 5 ++ (w.args.drop 3).take 2
        else w.args
      let projection := fun (w : Claim) => (w.index,w.args,w.results,w.word)
      let reorder := fun (w : Claim) => (w.index,ordered w,w.results,w.word)
      require (calls.map reorder == native.map projection) "different native data or results"
      IO.println other.compress
