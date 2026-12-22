import HairyCairoChecker.SierraCasm.ChargedRun
import HairyCairoChecker.Sha256

/-! Checked charged-loop exits for all entries. The current profile requires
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
        ("theorem",.str "HairyCairoChecker.V1.Charged.placed")],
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

private def sample (calls : List Claim) (index gas : Nat) : IO Claim := do
  let some x := calls.find? fun w => w.index == index && Refine.Charged.counter w.args == gas
    | throw (IO.userError s!"missing external counter {index}/{gas}")
  return x

private def controls {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta}
    {rates : Charged.Pricing p md} {r : Report} {calls : List Claim}
    (done : Charged.Batch p c t md rates r calls) (l : Charged.Layout)
    (charge : Nat) (excluded : List Claim) : IO Unit := do
  let [outer,loop] := excluded | throw (IO.userError "wrong number of excluded counters")
  require (outer.index == 0 && loop.index == 2) "missing boundary control"
  for hi in excluded do
    let some f := p.funcs[hi.index]? | throw (IO.userError "boundary index")
    let lo ← sample calls hi.index (2^64-l.room-1)
    let ⟨_⟩ ← IO.ofExcept (Charged.boundary done.accepted lo hi)
    require (!(Charged.boundary done.accepted lo lo).isOk &&
      !(Charged.boundary done.accepted lo {hi with results := lo.results}).isOk)
      "spurious boundary"
    for gas in [2^64-l.room,2^64-1,2^64] do
      require (!(Charged.evaluate rates f (hi.args.set 1 [Felt.ofNat' gas])).isOk) "missing upper guard"
    let paid := (Charged.reserve rates f).toNat
    require (l.room ≤ paid && paid < 2^64 &&
      (Charged.evaluate rates f (hi.args.set 1 [Felt.ofNat' (2^64-paid-1)])).isOk) "solved reserve"
    for gas in [0,charge-1,charge] do
      let x ← sample calls hi.index gas
      require (x.word.isSome == (gas < charge) &&
        Refine.Charged.counter x.results == (if gas < charge then gas else gas+l.room))
        "withdrawal threshold"
  let w ← sample calls 0 0
  let bad := fun x => !(Charged.checkOne done.accepted x).isOk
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
  require (!(Charged.batch done.accepted done.release (w::calls)).isOk &&
    !(Charged.batch done.accepted done.release []).isOk) "duplicate or empty suite"
  for i in [:p.funcs.length] do
    require (!(Charged.batch done.accepted done.release (calls.filter (·.index != i))).isOk)
      "omitted entry"

-- Exercise the typed traversal before the backend or digest guards could
-- mask a mistake in its control-flow checks.
private def shapeControls (p : V1.Sierra) (md : Meta) (l : Charged.Layout)
    (charge : Nat) (rates : Charged.Pricing p md) : IO Unit := do
  let i := l.loop.entry+1
  let some (.invoke lf [rc,g] [left,right]) := p.stmts[i]? | throw (IO.userError "withdrawal")
  let site := fun (u : V1.Sierra) j x => {u with stmts := u.stmts.setIfInBounds j x}
  let bad := fun q => !(Charged.user q md l l.loop).isOk
  let altered := fun xs ys => bad (site p i (.invoke lf xs ys))
  require (altered [g,rc] [left,right] && altered [rc,rc] [left,right] &&
    altered [rc,g] [left] && altered [rc,g] [right,left] &&
    altered [rc,g] [left,{right with target := some i}] &&
    altered [rc,g] [{left with results := [rc,rc]},right]) "withdrawal shape or ownership"
  let mistyped := {p with libfuncs := p.libfuncs.map fun (n,d) =>
    (n,if n == lf || d.generic == "enable_ap_tracking" then {d with args := [.null]} else d)}
  require (bad mistyped) "specialized withdrawal"
  let missing := {p with declared := p.declared.filter (·.1 != l.gas)}
  require ((Charged.layout missing md).isNone) "missing gas properties"
  let changed := {p with funcs := p.funcs.map fun f =>
    if f.entry == l.loop.entry then {f with rets := l.caller.rets} else f}
  require ((Charged.layout changed md).isNone) "different nominal result"
  let some (head,word) := l.wrappers.head? | throw (IO.userError "wrapper")
  require (!(Charged.payloadAt p md l head (word+1)).isOk) "changed panic literal"
  let some (tail,_) := l.wrappers.getLast? | throw (IO.userError "low gas helper")
  require (bad (site p (tail.entry+3) (.ret []))) "unchecked gas failure"
  let short := {l with room := l.room-1}
  require (!(Charged.user p md short l.loop).isOk) "underestimated credit"
  let (restart,call) := match charge with
    | 1970 => (70,84)
    | 3890 => (92,100)
    | _ => (79,85)
  let costs := {md with gas := md.gas.map (fun (j,k) => (j,if j == restart then charge else k))}
  match Charged.user p costs l l.loop with
  | .error reason => require (reason.contains "strict gas descent") "wrong descent rejection"
  | .ok _ => throw (IO.userError "non-decreasing recursive gas")
  require (bad (site p (call+1) (.ret []))) "non-tail recursive continuation"
  let some (.invoke k [a,b] branches) := p.stmts[i]? | throw (IO.userError "missing debit")
  require (bad (site p (i+2) (.invoke k [a,b] branches))) "second debit"
  require (!(Charged.price p costs rates.table rates.digest).isOk &&
    !(Charged.price p md rates.table (rates.digest ++ "0")).isOk &&
    !(Charged.price p {md with usages := rates.table.usages} rates.table rates.digest).isOk &&
    !(Charged.price p md {rates.table with usages := []} rates.digest).isOk)
    "unpriced, shifted or detached charges"
  if charge == 8560 then
    let tracking := {p with libfuncs := p.libfuncs.map fun (n,d) =>
      (n,if d.generic == "enable_ap_tracking" then {d with args := [.null]} else d)}
    require (bad tracking && bad (site p 71 (.ret []))) "tracking or product verifier"
    require (!(Charged.evaluate rates l.loop [[8192],[0],[1,0],[0,0],[0]]).isOk &&
      !(Charged.evaluate rates l.loop [[8192],[0],[2^128,0],[10,0],[0]]).isOk) "divisor or limb"
  if charge == 3890 then
    require (!(Charged.evaluate rates l.loop [[8192],[0],[0],[65536]]).isOk) "u16 input"

private def mainObservation (obs : Json) (calls : List Claim) (wallet words : Nat) : IO Unit := do
  let main ← sample calls 1 (2^40-wallet)
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  let rr ← IO.ofExcept (obs.getObjVal? "resources")
  let size ← IO.ofExcept (rr.getObjValAs? Nat "bytecode_len")
  let steps ← IO.ofExcept (rr.getObjValAs? Nat "steps")
  let counts ← IO.ofExcept (rr.getObjVal? "builtins")
  let used ← IO.ofExcept (counts.getObjValAs? Nat "range_check_builtin")
  let [[rc],[_],[tag,pad,data]] := main.results | throw (IO.userError "main ABI shape")
  require (status == "success" && values == [toString data.val] && words == size &&
    steps == main.steps+1 && counts == Json.mkObj [("range_check_builtin",.num used)] &&
    rc.val == 8192+used && tag == 0 && pad == 0) "pinned main observation"


private def execute (version name : String) (base work : System.FilePath)
    (native : Bool) (obs : Json) (oh : String) : IO (Json × List Claim) := do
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
  let ⟨_,accepted⟩ ← IO.ofExcept (Automatic.attach (Charged.check p c t md rates))
  -- The book proves the unguarded outcomes separately. No check makes them deterministic.
  require (!(Automatic.check p c t md).isOk) "unguarded determinism"
  require (AutomaticOutcome.check p c t md).isOk "missing unguarded outcome proof"

  let some l := Charged.layout p md | throw (IO.userError "layout")
  let some charge := md.gas.lookup (l.loop.entry+1) | throw (IO.userError "unpriced withdrawal")
  let reserve := fun f => (Charged.reserve rates f).toNat
  let funds := [l.caller,l.main,l.loop].map reserve
  require ((charge,l.room,funds) == (match name with
    | "felt_div" => (1970,800,[3170,3670,1870])
    | "u16_math" => (3890,700,[3070,3570,1870])
    | "u256_divmod" => (8560,800,[3470,4070,1970])
    | _ => (0,0,[]))) "unexpected wallet or headroom"
  let (j,digest) ← load (work / "charged-runs.json")
  IO.ofExcept (certFields j "charged" ["calls","excluded"])
  let read := fun label => do
    let raw ← IO.ofExcept (j.getObjValAs? (List Json) label)
    IO.ofExcept (raw.mapM decode)
  let calls ← read "calls"
  let excluded ← read "excluded"
  let ⟨done⟩ ← IO.ofExcept (Charged.batch accepted valid calls)
  controls done l charge excluded
  shapeControls p md l charge rates
  unless native do mainObservation obs calls (reserve l.main) c.bytecode.size
  let steps : Nat := calls.foldl (fun n x => n+x.steps+1) 0
  let words := (calls.filter fun w => w.word.isSome).length
  let hashes := Json.mkObj [("sierra",.str sh),("casm",.str ch),("certificate",.str th),
    ("meta",.str mh),("costs",.str kh),("observation",.str oh),("trials",.str digest)]
  return (Json.mkObj [("case",.str name),("profile",.str version),("sha256",hashes),
    ("entries",.num p.funcs.length),("statements",.num p.stmts.size),("runs",.num calls.length),
    ("steps",.num steps),("allocations",.num words),("lir",lir),("reserve",Lean.toJson funds),
    ("withdrawal",.num charge),("headroom",.num l.room),("excluded",.num excluded.length),
    ("guard",.str "entry-counter-plus-headroom-lt-2^64"),
    ("theorem",.str "HairyCairoChecker.V1.Charged.progress"),
    ("machine",.str "HairyCairoChecker.V1.Charged.Realized.total"),
    ("coverage",.str "HairyCairoChecker.V1.Charged.Batch.total"),
    ("refusal",.str "HairyCairoChecker.V1.Charged.Boundary.excluded")],calls)

def main (args : List String) : IO Unit := do
  let version :: base :: root :: mode :: names := args
    | throw (IO.userError "expected profile, roots, proof mode and programs")
  require ((mode == "--reference" || mode == "--paired") && !names.isEmpty) "proof selection"
  for name in names do
    let dir := System.FilePath.mk base / name
    let work := System.FilePath.mk root / name
    let (obs,oh) ← load (dir / "run.json")
    let (report,calls) ← execute version name dir work false obs oh
    IO.println report.compress
    if mode == "--paired" then
      let (other,native) ← execute version name (work / "native") (work / "native") true obs oh
      let projection := fun (w : Claim) => (w.toTrial.key,w.results,w.word)
      require (calls.map projection == native.map projection) "different native data or results"
      IO.println other.compress
