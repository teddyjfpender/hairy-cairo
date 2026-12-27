import HairyCairoChecker.Source.CompiledPayload
import HairyCairoChecker.Sha256
import HairyCairoChecker.SierraCasm.Area

/-! Replay independently proposed native outcomes with the exact metered
LIR and program artifacts. The sampled payload cells are machine observations.
The terminal helper also has a separate universal payload theorem. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine.TypedFlow
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source
open Lean (Json)

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError s!"native outcome: {what}")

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
  unless solved.isEmpty && table.usages.isEmpty && table.entries.isEmpty do throw "unexpected gas"
  for (i,amount) in table.apChanges do
    unless (t.stmts[i]?.map (·.align)) == some amount do throw s!"alignment at {i}"
  return {gas := solved}

private structure Proposal where
  index : Nat
  fid : Nat
  sierra : Nat
  entry : Nat
  role : String
  params : List Nat
  rets : List Nat
  args : List (List Nat)
  results : List (List Nat)
  cells : List (Nat × Nat)
  steps : Nat
  word : Option Nat
  deriving Lean.FromJson

private def decode (j : Json) : Except String Proposal := do
  certFields j "native outcome" ["index","fid","sierra","entry","role","params","rets",
    "args","results","cells","steps","word"]
  let x : Proposal ← Lean.fromJson? j
  unless x.args.flatten.all (· < PRIME) && x.results.flatten.all (· < PRIME) &&
      x.word.all (· < PRIME) && x.steps < 3000 do throw "bad native argument, result, word or steps"
  return x

private def memory (x : Proposal) : Except String (Array Felt) := do
  let mut image := Array.replicate 5121 (0 : Felt)
  let mut last := 0
  for (i,v) in x.cells do
    unless last < i && i < image.size && v < PRIME do throw "noncanonical cell"
    last := i
    image := image.setIfInBounds i (Felt.ofNat' v)
  unless (last == 5120) == x.word.isSome do throw "missing or unexpected error allocation"
  return image

private def entry (p : V1.Sierra) (t : Cert) (x : Proposal) : Except String SFunc := do
  let some f := p.funcs[x.index]? | throw "function index"
  unless f.id == x.fid && f.entry == x.sierra && t.entries[x.index]? == some (some x.entry) &&
      f.params.map Prod.snd == x.params && f.rets == x.rets do throw "wrong native entry or signature"
  unless (p.sizesOf x.params).toOption == some (x.args.map List.length) &&
      (p.sizesOf x.rets).toOption == some (x.results.map List.length) do throw "wrong ABI grouping"
  let terminal := x.index+1 == p.funcs.length
  let some goal := AutomaticOutcome.post p f | throw "missing outcome postcondition"
  let matchesRole := match goal with
    | .payload => if terminal then x.role == "terminal" && x.args == [x.word.toList]
                  else x.role == "constant" && x.args.isEmpty
    | .ordinary _ => !terminal && (x.role == "product" || x.role == "open")
    | .panicking .. | .contract => false
    | .result _ _ rc => !terminal && rc && (if x.params.length == 1 then x.role == "main" else x.role == "open")
  unless matchesRole do throw "inconsistent native function role"
  return f

private def observe (obs : Json) (x : Proposal) : IO Unit := do
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  let [[_],tag::data] := x.results | throw (IO.userError "invalid main result")
  require (x.args == [[4096]]) "main arguments"
  if let some word := x.word then
    require (tag == 1 && status == "panic" && values == [toString word]) "main panic"
  else
    let pad := data.length - values.length
    require (tag == 0 && status == "success" && data.take pad == List.replicate pad 0 &&
      (data.drop pad).map toString == values) "main success"

private theorem terminalWord {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta} {f g : SFunc}
    {img : Array Felt} {n e : Nat} {r : Report} {ptr a : Felt} {word : Option Felt}
    {args : List Value} {o : Outcome} {stop : HairyCairoSpec.Casm.Registers}
    (helper : CompiledPayload.Verified p c t md g)
    (done : AutomaticOutcome.Realized p c t md f img n args r ptr word o e stop)
    (hf : f = g) (ha : args = [[a]]) : o = .payload ∧ n = 4 ∧ word = some a := by
  subst f args
  exact CompiledPayload.word_exact helper done

private def checkRows {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta} {terminal : SFunc}
    (helper : CompiledPayload.Verified p c t md terminal) (obs : Json) (rows : List Proposal)
    (law : Option {f // V1.Area.Source p md f}) :
    IO (Nat × Nat) := do
  require (decide (rows.map (fun x => (x.index, x.args))).Nodup) "duplicate trial"
  require ((rows.filter (·.role == "main")).length == 1 &&
      (rows.filter (·.role == "terminal")).map (·.args) == [[[0]],[[1]],[[PRIME-1]]]) "entry scope"
  let mut steps := 0
  let mut allocations := 0
  let mut seen := []
  for x in rows do
    let f ← IO.ofExcept (entry p t x)
    let image ← IO.ofExcept (memory x)
    let args := x.args.map (·.map Felt.ofNat')
    let word := x.word.map Felt.ofNat'
    let run := AutomaticOutcome.realize p c t md f image x.steps args helper.accepted
    let ⟨o,proof⟩ ← IO.ofExcept (run 5120 word)
    let done := proof.choose_spec.choose_spec
    have _total := AutomaticOutcome.Realized.total done
    if let some ⟨g,source⟩ := law then
      if x.index == 0 then
        if hf : f = g then
          have _area := V1.Area.Source.execution (f := f) (hf.symm ▸ source) done
          pure ()
        else throw (IO.userError "wrong area entry")
    require ((o.render 5120).map (·.map Fin.val) == x.results) "changed rendered return"
    if x.role == "main" then observe obs x
    if x.role == "terminal" then
      if hf : f = terminal then
        let some a := args.head?.bind List.head? | throw (IO.userError "terminal argument")
        if ha : args = [[a]] then
          have _exact := terminalWord helper done hf ha
          require (word == some a && x.steps == 4) "terminal error word or instruction count"
        else throw (IO.userError "terminal argument grouping")
      else throw (IO.userError "wrong terminal helper")
    if let some a := word then
      let .error "OBL-OUTCOME-RUN: allocation or return mismatch" := run 5120 (some (a+1))
        | throw (IO.userError "accepted different allocation contents")
      let .error "OBL-OUTCOME-RUN: allocation or return mismatch" := run 5119 word
        | throw (IO.userError "accepted different allocation pointer")
      allocations := allocations + 1
    if !seen.contains x.index then
      require (!(entry p t {x with entry := x.entry+1}).isOk &&
        !(entry p t {x with rets := []}).isOk &&
        !(entry p t {x with results := [] :: x.results}).isOk) "stale entry or grouping"
      let .error _ := AutomaticOutcome.realize p c t md f image (x.steps+1) args helper.accepted 5120 word
        | throw (IO.userError "extended trace accepted")
      seen := x.index :: seen
    steps := steps + x.steps + 1
  require (seen.length == p.funcs.length) "omitted native function"
  return (steps, allocations)

private def execute (version name : String) (source work : System.FilePath) : IO Unit := do
  let (s,sh) ← load (work / "program.sierra.json")
  let (code,ch) ← load (work / "program.casm.json")
  let (claims,th) ← load (work / "cert.json")
  let (m,mh) ← load (work / "meta.json")
  let (k,kh) ← load (work / "costs.json")
  let (l,lh) ← load (work / "lir.json")
  let (w,wh) ← load (work / "lir-cert.json")
  let (receipt,rh) ← load (work / "lir-receipt.json")
  let (obs,oh) ← load (source / "run.json")
  let (j,digest) ← load (work / "native-outcomes.json")
  let tr ← IO.ofExcept (LirSierra.check l s w lh sh)
  let p := tr.target
  let c ← IO.ofExcept (V1.Casm.parse code)
  let t ← IO.ofExcept (Cert.parse claims)
  let md ← IO.ofExcept (metered version p t s m k sh)
  let src := tr.source
  require (src.upstream == t.upstream && src.metered && c.upstream.isNone) "placement or release"
  require (receipt == Json.mkObj [
    ("format",.str "hc-check/lir-sierra/v1"),("upstream",.str src.upstream.marker),
    ("metered",.bool src.metered),("lir_sha256",.str lh),("sierra_sha256",.str sh),
    ("certificate_sha256",.str wh),("functions",.num src.functions.length),
    ("blocks",.num src.blockCount),("statements",.num src.rows.size),
    ("fragment",.str "linear-blocks-v1"),("theorem",.str "HairyCairoChecker.LirSierra.backward"),
    ("composition",.str "HairyCairoChecker.LirSierra.check_sound_typed")]) "stale LIR receipt"
  require (!(LirSierra.check l s w sh lh).isOk) "detached LIR digest"
  let some terminal := p.funcs.getLast? | throw (IO.userError "missing terminal helper")
  let helper ← IO.ofExcept (CompiledPayload.verify p c t md terminal)
  require (helper.report.kernel && helper.report.uncertified.isEmpty && !(Automatic.check p c t md).isOk)
    "incomplete backend or unexpected deterministic admission"
  let raw ← IO.ofExcept j.getArr?
  let rows ← IO.ofExcept (raw.toList.mapM decode)
  let law ← if name == "match_enum" then do
    let ⟨(entry,_),source,_⟩ ← IO.ofExcept (V1.Area.check p c t md)
    pure (some (⟨entry,source⟩ : {f // V1.Area.Source p md f}))
  else pure none
  let (steps,allocations) ← checkRows helper obs rows law
  let hashes := Json.mkObj [("sierra",.str sh),("casm",.str ch),("certificate",.str th),
    ("meta",.str mh),("costs",.str kh),("observation",.str oh),("lir",.str lh),
    ("lir_certificate",.str wh),("lir_receipt",.str rh),("trials",.str digest)]
  let payload := Json.mkObj [("entry",.num terminal.entry),
    ("execution",.str "HairyCairoChecker.Source.CompiledPayload.execute"),
    ("returns",.str "HairyCairoChecker.Source.CompiledPayload.all_returns"),
    ("word",.str "HairyCairoChecker.Source.CompiledPayload.word_exact"),
    ("ownership",.str "requires-prior-ownership")]
  let extra : List (String × Json) := if law.isSome then
    [("first_entry_theorem",.str "HairyCairoChecker.V1.Area.Source.evaluation_iff")] else []
  IO.println (Json.mkObj (extra ++ [("case",.str name),("profile",.str version),("sha256",hashes),
    ("entries",.num p.funcs.length),("statements",.num p.stmts.size),("runs",.num rows.length),
    ("steps",.num steps),("allocations",.num allocations),("terminal_payload",payload),
    ("theorem",.str "HairyCairoChecker.V1.AutomaticOutcome.Realized.total")])).compress

def main (args : List String) : IO Unit := do
  let version :: base :: root :: names := args | throw (IO.userError "expected profile and roots")
  require (!names.isEmpty) "empty native outcome suite"
  for name in names do
    execute version name (System.FilePath.mk base / name) (System.FilePath.mk root / name / "native")
