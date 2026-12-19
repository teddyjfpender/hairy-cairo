import HairyCairoChecker.Source.CompiledPayload
import HairyCairoChecker.Sha256
import Lean

/-! The terminal field-payload helper on independently metered artifacts. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.MathArray
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source.CompiledPayload
open Lean (Json)
open HairyCairoSpec.Math.Array (owned write)

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

private def load (path : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

private def metered (version : String) (p : V1.Sierra) (c : V1.Casm) (cert : Cert)
    (sj m k : Json) (sh : String) : Except String Meta := do
  certFields sj "Sierra" ["version","type_declarations","libfunc_declarations","statements","funcs"]
  unless (← sj.getObjValAs? Nat "version") == 1 do throw "Sierra version"
  LirSierra.typedShape sj
  certFields m "metadata" ["format","sierra_sha256","upstream","gas"]
  cert.upstream.require m "metadata profile"
  unless c.upstream == some cert.upstream && cert.upstream.marker == "cairo-lang-" ++ version &&
      (← m.getObjValAs? String "format") == "hc-meta/gas/v1" &&
      (← m.getObjValAs? String "sierra_sha256") == sh &&
      (← m.getObjValAs? (Array Json) "gas").isEmpty do throw "metadata, digest or upstream"
  certFields k "costs" ["format","sierra_sha256","upstream","libfuncs","ap_changes","token_usages"]
  unless (← k.getObjValAs? String "format") == "hc-meta/gas-costs/v1" do throw "costs version"
  let table ← Gas.Costs.parse k cert.upstream
  let solved ← Gas.solveMeta p table sh
  unless solved.isEmpty && table.usages.isEmpty && table.entries.isEmpty do throw "unexpected gas"
  for (i, amount) in table.apChanges do
    unless (cert.stmts[i]?.map (·.align)) == some amount do throw s!"alignment at {i}"
  return {gas := solved, usages := table.usages}

private def rejects (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (f : SFunc)
    (reason : String) : IO Unit :=
  require (!(verify p c cert md f).isOk) ("accepted " ++ reason)

private def rows (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta)
    (f : SFunc) : IO Unit := do
  let i := f.entry
  let pc := offset c
  let bad := fun cs => rejects p c cs md f
  let row := fun j g => bad {cert with stmts := cert.stmts.modify (i+j) g}
  bad {cert with complete := false} "partial evidence"
  bad {cert with codeSize := pc+6} "wrong code length"
  bad {cert with entries := cert.entries.map fun e =>
    if e == (some pc) then some (pc+1) else e} "wrong entry"
  rejects p c cert {gas := [(i,0)]} f "extra metadata"
  rejects p c cert {usages := [(i,List.replicate 7 0)]} f "extra token row"
  rejects p {c with hints := c.hints.filter (·.1 != pc)} cert md f "missing hint"
  rejects p {c with hints := c.hints.map fun (j,hs) =>
    (j,if j == pc then ["changed"] else hs)} cert md f "wrong hint"
  row 0 (fun s => {s with hints := []}) "missing citation"
  row 0 (fun s => {s with hints := [(pc,"changed")]}) "wrong citation"
  row 0 (fun s => {s with hints := [(pc+1,"HairyCairoSpec.Refine.arrayNewImpl_sound")]})
    "wrong citation address"
  for j in [:7] do
    rejects p {c with bytecode := c.bytecode.modify (pc+j) (·+1)} cert md f s!"word {j}"
  for j in [:6] do
    row j (fun s => {s with pc := s.pc+1}) s!"PC {j}"
    row j (fun s => {s with impl := "uncertified"}) s!"unverified {j}"
    row j (fun s => {s with align := 1}) s!"alignment {j}"
    row j (fun s => {s with branches := if j < 5 then [] else [⟨some 0,[]⟩]}) s!"arity {j}"
    if j < 5 then
      row j (fun s => {s with branches := s.branches.map fun b =>
        {b with refsOut := []}}) s!"result {j}"
      row j (fun s => {s with branches := s.branches.map fun b =>
        {b with apChange := none}}) s!"AP {j}"
    let changed := p.stmts.modify (i+j) fun
      | .invoke lf xs bs => .invoke lf (0 :: xs) bs
      | .ret _ => .ret []
    rejects {p with stmts := changed} c cert md f s!"bindings {j}"

private def types (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta)
    (f : SFunc) : IO Unit := do
  let [(_,field)] := f.params | throw (IO.userError "field")
  let [tuple] := f.rets | throw (IO.userError "tuple")
  let some [marker,array] := HairyCairoChecker.Math.Structural.dependencies p tuple |
    throw (IO.userError "fields")
  rejects p c cert md {f with params := []} "changed signature"
  rejects p c cert md {f with rets := [array]} "naked array"
  for id in [field,marker,array,tuple] do
    let some d := p.types.lookup id | throw (IO.userError "type")
    rejects {p with types := (2^64-1,d) :: p.types} c cert md f "alias"
    for j in [:4] do
      let flags := p.declared.map fun (k,v) => (k,if k == id then v.modify j (!·) else v)
      rejects {p with declared := flags} c cert md f s!"false flag {j}"
  for id in [array,tuple] do
    require (Automatic.domain p id).isNone "linear aggregate as normal input"

private def traces (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta)
    (f : SFunc) (h : Verified p c cert md f) (x : Felt) : IO Unit := do
  let entry := Automatic.start c (offset c) [[x]]
  let final := last entry.pc entry.fp
  let ptr := fresh c
  let get := fun cells n => (Automatic.machineRun p c cert md f cells n [[x]] h.report).toOption
  let receipt := fun cells addr word =>
    (AutomaticOutcome.realize p c cert md f cells 4 [[x]] h.accepted addr word).toOption.map
      Subtype.val
  let reserved := fun i => i ≤ c.bytecode.size+7 && 0 < i
  let old := prior c x
  let placed := image c x ptr
  for candidate in [ptr,aliasInput c] do
    let cells := image c x candidate
    let mem := Automatic.memoryAt cells
    let some ⟨(off,t),_⟩ := get cells 4 | throw (IO.userError "machine replay")
    require (off == offset c && decide (t = final) && mem candidate.val == some x &&
      (stackRef 2).eval mem t == (some [candidate,candidate+1])) "wrong descriptor or data"
    for n in [0,3,5] do require (get cells n).isNone "accepted wrong step count"
    require (get (cells.modify candidate.val (·+1)) 4).isNone "altered payload"
  require (decide (receipt placed ptr (some x) = some .payload)) "missing typed outcome"
  require ((receipt placed (ptr+1) (some x)).isNone && (receipt placed ptr none).isNone &&
    (receipt placed ptr (some (x+1))).isNone) "false observed address or contents"
  let alias := aliasInput c
  require (receipt (image c x alias) alias (some x)).isNone "typed stack alias"
  for j in [entry.fp,entry.fp+1,entry.fp+2] do
    require (get (placed.modify j (·+1)) 4).isNone "altered hint slot or descriptor"
  for j in [entry.fp-1,entry.fp-2] do
    let changed := placed.modify j (·+1)
    require (get changed 4).isNone "ignored return pointer"
  let now := write old ptr.val x
  require (owned 1 old reserved ptr.val 1 [] && owned 1 now reserved ptr.val 1 [x] &&
    !owned 1 now reserved ptr.val 1 [] && !owned 1 now reserved ptr.val 1 [x+1] &&
    !owned 1 old (fun i => reserved i || i == ptr.val) ptr.val 1 []) "ownership"
  let empty : Memory := fun _ => none
  require (!owned 1 empty reserved (aliasInput c).val 1 [] &&
    !owned 1 old (fun _ => false) (aliasInput c).val 1 []) "owned alias"

run_cmd do
  for decl in [``family,``all_returns,``Returned.owned,``allocated,``execute,``possible,``alias_possible,
      ``execution,``word_exact] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

private def program (version : String) (dir work : System.FilePath) : IO Unit := do
  let (sj,sh) ← load (dir / "program.sierra.json")
  let (cj,_) ← load (dir / "program.casm.json")
  let (certj,_) ← load (work / "cert.json")
  let (mj,_) ← load (work / "meta.json")
  let (costs,_) ← load (work / "costs.json")
  let p ← IO.ofExcept (V1.Sierra.parse sj)
  let c ← IO.ofExcept (V1.Casm.parse cj)
  let cert ← IO.ofExcept (Cert.parse certj)
  let md ← IO.ofExcept (metered version p c cert sj mj costs sh)
  let some f := p.funcs.getLast? | throw (IO.userError "missing helper")
  let h ← IO.ofExcept (verify p c cert md f)
  require (decide (Automatic.inputDomains p f = some [TypedFlow.scalar .field] ∧
    AutomaticOutcome.post p f = some .payload)) "input or output"
  let stale := fun (j : Json) => j.setObjVal! "sierra_sha256" (Lean.toJson "stale")
  let wrong := fun m k => !(metered version p c cert sj m k sh).isOk
  require (wrong (mj.setObjVal! "upstream" (.str "changed")) costs &&
    wrong mj (costs.setObjVal! "upstream" (.str "changed"))) "metadata version"
  require (wrong (stale mj) costs && wrong mj (stale costs)) "stale metadata digest"
  require (wrong (mj.setObjVal! "gas" (Lean.toJson [0])) costs) "changed metadata"
  require (wrong mj (costs.setObjVal! "ap_changes" (.arr #[]))) "missing alignments"
  let aligns ← IO.ofExcept (costs.getObjValAs? (Array Json) "ap_changes")
  let changed := aligns.map fun j => j.setObjVal! "ap_change" (Lean.toJson 1000)
  require (wrong mj (costs.setObjVal! "ap_changes" (.arr changed))) "changed alignments"
  rows p c cert md f
  types p c cert md f
  for x in [0,1,7,Felt.ofNat' (PRIME-1)] do traces p c cert md f h x
  IO.println s!"{dir} verified payload entry {f.entry} offset {offset c}"

/-- Version, pinned artifact directory, and certificate/metadata directory. -/
def main (args : List String) : IO Unit := do
  let [version,base,work] := args | throw (IO.userError "expected version, base and work paths")
  program version base work
