import HairyCairoChecker.Source.DirectCall
import HairyCairoChecker.Source.Invocations
import HairyCairoChecker.Sha256
import Lean

/-! Replay the checked CALL sites of the metered source policies. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Source
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source
open Lean (Json)

private def require (ok : Bool) (s : String) : IO Unit :=
  unless ok do throw (IO.userError s!"direct call: {s}")

private def load (path : System.FilePath) : IO (Json × String) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"invalid UTF-8 in {path}")
  return (← IO.ofExcept (Json.parse text), Sha256.hexDigest bytes)

private def test {v : Upstream} {raw : ByteArray} {p : V1.Sierra} {c : V1.Casm}
    {cert : Cert} {md : Meta} (checked : Metered.Checked v raw p c cert md)
    (parent : checked.kind.Input) (site childIndex : Nat)
    (args outs : List Sierra.Value) : IO Unit := do
  let r := Metered.report checked.kind checked.binding
  let l := Metered.layout checked.kind checked.binding
  let d := Metered.policy v p c cert md r checked.kind
  let proof := (Metered.evidence checked).execution parent
  let some child := p.funcs[childIndex]? | throw (IO.userError "child index")
  let verify := DirectCall.verify d p c cert md r l parent proof
  let _ ← IO.ofExcept (verify site child args outs)
  let caller := d.function l parent
  let steps := d.steps parent
  let offset := d.offset parent
  let memory := d.image c parent
  let start := Automatic.start c offset (d.args parent)
  let part := fun (code : V1.Casm) (claims : Cert) (img : Array Felt) (count : Nat) =>
    DirectCall.segment p code claims md r caller child img start count offset site args outs
  let ⟨w,_⟩ ← IO.ofExcept (part c cert memory steps)
  let fails := fun i g xs ys => !(verify i g xs ys).isOk
  require (fails (site+1) child args outs && fails site caller args outs &&
    fails site {child with params := (0,0) :: child.params} args outs) "wrong row, caller or signature"
  let wrong := fun xs : List Sierra.Value => if xs.isEmpty then [[1]] else xs.map fun x => x.map (·+1)
  require (fails site child (wrong args) outs && fails site child args (wrong outs) &&
    fails site child (if args.isEmpty then [[0]] else []) outs && fails site child args [] &&
    fails site child [args.flatten ++ [0]] outs) "wrong arguments or return"
  let badClaim := fun j g =>
    !(part c {cert with stmts := cert.stmts.modify j g} memory steps).isOk
  let shift := fun (row : CStmt) => {row with pc := row.pc+1}
  require (badClaim site shift && badClaim child.entry shift && badClaim (site+1) shift &&
    badClaim w.row shift && badClaim w.row (fun row => {row with impl := "function_call"}))
    "stale target, continuation or RET"
  require (badClaim site (fun row => {row with branches := []}) &&
    badClaim site (fun row => {row with branches := row.branches.map fun b =>
      {b with apChange := if b.apChange.isSome then none else some 4}})) "missing branch or AP change"
  if DirectCall.revokes p child then
    require (w.resume.ap == w.before.ap + 4 && DirectCall.revocation p cert child &&
      badClaim child.entry (fun row => {row with impl := "enable_ap_tracking"}) &&
      badClaim child.entry (fun row => {row with branches := []}) &&
      badClaim (child.entry+1) shift &&
      !decide (DirectCall.Change p cert child site 3) &&
      !decide (DirectCall.Change p cert child site 5)) "unbound AP revocation"
  require (!(part c {cert with entries := cert.entries.modify childIndex (fun x => x.map (·+1))} memory steps).isOk) "wrong entry table"
  require (!(part c cert memory (w.preceding+w.inner+1)).isOk) "missing child RET"
  let badImage := fun j => !(part c cert (memory.modify j (·+1)) steps).isOk
  for j in [w.before.pc,w.before.pc+1,w.entry.pc,w.final.pc,w.resume.pc,
      w.before.ap,w.before.ap+1,w.before.ap-1,w.final.ap-1] do
    require (badImage j) s!"changed instruction, register, argument or result {j}"
  -- The fallthrough PC alone is insufficient. A new statement with the
  -- same PC must still be accepted by the complete enclosing checker.
  let broken := {p with stmts := p.stmts.modify (site+1) fun _ => .ret []}
  require (!(Automatic.check broken c cert md).isOk) "counterfeit continuation"
  if child.params.any (plainType p ·.2 "RangeCheck") then
    let [a] :: inputs := args | throw (IO.userError "expected checked scalar arguments")
    let [e] :: payload := outs | throw (IO.userError "expected range pointer")
    if checked.kind.model? = some "derived-int/v1" then
      -- The cursor is moved by the composed caller; a call at another
      -- cursor, or one that drops the result, is refused.
      require (a.val < e.val && payload.map List.length == [1] &&
        fails site child ([[a+1]] ++ inputs) ([[e+1]] ++ payload) &&
        fails site child args [[e]]) "detached signed range span or omitted result"
    else if checked.kind = .conversions then
      let [[x]] := inputs | throw (IO.userError "expected checked scalar arguments")
      require (a.val == 147 && e.val == 150 && payload.map List.length == [7] &&
        fails site child [[a+3],[x]] ([[e+3]] ++ payload) &&
        fails site child args [[e]]) "detached cast span or omitted result"
    else if checked.kind = .addresses then
      let [[x]] := inputs | throw (IO.userError "expected checked scalar arguments")
      require (e.val == a.val + 3 && payload.map List.length == [1] &&
        fails site child [[a+3],[x]] ([[e+3]] ++ payload) &&
        fails site child [[118],[x]] ([[121]] ++ payload) &&
        fails site child args [[e]]) "address span or missing source payload"
      let selector := w.entry.ap + 4
      let wrong := if memory[selector]! == 0 then (1 : Felt) else 0
      require (!(part c cert (memory.setIfInBounds selector wrong) steps).isOk)
        "incorrect checked selector"
    else
      let [[x]] := inputs | throw (IO.userError "expected checked scalar arguments")
      require (payload.isEmpty && e.val == a.val+8 && fails site child [[a+8],[x]] [[e+8]] &&
        fails site child [[82],[x]] [[90]]) "detached or unshifted RC pointer"
    for j in [a.val:e.val] do
      require (badImage j) s!"altered RC witness {j}"
      require (!(part c cert (memory.setIfInBounds j (Felt.ofNat' (2^128))) steps).isOk)
        s!"out-of-range RC witness {j}"
    require (!(part c cert (memory.extract 0 (e.val-1)) steps).isOk) "missing final RC cell"
  IO.println s!"call {site} {w.before.pc} → {w.entry.pc} → {w.final.pc} → {w.resume.pc}, {w.inner} steps"
  IO.println s!"{args.map (·.map Fin.val)} → {outs.map (·.map Fin.val)}"

private def controls {v : Upstream} {raw : ByteArray} {p : V1.Sierra} {c : V1.Casm}
    {cert : Cert} {md : Meta} (checked : Metered.Checked v raw p c cert md) : IO Unit := do
  let ⟨proof⟩ ← IO.ofExcept (Invocations.verify checked)
  let _ := Invocations.sound proof
  match hk : checked.kind with
  | .field =>
    let parent : checked.kind.Input := hk.symm ▸ (show Metered.Kind.field.Input from CompiledField.Case.caller)
    test checked parent 26 0 [[1234567],[89]] (CompiledField.answer (.mix 1234567 89))
  | .boolean =>
    let parent : checked.kind.Input := hk.symm ▸ (show Metered.Kind.boolean.Input from none)
    test checked parent 20 0 [[0],[1]] [[0,1,1]]
    test checked parent 24 0 [[1],[1]] [[1,1,0]]
  | .bounded =>
    let parent : checked.kind.Input := hk.symm ▸ (show Metered.Kind.bounded.Input from none)
    test checked parent 7 0 [[17]] [[17]]
  | .guarantees =>
    let parent : checked.kind.Input :=
      hk.symm ▸ (show Metered.Kind.guarantees.Input from GuaranteeSource.Call.caller)
    test checked parent 20 1 [[118],[Felt.ofNat' GuaranteeSource.sample.val]] [[126]]
    test checked parent 23 1 [[126],[0]] [[134]]
    test checked parent 26 0 [[0]] [[1000]]
    test checked parent 29 0 [[Felt.ofInt (-3)]] [[Felt.ofInt (-3)]]
    test checked parent 32 0 [[4]] [[4]]
  | .ap =>
    let parent : checked.kind.Input :=
      hk.symm ▸ (show Metered.Kind.ap.Input from ScalarPrograms.Keep.Input.main)
    test checked parent 12 0 [[14],[6]] [[98]]
  | .integers =>
    let parent : checked.kind.Input :=
      hk.symm ▸ (show Metered.Kind.integers.Input from ScalarPrograms.Integers.Input.main)
    test checked parent 54 0 [] [[CompiledScalar.unsignedSum]]
    test checked parent 55 1 [] [[CompiledScalar.signedSum]]
    test checked parent 58 2 [[12345]] [[CompiledScalar.expression 12345]]
  | .conversions =>
    let parent : checked.kind.Input :=
      hk.symm ▸ (show Metered.Kind.conversions.Input from HairyCairoSpec.Source.Conversions.Input.caller)
    let x := HairyCairoSpec.Source.Conversions.sample
    test checked parent 44 0 [[147],[Felt.ofNat' x.val]]
      [[150],(HairyCairoSpec.Source.Conversions.narrow x).cells.map Felt.ofNat']
  | .addresses =>
    let parent : checked.kind.Input :=
      hk.symm ▸ (show Metered.Kind.addresses.Input from HairyCairoSpec.Source.Addresses.Input.caller)
    test checked parent 33 0 [[179],[0x123]] [[182],[0x123]]
    test checked parent 37 0 [[182],[Felt.ofInt (-1)]] [[185],[1]]
    test checked parent 41 0 [[185],[Felt.ofNat' (2^251)]] [[188],[1]]
    test checked parent 45 1 [[188],[0x456]] [[191],[0x456]]
    test checked parent 49 1 [[191],[Felt.ofInt (-5)]] [[194],[2]]
    test checked parent 50 2 [] [[0xabc+0xdef]]
  | .constants | .gas => require (!p.libfuncs.any (·.2.generic == "function_call")) "unexpected call"
  | .derived .int _ =>
    -- Every call of the composed caller, with its shifted source arguments.
    for e in Invocations.sites checked do
      let parent := Invocations.caller checked e
      let shift := fun (vs : List Sierra.Value) => match vs with
        | [rc] :: rest => [rc + Felt.ofNat' e.shift] :: rest
        | other => other
      let r := Metered.report checked.kind checked.binding
      let l := Metered.layout checked.kind checked.binding
      let f := (Metered.policy v p c cert md r checked.kind).function l e.input
      let some child := p.funcs.findIdx? (·.entry == f.entry) | throw (IO.userError "callee")
      test checked parent e.index child (shift (Metered.Kind.arguments v checked.kind e.input))
        (shift (Metered.Kind.expected v checked.kind e.input))
  | .derived .felt _ => pure ()

private def program (sourceDir dir work : System.FilePath) (native : Bool) : IO Unit := do
  let source ← IO.FS.readBinFile (sourceDir / "program.cairo")
  let (sj,sh) ← load (dir / "program.sierra.json")
  let (cj,_) ← load (dir / "program.casm.json")
  let (tj,_) ← load (work / "cert.json")
  let (mj,_) ← load (work / "meta.json")
  let (kj,_) ← load (work / "costs.json")
  let ⟨p,parsed⟩ ← IO.ofExcept (Automatic.attach (V1.Sierra.parse sj))
  let c ← IO.ofExcept (V1.Casm.parse cj)
  let t ← IO.ofExcept (Cert.parse tj)
  if native then
    let (lir,lh) ← load (work / "lir.json")
    let (wj,_) ← load (work / "lir-cert.json")
    let ⟨tr,checked⟩ ← IO.ofExcept (Automatic.attach (LirSierra.check lir sj wj lh sh))
    let target := Except.ok.inj ((LirSierra.target_parsed checked).symm.trans parsed)
    if h : tr.source.upstream = t.upstream ∧ tr.source.metered = true ∧ c.upstream = none then
      let release := ProgramProof.Release.placed checked target h.1 h.2.1 h.2.2
      let receipt ← IO.ofExcept (Metered.check t.upstream source p c t sj mj kj sh parsed release)
      controls receipt.checked
    else throw (IO.userError "wrong placed target or metadata")
  else if h : c.upstream = some t.upstream then
    let receipt ← IO.ofExcept (Metered.check t.upstream source p c t sj mj kj sh parsed (.pinned h))
    controls receipt.checked
  else throw (IO.userError "missing upstream profile")

/-- Run the same obligations on the exact pinned release and on the freshly
compiled files with their independent placement certificate. -/
def main (args : List String) : IO Unit := do
  let base :: root :: mode :: extra := args
    | throw (IO.userError "expected artifact and certificate roots, mode")
  require (extra.all (· ∈ ["i128_ops", "sint_ops"])) "unregistered extra program"
  require (mode == "--paired" || mode == "--reference") "proof route"
  for n in ["felt_arith","bounded_guarantees","boolean_ops","bounded_nonzero","legacy_constants",
            "ap_revocation","int_consts","gas_balance","conversions","sn_addresses"] ++ extra do
    let dir := System.FilePath.mk base / n
    let work := System.FilePath.mk root / n
    program dir dir work false
    if mode == "--paired" then program dir (work / "native") (work / "native") true
