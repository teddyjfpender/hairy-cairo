import HairyCairoChecker.Source.ScalarPrograms
import ProgramRunner

/-! # Whole-domain field proofs, physical replays and refusal controls -/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.V1
open HairyCairoChecker.Source ScalarPrograms ProgramProof
open Lean (Json)

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError s!"scalar program: {msg}")

variable {v : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {t : Cert} {md : Meta}

-- A code mutation preserves only the release label. The entire proof
-- must be constructed again on the changed artifact.
private theorem sameLabel (pin : Release v p c) {d : V1.Casm}
    (h : d.upstream = c.upstream) : Release v p d := by
  cases pin with
  | pinned label => exact .pinned (h.trans label)
  | placed replay target profile metered label =>
    exact .placed replay target profile metered (h.trans label)

private abbrev Recheck := ByteArray → V1.Casm → Cert → Except String Unit

private def controls {I : Type} {L : Report → Type}
    {d : (r : Report) → Policy I (L r)} (b : Bound v bytes p c t md d)
    (_ : Exhaustive (d b.report) b.layout p c t md b.report)
    (main : I) (samples : List I) (obs : Json) (again : Recheck) (other : ByteArray)
    (signatures : List Bool) : IO ProgramRunner.Counts := do
  let spec := d b.report
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  let resources ← IO.ofExcept (obs.getObjVal? "resources")
  let steps ← IO.ofExcept (resources.getObjValAs? Nat "steps")
  let length ← IO.ofExcept (resources.getObjValAs? Nat "bytecode_len")
  require (status == "success" && steps == spec.steps main + 1 && length == c.bytecode.size &&
    values == (spec.result main).flatten.map (fun x => toString x.val)) "pinned answer or resources"
  discard <| IO.ofExcept (again bytes c t)
  let mut count := 0
  for raw in [bytes.push 0,bytes.extract 0 (bytes.size-1),bytes.set! 0 32,other] do
    let .error "source bytes" := again raw c t | throw (IO.userError "accepted source change")
    count := count+1
  for test in signatures do
    require (!test) "changed nominal type"
    count := count+1
  for entries in [[],t.entries.reverse,t.entries.tail,t.entries ++ [some 0]] do
    require (!(again bytes c {t with entries}).isOk) "wrong entry table"
    count := count+1
  for i in [:c.bytecode.size] do
    for change in [1,Int.ofNat PRIME] do
      let code := {c with bytecode := c.bytecode.modify i (·+change)}
      require (!(again bytes code t).isOk) s!"altered signed word {i}"
      count := count+1
  require (!(again bytes {c with hints := [(0,["extra"])]} t).isOk) "unbound hint"
  count := count+1
  for input in samples do
    let f := spec.function b.layout input
    let img := spec.image c input
    let n := spec.steps input
    let args := spec.args input
    let run := fun memory steps xs => Automatic.checkRun p c t md f memory steps xs
    let obs ← IO.ofExcept (run img n args)
    require (obs == spec.result input) "full result groups"
    for i in [1+c.bytecode.size:img.size] do
      require (!(run (img.modify i (·+1)) n args).isOk) s!"wrong link, operand or result {i}"
      count := count+1
    for shift in [n-1,n+1] do
      require (!(run img shift args).isOk) "wrong return step"
      count := count+1
    for wrong in [args ++ [[0]], [[]], [args.flatten ++ [0]]] do
      require (!(run img n wrong).isOk) "argument shape"
      count := count+1
  return ⟨samples.length,count,none⟩

/-- The same file without the attribute that the release requires on external declarations. -/
private def unattributed (raw : ByteArray) : ByteArray :=
  ((String.fromUTF8! raw).replace "#[allow(extern_outside_corelib)]\n" "").toUTF8

private def pairSamples : List Keep.Input :=
  let top := Felt.ofNat' (PRIME-1)
  [.main, .pair 14 6, .pair 0 0, .pair 1 0, .pair 0 top, .pair top 0, .pair top top,
   .pair 1 top, .pair top 2, .pair 5 (Felt.ofNat' (PRIME-2))]

private def exprSamples : List Integers.Input :=
  [.main, .unsignedSum, .signedSum] ++
  ([0,1,2,5,12345,2^128,PRIME-11,PRIME-10,PRIME-9,PRIME-1] : List Nat).map
    fun n => .openValue (Felt.ofNat' n)

private def keep (b : Bound v bytes p c t md (Keep.policy v p c t md))
    (obs : Json) : IO ProgramRunner.Counts := do
  let f := b.layout.child
  let g := b.layout.main
  let again : Recheck := fun raw code cert =>
    if h : code.upstream = c.upstream then
      (Keep.validate v raw p code cert md (sameLabel b.profile.2 h)).map fun _ => ()
    else .error "release"
  controls b (Keep.all_inputs b) .main pairSamples obs again (unattributed (Keep.text v))
    [Keep.abi p {f with params := f.params.tail} g, Keep.abi p f {g with params := f.params},
     Keep.abi p {f with rets := []} g, Keep.abi p f {g with rets := []},
     Keep.abi {p with declared := []} f g, Keep.abi {p with types := p.types ++ p.types} f g]

private def integers (b : Bound v bytes p c t md (Integers.policy v p c t md))
    (obs : Json) : IO ProgramRunner.Counts := do
  let u := b.layout.pos
  let s := b.layout.neg
  let f := b.layout.child
  let g := b.layout.main
  let again : Recheck := fun raw code cert =>
    if h : code.upstream = c.upstream then
      (Integers.validate v raw p code cert md (sameLabel b.profile.2 h)).map fun _ => ()
    else .error "release"
  controls b (Integers.all_inputs b) .main exprSamples obs again (unattributed (Integers.text v))
    [Integers.abi p {u with rets := g.rets} s f g, Integers.abi p u {s with rets := []} f g,
     Integers.abi p u s {f with params := []} g, Integers.abi p u s f {g with rets := u.rets},
     Integers.abi p u s f {g with rets := u.rets ++ s.rets ++ f.rets},
     Integers.abi {p with declared := []} u s f g, Integers.abi {p with types := p.types ++ p.types} u s f g]

private def checkKeep : ProgramRunner.Check := fun ref native vm => do
  require vm.isNone "unexpected VM evidence"
  if pin : ref.code.upstream = some ref.version then
    let a ← IO.ofExcept (Keep.validate ref.version ref.bytes ref.program ref.code ref.cert ref.md (.pinned pin))
    let first ← keep a ref.observation
    let some n := native | return (first, none)
    if h : n.tr.source.upstream = ref.version ∧ n.tr.source.metered = true ∧ n.code.upstream = none then
      let b ← IO.ofExcept (Keep.validate ref.version ref.bytes n.tr.target n.code n.cert n.md
        (.placed n.replay rfl h.1 h.2.1 h.2.2))
      let _ := b.evidence.lowered n.replay
      let _ := a.evidence.preserves.parallel b.evidence.preserves
      return (first,some (← keep b ref.observation))
    else throw (IO.userError "native profile")
  else throw (IO.userError "missing upstream profile")

private def checkIntegers : ProgramRunner.Check := fun ref native vm => do
  require vm.isNone "unexpected VM evidence"
  if pin : ref.code.upstream = some ref.version then
    let a ← IO.ofExcept (Integers.validate ref.version ref.bytes ref.program ref.code ref.cert ref.md (.pinned pin))
    let first ← integers a ref.observation
    let some n := native | return (first, none)
    if h : n.tr.source.upstream = ref.version ∧ n.tr.source.metered = true ∧ n.code.upstream = none then
      let b ← IO.ofExcept (Integers.validate ref.version ref.bytes n.tr.target n.code n.cert n.md
        (.placed n.replay rfl h.1 h.2.1 h.2.2))
      let _ := b.evidence.lowered n.replay
      let _ := a.evidence.preserves.parallel b.evidence.preserves
      return (first,some (← integers b ref.observation))
    else throw (IO.userError "native profile")
  else throw (IO.userError "missing upstream profile")

/-- Select the exact source profile before parsing either producer's files. -/
def main (args : List String) : IO Unit :=
  match args with
  | "ap_revocation" :: rest => ProgramRunner.run rest "hc-test/source-revocation/v1" checkKeep
  | "int_consts" :: rest => ProgramRunner.run rest "hc-test/source-integers/v1" checkIntegers
  | _ => throw (IO.userError "unknown scalar source")
