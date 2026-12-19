import HairyCairoChecker.Source.Addresses
import ProgramRunner

/-! # Checked addresses and their direct calls on both metered translations -/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.V1
open HairyCairoSpec.Source.Addresses HairyCairoChecker.Source
open HairyCairoChecker.Source.Addresses
open HairyCairoSpec.Math.Address
open HairyCairoSpec.Math.Narrowing (branch)

variable {v : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta}

private abbrev Recheck := ByteArray → V1.Casm → Cert → Except String Unit

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def refuses (out : Except String Unit) (reason : String) : IO Unit := do
  match out with
  | .ok _ => throw (IO.userError s!"accepted changed {reason}")
  | .error e => require (e == reason) s!"expected {reason}, got {e}"

-- Semantic source and layout changes have stable labels for mutation reports.
private def sourceMutants : List (String × String × String) :=
  [("address-default","Option::None => 1","Option::None => 2"),
   ("hash-default","Option::None => 2","Option::None => 1"),
   ("address-type","Option<ContractAddress>","Option<ClassHash>"),
   ("hash-type","Option<ClassHash>","Option<ContractAddress>"),
   ("address-literal","0xabc","0xabd"),("hash-literal","0xdef","0xdee"),
   ("wrong-addition","a + h","a - h"),("small-address","0x123","0x124"),
   ("negative-address","to_address(-1)","to_address(1)"),
   ("endpoint","0x80000000","0x70000000"),("small-hash","0x456","0x455"),
   ("negative-hash","to_class_hash(-5)","to_class_hash(5)"),
   ("wrong-helper","to_address(0x123)","to_class_hash(0x123)"),
   ("omitted-literals"," + consts()","")]

private def artifacts (b : Bound v bytes p c cert md) (again : Recheck) : IO Nat := do
  discard <| IO.ofExcept (again bytes c cert)
  let mut count := 0
  let some src := String.fromUTF8? bytes | throw (IO.userError "source encoding")
  for (label,before,after) in sourceMutants do
    let bad := (src.replace before after).toUTF8
    require (bad != bytes) s!"inactive mutation {label}"
    refuses (again bad c cert) "source bytes"
    count := count + 1
  for bad in [bytes.push 0,bytes.extract 0 (bytes.size-1),bytes.set! 0 32] do
    refuses (again bad c cert) "source bytes"
    count := count + 1
  let other := if v == .cairo219 then Upstream.cairo222 else Upstream.cairo219
  let switched := if c.upstream.isSome then none else some v
  for (code,receipt) in [({c with upstream := switched},cert),({c with upstream := some other},cert),
      (c,{cert with upstream := other})] do
    refuses (again bytes code receipt) "artifact profile"
    count := count + 1
  for wrong in [[some 33,some 0,some 66,some 71],[some 0],[some 0,some 33,none,some 71],
      [some 0,some 33,some 65,some 71],cert.entries ++ [some 71]] do
    refuses (again bytes c {cert with entries := wrong}) "entry points"
    count := count + 1
  for j in [:c.bytecode.size] do
    refuses (again bytes {c with bytecode := c.bytecode.modify j (·+1)} cert) "machine code or hints"
    count := count + 1
  for j in [3,31,64,75,80,85,90,95,97] do
    refuses (again bytes {c with bytecode := c.bytecode.modify j (·+Int.ofNat PRIME)} cert)
      "machine code or hints"
    count := count + 1
  for j in [:c.hints.length] do
    for bad in [c.hints.eraseIdx j,c.hints.modify j (fun (o,h) => (o+1,h)),
        c.hints.modify j (fun (o,h) => (o,h ++ h)),c.hints.modify j (fun (o,h) => (o,h.map (·++"!")))] do
      refuses (again bytes {c with hints := bad} cert) "machine code or hints"
      count := count + 1
  let a := b.layout.address
  let h := b.layout.hash
  let z := b.layout.consts
  let g := b.layout.main
  for bad in [abi p {a with params := a.params.reverse} h z g,abi p a {h with rets := []} z g,
      abi p a h z {g with rets := g.rets.reverse},abi p a h {z with params := g.params} g,
      abi p {a with id := h.id} h z g,abi p h a z g,abi {p with declared := []} a h z g] do
    require (!bad) "accepted changed nominal declaration"
    count := count + 1
  for i in [:p.stmts.size] do
    require (!abi {p with stmts := p.stmts.set! i (.ret [999])} a h z g) s!"unchecked row {i}"
    let bad := {cert with stmts := cert.stmts.modify i fun row => {row with align := row.align+1}}
    refuses (again bytes c bad) "cost schedule"
    count := count + 2
  for i in AddressChecks.targets.map Prod.fst ++ AddressChecks.calls do
    let some (SStmt.invoke lf xs bs) := p.stmts[i]? | throw (IO.userError "site")
    let changed := bs.map fun br => {br with results := br.results.map (·+1)}
    require (!abi {p with stmts := p.stmts.set! i (.invoke lf xs changed)} a h z g)
      s!"unchecked output variables at {i}"
    let bad := {cert with stmts := cert.stmts.modify i fun row => {row with pc := row.pc+1}}
    require (!(again bytes c bad).isOk) s!"accepted relocated statement {i}"
    count := count + 2
  for (id,_) in p.types do
    let altered := p.types.map fun (j,d) => (j,if j == id then {d with generic := "other"} else d)
    require (!abi {p with types := altered} a h z g) s!"unchecked nominal type {id}"
    count := count + 1
  for bad in ([⟨[(1,300)],[]⟩,⟨[],[(13,[1])]⟩] : List Meta) do
    require (!(validate v bytes p c cert bad b.profile.2).isOk) "unexpected metadata"
    count := count + 1
  return count

private def casesToTest : List Input :=
  let values : List Int := [0,1,2,0x123,0x456,limit/top-1,limit/top,top*(limit/top)-1,
    top*(limit/top),limit-1,limit,limit+1,limit+top*((PRIME-limit)/top),-5,-1]
  [Kind.address,Kind.hash].flatMap (fun k => values.map fun n => .cast k (raw n)) ++ [.consts,.caller]

private def controls (b : Bound v bytes p c cert md) (obs : Lean.Json) (again : Recheck) :
    IO ProgramRunner.Counts := do
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  let resources ← IO.ofExcept (obs.getObjVal? "resources")
  let count ← IO.ofExcept (resources.getObjValAs? Nat "steps")
  let length ← IO.ofExcept (resources.getObjValAs? Nat "bytecode_len")
  let builtins ← IO.ofExcept (resources.getObjVal? "builtins")
  let cells ← IO.ofExcept (builtins.getObjValAs? Nat "range_check_builtin")
  require (status == "success" && count == steps .caller + 1 && length == c.bytecode.size &&
    cells == 3 * Input.caller.tests.length && values == [toString Input.caller.value])
    "pinned observation"
  require (b.report.uses == required && b.report.scopes == [("range_check",2)]) "range obligations"
  let mut rejected ← artifacts b again
  let mut checked := 0
  for i in casesToTest do
    let img := image c i
    let run := fun memory n => Automatic.checkRun p c cert md (b.layout.function i) memory n (args i)
    let vs ← IO.ofExcept (run img (steps i))
    require (vs == result i && vs.getLast? == some [Felt.ofNat' i.value]) "source result"
    let rc := AddressFrames.cursor i
    require (img.size == rc + 3*i.tests.length) "exact stack and range size"
    checked := checked + 1
    for (j,(_,x)) in i.tests.zipIdx.map Prod.swap do
      let start := rc+3*j
      let triple := (img.extract start (start+3)).toList.map Fin.val
      require (accepts PRIME x.val (branch limit x.val) triple) "independent split"
      let flag := if i == .caller then 117+12*j else 114
      require ((img[flag]! == 0) == decide (limit ≤ x.val)) "selector"
      let bad := img.set! flag (if img[flag]! == 0 then 1 else 0)
      require (!(run bad (steps i)).isOk) s!"wrong selector at {flag}"
      rejected := rejected + 1
      for pos in [start:start+3] do
        for z in [img[pos]!+1,Felt.ofNat' (2^128)] do
          require (!(run (img.set! pos z) (steps i)).isOk) s!"altered range cell {pos}"
          rejected := rejected + 1
    for k in [steps i - 1,steps i + 1] do
      require (!(run img k).isOk) s!"wrong instruction count {k}"
      rejected := rejected + 1
    require (!(run (img.modify (rc-1) (·+1)) (steps i)).isOk) "wrong result"
    rejected := rejected + 1
  return ⟨checked,rejected,none⟩

-- Some selectors and splits have several legal witnesses. Changing only
-- the comparison's truth value or making a column out of range must fail,
-- even if every instruction and the complete output stack still agree.
private def reshape (img : Array Felt) (ap rc bound : Nat) (a b : Felt) : Array Felt := Id.run do
  let shifted := b + AddressFrames.shift bound
  let mut ret := img
  for (j,z) in [(ap,a),(ap+1,b),(ap+2,a*AddressFrames.factor bound),(ap+3,shifted),
      (rc,a),(rc+1,b),(rc+2,shifted)] do
    ret := ret.set! j z
  return ret

-- Compare the two levels explicitly. The raw CPU relation on its own does
-- not impose the range builtin. Every invalid witness below passes this check.
private def cpu (c : V1.Casm) (i : Input) (img : Array Felt) (n : Nat)
    (stop : HairyCairoSpec.Casm.Registers) (observed : List Felt) : IO Unit := do
  let mem := Automatic.memoryAt img
  let mut s := Automatic.start c (AddressFrames.offset i) (args i)
  for j in [:n] do
    let some next := Automatic.hop mem s | throw (IO.userError s!"CPU step {j} in {repr i}")
    s := next.val
  require (decide (s = stop) &&
    (Refine.stackRef observed.length).eval mem s == some observed) "CPU output or RET mismatch"
  let some done := Automatic.hop mem s | throw (IO.userError "missing CPU return")
  require (decide (done.val = Automatic.exit s)) "CPU terminal registers"

private def witness (b : Bound v bytes p c cert md) (i : Input) (img : Array Felt)
    (n : Nat) (stop : HairyCairoSpec.Casm.Registers) (observed : List Felt) (valid : Bool) :
    IO Unit := do
  require (img != image c i) "inactive witness mutation"
  cpu c i img n stop observed
  let ran := Automatic.checkRun p c cert md (b.layout.function i) img n (args i)
  if valid then
    let vs ← IO.ofExcept ran
    require (vs == result i && vs.flatten == observed) "alternate source result"
  else
    let .error why := ran | throw (IO.userError "accepted out-of-range CPU witness")
    require (why == "OBL-AUTO-RUN: invalid machine execution or step count (including range checks)")
      s!"expected range refusal, got {why}"

private def variants (b : Bound v bytes p c cert md) : IO ProgramRunner.Counts := do
  let q := (PRIME-limit)/top
  let mut good := 0
  let mut bad := 0
  for k in [Kind.address,Kind.hash] do
    let check := fun (x : Raw) (img : Array Felt) (accepted valid : Bool) => do
      let i := Input.cast k x
      let triple := (img.extract 118 121).toList.map Fin.val
      require (triple.countP (fun z => decide (2^128 ≤ z)) == (if valid then 0 else 1))
        "wrong number of invalid columns"
      require (accepts PRIME x.val (if accepted then 0 else 1) triple == valid)
        "independent range witness"
      let value := if accepted then AddressFrames.field x else Felt.ofNat' k.fallback
      witness b i img (if accepted then 10 else 11) (AddressFrames.final k accepted) [121,value] valid
    -- The comparison asserts nonzero on success. No booleanity is assumed.
    let small := raw 0x123
    let original := image c (.cast k small)
    for flag in [(2 : Felt),Felt.ofInt (-1)] do
      check small (original.set! 114 flag) true true
      good := good + 1
    -- In the failure interval the terminal residue bound is q+1. At
    -- a positive multiple of q either (i,0) or (i-1,q) reconstructs it.
    for j in [1,top] do
      let x := raw (limit+j*q)
      let changed := reshape (image c (.cast k x)) 110 118 (PRIME-limit)
        (Felt.ofNat' (j-1)) (Felt.ofNat' q)
      check x changed false true
      good := good + 1
    -- Each column fails by itself, with the product, sum, shift and
    -- three memory copies changed together. The first two falsely accept
    -- the exclusive endpoint. The third preserves the full source return.
    let edge := raw limit
    let accepted := ((image c (.cast k edge)).set! 114 1).set! 117 (AddressFrames.field edge)
    check edge (reshape accepted 110 118 limit (Felt.ofNat' (top+1)) 0) true false
    check edge (reshape accepted 110 118 limit (Felt.ofNat' top) (Felt.ofNat' (limit/top))) true false
    let first := raw (limit+q)
    check first (reshape (image c (.cast k first)) 110 118 (PRIME-limit) 2 (Felt.ofInt (-(q : Int))))
      false false
    -- Force a false negative on the one input whose value equals the
    -- default. The stack still matches the entire expected result.
    let equal := raw k.fallback
    let wrong := ((image c (.cast k equal)).set! 114 0).set! 115 (AddressFrames.field equal - Felt.ofInt limit)
    check equal (reshape wrong 110 118 (PRIME-limit) (Felt.ofNat' top)
      (Felt.ofNat' (q+1+k.fallback))) false false
    bad := bad + 4
  let main := image c .caller
  let stop : HairyCairoSpec.Casm.Registers := ⟨105,179,109⟩
  let output := (result .caller).flatten
  witness b .caller ((main.set! 117 2).set! 153 (Felt.ofInt (-1))) 83 stop output true
  -- The -1 input is the last failure value. Its alternate high coefficient
  -- is one too large. All six CALL/RET pairs and the caller result survive.
  let forged := reshape main 125 182 (PRIME-limit) (Felt.ofNat' (top+1)) 0
  require ((forged.extract 179 194).toList.countP (fun z => decide (2^128 ≤ z.val)) == 1)
    "expected one invalid column across all five children"
  witness b .caller forged 83 stop output false
  return ⟨good+1,bad+1,none⟩
private def check (extra : Bool) : ProgramRunner.Check := fun ref native vm => do
  require vm.isNone "no external trace handler for this template"
  let bound ← IO.ofExcept
    (Addresses.bind ref.version ref.bytes ref.program ref.code ref.cert ref.md)
  let first ← if extra then variants bound else controls bound ref.observation fun raw code cert =>
    (Addresses.bind ref.version raw ref.program code cert ref.md).map fun _ => ()
  let some n := native | return (first,none)
  let ⟨b,_,_⟩ ← IO.ofExcept (paired bound n.replay n.code n.cert n.md)
  let second ← if extra then variants b else controls b ref.observation fun raw code cert =>
    (bindNative ref.version raw code cert n.md n.replay).map fun _ => ()
  return (first,some second)

/-- Replay all four address entries, including the actual paired native route. -/
def main (args : List String) : IO Unit :=
  match args with
  | "--witnesses" :: rest =>
    ProgramRunner.run rest "hc-test/address-witnesses/v1" (check true) AddressPlan.solve
  | _ => ProgramRunner.run args "hc-test/source-addresses/v1" (check false) AddressPlan.solve
