import HairyCairoChecker.SierraCasm.AutomaticByte
import HairyCairoChecker.Source.CompiledPayload
import HairyCairoChecker.SierraCasm.OutcomeRun
import HairyCairoChecker.SierraCasm.SignedMix
import HairyCairoChecker.SierraCasm.Manhattan
import HairyCairoChecker.SierraCasm.Area
import HairyCairoChecker.LirSierra.Format
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Sha256

/-! Metered controls for the second, nondeterministic outcome policy.
The Sierra relation leaves the error address free. Check actual allocated
words on the separate machine witnesses, including the pinned panic caller. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine.TypedFlow
open HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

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
  let table ← Gas.Costs.parse k cert.upstream
  let solved ← Gas.solveMeta p table sh
  unless solved.isEmpty && table.usages.isEmpty && table.entries.isEmpty do throw "unexpected gas"
  for (i, amount) in table.apChanges do
    unless (cert.stmts[i]?.map (·.align)) == some amount do throw s!"alignment at {i}"
  return {gas := solved, usages := table.usages}

private def sample (p : V1.Sierra) (md : Meta) (f : SFunc) (args : List Value)
    (expected : Outcome) : IO Unit := do
  let o ← IO.ofExcept (AutomaticOutcome.evaluate p md f args)
  require (decide (o = expected)) s!"unexpected result {(o.render 7).map (·.map Fin.val)}"
  let some goal := AutomaticOutcome.post p f | throw (IO.userError "missing result layout")
  for ptr in [0,1,Felt.ofNat' (PRIME-1)] do
    let v := o.render ptr
    require (v.length == goal.arity) "wrong result arity"
    match o with
    | .success vs =>
      match goal with
      | .ordinary ts =>
        require (v == vs && ts.length == 2 && ts.head? == some (scalar .rc) && decide (Typed ts vs)) "ordinary helper result"
      | _ => require (v == vs && (vs.getLast?.bind List.head?) == some 0) "success selector"
    | .failure r pad =>
      let .result _ data rc := goal | throw (IO.userError "failure outside panic result")
      require (r.isSome == rc && pad == data.cells.length-2 &&
        v == r.toList.map (fun q => [q]) ++ [1 :: List.replicate pad 0 ++ [ptr,ptr+1]]) "error layout"
    | .payload => require (v == [[ptr,ptr+1]]) "payload layout"
    | .panic .. => throw (IO.userError "panic value outside a book")
    | .emptySpan .. => throw (IO.userError "unexpected metered wrapper")

private def value (n : Nat) : Json :=
  let limbs := (List.range 8).map fun i => n / 2^(32*i) % 2^32
  let digits := (limbs.reverse.dropWhile (· == 0)).reverse
  Json.mkObj [("Value",.arr #[Lean.toJson (if n == 0 then 0 else 1),Lean.toJson digits])]

-- The maximal high half is unreachable for a product, but the primitive
-- still admits and checks the maximum, on its own first branch.
private def carryControls (p : V1.Sierra) : IO Unit := do
  let k := 2^128
  let top := Felt.ofNat' (k-1)
  let some (_,trim) := p.libfuncs.find? (·.2.generic == "bounded_int_trim_max") | throw (IO.userError "trim")
  let some (_,add) := p.libfuncs.find? (·.2.generic == "bounded_int_add") | throw (IO.userError "add")
  let some (_,up) := p.libfuncs.find? (·.2.generic == "upcast") | throw (IO.userError "upcast")
  let trimOp := Impl.trim (2^128-1)
  let addOp := Impl.feltBinOp .add
  let some tr := Automatic.ruleFor p trim trimOp | throw (IO.userError "trim rule")
  let some inc := Automatic.ruleFor p add addOp | throw (IO.userError "increment rule")
  let some cast := Automatic.ruleFor p up .passthrough | throw (IO.userError "cast rule")
  require (tr.outputs[0]? == some [] && tr.eval [[top]] == (0,[]) &&
    !decide (Typed tr.inputs [[Felt.ofNat' k]])) "trim endpoint"
  for n in [0,1,k-2] do
    let x := Felt.ofNat' n
    let y := Felt.ofNat' (n+1)
    require (tr.eval [[x]] == (1,[[x]]) && decide (Typed inc.inputs [[x],[1]]) &&
      inc.eval [[x],[1]] == (0,[[y]]) && decide (Typed cast.inputs [[y]]) &&
      cast.eval [[y]] == (0,[[y]])) "lost carry or wrong increment"
  for args in [[[top],[1]],[[0],[0]],[[0],[2]]] do
    require (!decide (Typed inc.inputs args)) "wrong carry or singleton"
  require (!decide (Typed cast.inputs [[0]]) && !decide (Typed cast.inputs [[Felt.ofNat' k]]))
    "out-of-bounds positive cast"
  require ((Automatic.ruleFor p trim (.trim 0)).isNone &&
    (Automatic.ruleFor p {trim with args := trim.args ++ trim.args} trimOp).isNone) "wrong trim"
  -- Declared in the other order, 1 + x takes its operands only in that order.
  let some swapped := Automatic.ruleFor p {add with args := add.args.reverse} addOp
    | throw (IO.userError "reversed declaration")
  require (swapped.inputs == inc.inputs.reverse && swapped.outputs == inc.outputs &&
    swapped.inputs != inc.inputs && !decide (Typed swapped.inputs [[0],[1]])) "wrong operand order"
  let some [left,_] := add.args.mapM typeArg | throw (IO.userError "operand")
  let some [out,_] := up.args.mapM typeArg | throw (IO.userError "target")
  let bound := fun (program : V1.Sierra) (id hi : Nat) =>
    {program with types := program.types.map fun (i,d) =>
      (i,if i == id then {d with args := d.args.take 1 ++ [value hi]} else d)}
  let bad := bound (bound p left (k-1)) out k
  require ((Automatic.ruleFor bad trim trimOp).isNone &&
    (Automatic.ruleFor bad up .passthrough).isNone) "accepted carry exceeding u128"
  -- The sum itself is exact in the wider interval [1, 2^128]. A tighter one refuses it.
  let some wide := Automatic.ruleFor bad add addOp | throw (IO.userError "wide carry")
  require (wide.eval [[top],[1]] == (0,[[Felt.ofNat' k]]) && !decide (Typed inc.inputs [[top],[1]]) &&
    (Automatic.ruleFor (bound p left (k-1)) add addOp).isNone &&
    (Automatic.ruleFor (bound p out (k-2)) add addOp).isNone) "carry outside its declared interval"

private def wordControls (p : V1.Sierra) : IO Unit := do
  let get := fun name => (p.libfuncs.find? (·.2.generic == name)).map Prod.snd
  let some tmin := get "bounded_int_trim_min" | throw (IO.userError "missing trim_min")
  let some tmax := get "bounded_int_trim_max" | throw (IO.userError "missing trim_max")
  let some sub := get "bounded_int_sub" | throw (IO.userError "missing decrement")
  let some add := get "bounded_int_add" | throw (IO.userError "missing increment")
  let some [word] := tmin.args.mapM typeArg | throw (IO.userError "missing word")
  let some [positive,one] := sub.args.mapM typeArg | throw (IO.userError "missing positive interval")
  let some [below,_] := add.args.mapM typeArg | throw (IO.userError "missing lower interval")
  let up := fun src => (p.libfuncs.find? fun (_,d) =>
    d.generic == "upcast" && d.args.mapM typeArg == some [src,word]).map Prod.snd
  let some pos := up positive | throw (IO.userError "missing positive cast")
  let some low := up below | throw (IO.userError "missing lower cast")
  let some mn := Automatic.ruleFor p tmin (.trim 0) | throw (IO.userError "minimum")
  let some mx := Automatic.ruleFor p tmax (.trim 65535) | throw (IO.userError "maximum")
  let some plus := Automatic.ruleFor p add (.feltBinOp .add) | throw (IO.userError "addition")
  let some minus := Automatic.ruleFor p sub (.feltBinOp .sub) | throw (IO.userError "subtraction")
  let some fromLow := Automatic.ruleFor p low .passthrough | throw (IO.userError "low upcast")
  let some fromPos := Automatic.ruleFor p pos .passthrough | throw (IO.userError "positive upcast")
  for n in [:65536] do
    let x := Felt.ofNat' n
    require (mn.eval [[x]] == (if n == 0 then (0,[]) else (1,[[x]])) &&
      mx.eval [[x]] == (if n == 65535 then (0,[]) else (1,[[x]]))) "u16 endpoint selection"
    let inc := decide (Typed plus.inputs [[x],[1]])
    let dec := decide (Typed minus.inputs [[x],[1]])
    require (inc == (n < 65535) && dec == (0 < n) &&
      decide (Typed fromLow.inputs [[x]]) == inc && decide (Typed fromPos.inputs [[x]]) == dec)
      "u16 interval membership"
    if inc then
      let result := [[Felt.ofNat' (n+1)]]
      require (plus.eval [[x],[1]] == (0,result) && fromPos.eval result == (0,result)) "u16 increment"
    if dec then
      let result := [[Felt.ofNat' (n-1)]]
      require (minus.eval [[x],[1]] == (0,result) && fromLow.eval result == (0,result)) "u16 decrement"
  require (!decide (Typed mn.inputs [[65536]]) && !decide (Typed mx.inputs [[65536]]) &&
      !decide (Typed minus.inputs [[1],[0]]) && !decide (Typed minus.inputs [[1],[2]])) "invalid bounds"
  require ((Automatic.ruleFor p tmin (.trim 65535)).isNone && (Automatic.ruleFor p tmax (.trim 0)).isNone &&
    (Automatic.ruleFor p {sub with args := sub.args.reverse} (.feltBinOp .sub)).isNone &&
    (Automatic.ruleFor p {low with args := low.args ++ low.args} .passthrough).isNone)
    "incorrect endpoint, order or arity"
  let edit := fun id vals => {p with types := p.types.map fun (i,d) =>
    (i,if i == id then {d with args := vals.map value} else d)}
  let wrongPos := edit positive [1,65536]
  let wrongLow := edit below [0,65535]
  require ((Automatic.ruleFor wrongPos tmin (.trim 0)).isNone &&
    (Automatic.ruleFor wrongPos pos .passthrough).isNone &&
    (Automatic.ruleFor wrongLow tmax (.trim 65535)).isNone &&
    (Automatic.ruleFor (edit below [0,65536]) low .passthrough).isNone) "changed result intervals"
  -- [0, 65535] still fits a u16. The rule must then demand the wider operand type.
  let some whole := Automatic.ruleFor wrongLow low .passthrough | throw (IO.userError "full-range cast")
  require (whole.inputs != fromLow.inputs && whole.outputs == fromLow.outputs &&
    decide (Typed whole.inputs [[65535]]) && !decide (Typed whole.inputs [[65536]])) "full-range cast domain"
  for q in [wrongPos,wrongLow,edit one [1,2],
      {p with declared := (positive,[true,false,false,false]) :: p.declared.filter (·.1 != positive)}] do
    require (Automatic.ruleFor q sub (.feltBinOp .sub)).isNone "incorrect decrement domain or permissions"

-- A direct integer oracle. The range-check costs distinguish a rejected
-- subtraction, a rejected negation, a rejected cast and both successes.
private def signedByteAnswer (p : Felt) (a b : Int) : Outcome :=
  let d := a-b
  if d < -128 || 127 < d then .failure (some (p+1)) 0
  else if d == -128 then .failure (some (p+3)) 0
  else if d < 0 then .success [[p+7],[0,0,Felt.ofInt ((-d)/2)]]
  else if 128 ≤ 2*d then .failure (some (p+4)) 0
  else .success [[p+5],[0,0,Felt.ofInt (2*d)]]

private def signedByteSamples (p : V1.Sierra) (md : Meta) (f : SFunc) : IO Unit := do
  let ⟨run,_⟩ ← IO.ofExcept (AutomaticOutcome.prepare p md f)
  let start := Felt.ofNat' (PRIME-1)
  for x in [:256] do
    for y in [:256] do
      let a := (x : Int)-128
      let b := (y : Int)-128
      let actual ← IO.ofExcept (run [[start],[Felt.ofInt a],[Felt.ofInt b]])
      require (decide (actual = signedByteAnswer start a b)) s!"wrong signed result at {a} and {b}"
      require (decide (actual = Refine.TypedFlow.SignedMix.result start a b))
        s!"numerical specification diverged at {a} and {b}"
  for (x,y) in ([(-128,1),(127,-1),(-128,0),(-127,0),(-1,0),(0,0),(63,0),(64,0)] : List (Int × Int)) do
    sample p md f [[11],[Felt.ofInt x],[Felt.ofInt y]] (signedByteAnswer 11 x y)
  for n in ([-129,128,255,2^128] : List Int) do
    for i in ([1,2] : List Nat) do
      let .error why := run ([[0],[0],[0]].set i [Felt.ofInt n])
        | throw (IO.userError "accepted a non-byte signed input")
      require (why.endsWith "outside semantic domain") why

-- A nonzero high word exits before narrowing. The sign determines which
-- low-word bound applies. Signed arithmetic consumes one RC cell here.
private def signedProductAnswer (p : Felt) (z : Int) : Outcome :=
  if z.natAbs ≥ 2^128 then .failure (some (p+11)) 0
  else if z < -(2^127) || z ≥ 2^127 then .failure (some (p+12)) 0
  else .success [[p+12],[0,0,Felt.ofInt z]]

private def polynomialAnswer (p : Felt) (x : Int) : Outcome := Id.run do
  let a := 3*x
  let b := a*x
  let c := 17*x
  for (ptr,z) in [(p,a),(p+12,b),(p+24,c)] do
    let product := signedProductAnswer ptr z
    if let .failure .. := product then return product
  let d := b-c
  if d < -(2^127) || d ≥ 2^127 then return .failure (some (p+37)) 0
  let e := d+5
  if e < -(2^127) || e ≥ 2^127 then return .failure (some (p+38)) 0
  return .success [[p+38],[0,0,Felt.ofInt e]]

private def polynomialSamples (p : V1.Sierra) (md : Meta) (f : SFunc) : IO Unit := do
  let limit : Int := 2^127
  let start := Felt.ofNat' (PRIME-1)
  let ⟨run,_⟩ ← IO.ofExcept (AutomaticOutcome.prepare p md f)
  -- Inputs immediately around the first two low-word and high-word thresholds.
  for k in [0,5,7530851732716320752,10650232656628343401,limit/3,2*limit/3,limit-1] do
    for n in [k-1,k,k+1] do
      for x in [n,-n] do
        if -limit ≤ x && x < limit then
          let actual ← IO.ofExcept (run [[start],[Felt.ofInt x]])
          require (decide (actual = polynomialAnswer start x)) s!"wrong polynomial result at {x}"
  for n in [-limit-1,limit] do
    let .error why := AutomaticOutcome.evaluate p md f [[start],[Felt.ofInt n]]
      | throw (IO.userError "invalid polynomial input")
    require (why.endsWith "outside semantic domain") why

private def storageControls (p : V1.Sierra) (md : Meta) (f : SFunc) : IO Unit := do
  let some id := Automatic.storageId p | throw (IO.userError "missing storage address")
  let some ty := p.types.lookup id | throw (IO.userError "storage type")
  let some (_,narrow) := p.libfuncs.find? (·.2.generic == "storage_address_try_from_felt252")
    | throw (IO.userError "missing checked address cast")
  let some (_,cast) := p.libfuncs.find? (·.2.generic == "storage_address_to_felt252")
    | throw (IO.userError "missing address conversion")
  let op := Impl.wideInterval (2^251)
  let some rule := Automatic.ruleFor p narrow op | throw (IO.userError "missing storage rule")
  let some widen := Automatic.ruleFor p cast .passthrough | throw (IO.userError "missing widening rule")
  let tyCell := scalar (.address .storage)
  require (rule.inputs == [scalar .rc,scalar .field] && rule.outputs == [[scalar .rc,tyCell],[scalar .rc]]
    && widen.inputs == [tyCell] && widen.outputs == [[scalar .field]] &&
    tyCell != scalar (.address .contract) && tyCell != scalar (.address .classHash)) "storage cast domains"
  for n in [0,1,2^128,2^251-1,2^251,2^251+1,PRIME-1] do
    let x := Felt.ofNat' n
    require (decide (Typed widen.inputs [[x]]) == (n < 2^251)) "storage domain"
    for q in [0,11,Felt.ofNat' (PRIME-2)] do
      let r := q + Felt.ofNat' 3
      let expected := if n < 2^251 then Outcome.success [[r],[0,0,x]] else .failure (some r) 0
      sample p md f [[q],[x]] expected
  for n in [2^250,2^251-1,2^251+1] do
    require (Automatic.ruleFor p narrow (.wideInterval n)).isNone "incorrect storage limit"
  require ((Automatic.ruleFor p {narrow with args := [value 0]} op).isNone &&
    (Automatic.ruleFor p {cast with args := [value 0]} .passthrough).isNone &&
    (Automatic.ruleFor p ⟨"storage_base_address_from_felt252",[]⟩ op).isNone &&
    (Automatic.ruleFor p ⟨"storage_address_from_base",[]⟩ .passthrough).isNone) "wrong address specialization"
  let alias := (p.types.map Prod.fst).foldl max 0 + 1
  let some sz := p.sizes.lookup id | throw (IO.userError "storage size")
  let invalid := [{p with types := (alias,ty) :: p.types, sizes := (alias,sz) :: p.sizes},
    {p with types := p.types.map fun (n,d) => (n, if n == id then {d with args := [value 0]} else d)},
    {p with sizes := p.sizes.map fun (n,s) => (n, if n == id then {s with size := 2} else s)},
    {p with declared := (id,[true,false,false,false]) :: p.declared.filter (·.1 != id)}]
  for q in invalid do
    require ((Automatic.domain q id).isNone && (Automatic.ruleFor q narrow op).isNone &&
      (Automatic.ruleFor q cast .passthrough).isNone && !AutomaticOutcome.entryValid q md f)
      "ambiguous or malformed storage declaration"
  for other in ["StorageBaseAddress","ContractAddress","ClassHash"] do
    let q := {p with types := p.types.map fun (n,d) => (n, if n == id then {d with generic := other} else d)}
    require (!AutomaticOutcome.entryValid q md f) "foreign address domain"

private def arithmetic (name : String) (p : V1.Sierra) (md : Meta) (f : SFunc) : IO (List Value) := do
  let x := 2^32-1
  let y := 2^64-1
  let w := 2^128-1
  let input := fun (args : List (List Nat)) => [11] :: args.map (·.map Felt.ofNat')
  let check := fun args (rc : Nat) (v : Option Nat) => do
    let q := Felt.ofNat' (11+rc)
    let o := match v with
      | none => Outcome.failure (some q) 0
      | some n => .success [[q],[0,0,Felt.ofNat' n]]
    sample p md f (input args) o
  let zero ← match name with
    | "match_enum" => do
      let sides := [0,1,3,65535,65536,x]
      for side in sides do
        let square := side * side
        check [[5,0,side]] 1 (if square > x then none else some square)
        for other in sides do
          let area := side * other
          check [[3,side,other]] 1 (if area > x then none else some area)
      check [[1,0,0]] 0 (some 0)
      for invalid in [[0,0,0],[2,0,0],[4,0,0],[6,0,0],[7,0,0],[PRIME-1,0,0],
          [5,1,7],[1,1,0],[1,0,1],[5,0,x+1],[3,x+1,0],[3,0,x+1],[5,7],[3,0,0,0]] do
        let .error why := AutomaticOutcome.evaluate p md f (input [invalid])
          | throw (IO.userError "accepted invalid selector, padding or payload")
        require (why.endsWith "outside semantic domain") why
      pure [[1,0,0]]
    | "storage_roundtrip" => do
      storageControls p md f
      pure [[0]]
    | "struct_option" => do
      let bound : Int := 2^63
      let points := [-bound,1-bound,-25,-1,0,1,17,bound-1]
      for a in points do
        for b in points do
          let expected := if a == -bound then Outcome.failure (some 12) 0
            else if b == -bound then .failure (some 14) 0
            else .success [[16],[0,0,Felt.ofNat' (a.natAbs+b.natAbs)]]
          require (decide (expected = Refine.TypedFlow.Manhattan.result 11 a b))
            s!"distance law diverged at {a},{b}"
          sample p md f [[11],[Felt.ofInt a,Felt.ofInt b]] expected
      for bad in [bound,-bound-1] do
        for coords in [[0,Felt.ofInt bad],[Felt.ofInt bad,0]] do
          let .error why := AutomaticOutcome.evaluate p md f [[11],coords]
            | throw (IO.userError "accepted invalid signed point member")
          require (why.endsWith "outside semantic domain") why
      pure [[0,0]]
    | "i128_math" => do
      polynomialSamples p md f
      pure [[0]]
    | "i8_math" => do
      signedByteSamples p md f
      pure [[0],[0]]
    | "u32_math" => do
      check [[1],[2]] 1 none
      check [[x],[0]] 9 (some (x/1000 + (x%1000)*3))
      check [[1000],[1]] 9 (some 2997)
      pure [[0],[0]]
    | "u64_math" => do
      check [[y],[2]] 1 none
      check [[y],[1]] 4 (some 1)
      check [[0],[y]] 4 (some y)
      pure [[0],[0]]
    | "u128_math" => do
      check [[5],[w]] 2 none
      check [[0],[2^120]] 11 none
      check [[w],[5]] 16 (some (4+(5+2^64)*65535/3))
      check [[0],[0]] 15 (some ((2^64*65535)%7))
      pure [[0],[0]]
    | "u256_math" => do
      let k := 2^128
      let m := k*k
      let limbs := fun n : Nat => [n%k,n/k]
      -- Three multiplication checks and two additions take 29 RC cells.
      -- Zero tests on the high limbs can introduce one or two subtractions.
      for (a,b,cost) in [(0,0,30),(k-1,1,30),(k+1,k-1,30),(m-1,0,30),(0,k,31),
          (m-1,1,30),(m-1,k-1,30),(m-k,k-1,30),(m-1,m-1,29),(k-1,m-1,29),
          (m-k,2*k,31),(65535,0,30),(65536,0,30),(k*65536-1,0,30)] do
        let c := a+b*b
        let rc := Felt.ofNat' (11+cost + if b*b ≥ m then 0 else if c ≥ m then 2 else 34)
        let result := if c ≥ m then Outcome.failure (some rc) 0
          else .success [[rc],0 :: (limbs (c/65536 + c%65536)).map Felt.ofNat']
        sample p md f (input [limbs a,limbs b]) result
      pure [[0,0],[0,0]]
    | "u256_muldiv" => do
      let k := 2^128
      let m := k*k
      let limbs := fun n : Nat => [n%k,n/k]
      -- Each call consumes 42 cells for the wide product and 57 for the
      -- division with its five verified products, independently of rounding.
      for (a,b,d) in [(0,0,1),(1,1,2),(k-1,2,3),(k,k,k),(m-1,m-1,m-1),(m-2,m-2,m-3),
          (m-1,m-1,1),(m-1,m-1,k),(m-1,1,k),(m-1,2,1),(m-1,1,1),(2*k-1,1,2)] do
        for up in [false,true] do
          let q := a*b/d
          let result := q + if up && a*b%d != 0 then 1 else 0
          let expected := if q ≥ m then Outcome.success [[110],[0,1,0,0]]
            else if result ≥ m then .failure (some 110) 1
            else .success [[110],0 :: 0 :: (limbs result).map Felt.ofNat']
          sample p md f (input [limbs a,limbs b,limbs d,[if up then 1 else 0]]) expected
      let valid := [[0,0],[0,0],[1,0],[0]]
      for bad in [valid.set 2 [0,0],valid.set 2 [0,k],valid.set 3 [2]] do
        let .error why := AutomaticOutcome.evaluate p md f (input bad)
          | throw (IO.userError "invalid divisor or Boolean")
        require (why.endsWith "outside semantic domain") why
      pure valid
    | "integer_sqrt" => do
      check [[0],[0],[w,w]] 17 (some w)
      check [[1],[0],[w,w]] 17 none
      check [[0],[0],[0,0]] 17 (some 0)
      pure [[0],[0],[0,0]]
    | "div_rem" => do
      let qr := fun (n d : Nat) => n/d + n%d
      check [[x],[y],[w]] 15 (some (qr x 7 + qr y 1000003 + qr w (2^64-5)))
      check [[1],[2],[3]] 15 (some 6)
      pure [[0],[0],[0]]
    | "small_checks" => do
      wordControls p
      for (a,b,c,d) in [(60000,210,7,7),(712,59,0,255),(0,0,1,1),(1,0,1,1),
          (65535,1,1,1),(65534,1,1,1),(0,1,1,2),(65535,0,1,2),(65535,1,1,2),(0,0,1,2)] do
        let expected := if c == d then
            if a+b == 0 || a+b ≥ 65536 then none else some (a+b-1)
          else if a < b || a-b == 65535 then none else some (a-b+1)
        check [[a],[b],[c],[d]] 1 expected
      for (i,x) in [(1,65536),(2,65536),(3,256),(4,256)] do
        let bad := [[11],[1],[1],[1],[1]].set i [Felt.ofNat' x]
        let .error why := AutomaticOutcome.evaluate p md f bad | throw (IO.userError "admitted bad width")
        require (why.endsWith "outside semantic domain") why
      pure [[0],[0],[0],[0]]
    | "tuple_struct" => do
      let bound : Int := 2^63
      let points : List (Int × Int × Int × Int) :=
        [(0,0,0,0),(-3,7,10,-2),(10,-2,-3,7),(0,-8,0,17),(-bound,0,-1,0),
         (0,0,-bound,0),(-bound,0,0,0),(0,-bound,0,0),(0,0,0,-bound),
         (0,0,bound-1,1),(bound-1,1,0,0),(-bound,-bound,bound-1,bound-1)]
      for (a,b,c,d) in points do
        let dx := (a-c).natAbs
        let dy := (b-d).natAbs
        -- Each signed comparison uses one RC cell, a successful arithmetic
        -- step uses two, and a signed overflow uses one.
        let expected := if dx ≥ 2^63 then Outcome.failure (some 13) 0
          else if dy ≥ 2^63 then .failure (some 16) 0
          else if dx+dy ≥ 2^63 then .failure (some 18) 0
          else .success [[19],[0, Felt.ofNat' (dx+dy), if (a,b) == (c,d) then 1 else 0]]
        sample p md f [[11],[Felt.ofInt a,Felt.ofInt b],[Felt.ofInt c,Felt.ofInt d]] expected
      for bad in [bound,-bound-1] do
        let .error why := AutomaticOutcome.evaluate p md f [[11],[Felt.ofInt bad,0],[0,0]]
          | throw (IO.userError "accepted out-of-range signed coordinate")
        require (why.endsWith "outside semantic domain") why
      pure [[0,0],[0,0]]
    | "wide_mul" => do
      carryControls p
      for (a,b,c,d) in [(0,0,0,0),(1,1,w,1),(y,y,w,w),(y,y,w,1),(y,y,1,2)] do
        let n := a*b + c*d
        let limbs := [0,Felt.ofNat' (n%2^128),Felt.ofNat' (n/2^128)]
        sample p md f (input [[a],[b],[c],[d]]) (.success [[21],limbs])
      pure [[0],[0],[0],[0]]
    | "panic_path" => do
      check [[10],[0]] 0 none
      check [[10],[2]] 3 (some 5)
      check [[x],[1]] 3 (some x)
      pure [[0],[0]]
    | _ => throw (IO.userError s!"unexpected case {name}")
  let args := input zero
  -- A felt252 input legitimately includes 2^128. Reject a two-cell field instead.
  let invalid := if name == "storage_roundtrip" then [0,0] else [Felt.ofNat' (2^128)]
  let .error e := AutomaticOutcome.evaluate p md f (args.set 1 invalid)
    | throw (IO.userError "accepted invalid argument")
  require (e.endsWith "outside semantic domain") e
  return args


private def selectorOne (p : V1.Sierra) (md : Meta) (i : Nat) : Option Nat := do
  let (.enumInit 1 _,_,_) ← sourceAt p md i | none
  let .invoke lf _ _ ← p.stmts[i]? | none
  let d ← p.libfuncs.lookup lf
  let [a,b] := d.args | none
  guard (d.generic == "enum_init" && valueArg b == some 1)
  typeArg a

-- A raw selector of one is also Boolean true. Pin the concrete sites of
-- each nominal type independently, including the caller's second result.
private def selectors (p : V1.Sierra) (md : Meta) (f main : SFunc)
    (truth errors propagated : List Nat) : IO Unit := do
  let [_,child] := f.rets | throw (IO.userError "missing open result")
  let [_,parent] := main.rets | throw (IO.userError "missing caller result")
  let boolTag := [813480306,3301943960,3129481326,2959812592,2420049613,1538456759,1268401617,52989273]
  let bits := p.types.filter fun (_,d) => d.generic == "Enum" && Automatic.userId d == some boolTag
  let indices := fun id => (List.range p.stmts.size).filter fun i => selectorOne p md i == some id
  if truth.isEmpty then require bits.isEmpty "unexpected Boolean type"
  else
    let [(bit,_)] := bits | throw (IO.userError "missing Boolean type")
    require (child != bit && parent != bit && indices bit == truth) "Boolean selector misclassified"
  require (indices child == errors) "incorrect nominal error arm sites"
  unless propagated.isEmpty do
    require (child != parent && indices parent == propagated) "incorrect caller error propagation"

private def controls (p : V1.Sierra) (md : Meta) (c : V1.Casm) (cert : Cert)
    (f helper : SFunc) (args : List Value) : IO Nat := do
  let refuse := fun program f args label => do
    let .error why := AutomaticOutcome.evaluate program md f args
      | throw (IO.userError s!"accepted {label}")
    require (why.startsWith "OBL-AUTO-") why
  let checkHelper := fun program label => refuse program helper [[5]] label
  let change := fun (i : Nat) (s : SStmt) => {p with stmts := p.stmts.set! i s}
  let k := helper.entry
  for j in [:6] do
    checkHelper (change (k+j) (.ret [])) s!"missing helper statement {j}"
  let some (.invoke new _ [⟨_,[b]⟩]) := p.stmts[k]? | throw (IO.userError "allocation")
  let some (.invoke append [_,a] [⟨_,[v]⟩]) := p.stmts[k+1]? | throw (IO.userError "append")
  let some (.invoke marker _ _) := p.stmts[k+2]? | throw (IO.userError "marker")
  let some (.invoke pack [d,_] br) := p.stmts[k+3]? | throw (IO.userError "tuple")
  checkHelper (change k (.invoke new [] [⟨none,[a]⟩])) "shadowed live field"
  checkHelper (change (k+1) (.invoke append [a,b] [⟨none,[v]⟩])) "swapped append"
  checkHelper (change (k+1) (.invoke append [b,a] [⟨some (k+3),[v]⟩])) "bypassed marker"
  checkHelper (change (k+2) (.invoke marker [] [⟨none,[v]⟩])) "shadowed array"
  checkHelper (change (k+3) (.invoke pack [v,d] br)) "swapped tuple"
  let [(arg,field)] := helper.params | throw (IO.userError "field input")
  let [tuple] := helper.rets | throw (IO.userError "tuple result")
  let [rc,enum] := f.rets | throw (IO.userError "result")
  let some tupleDecl := p.types.lookup tuple | throw (IO.userError "tuple declaration")
  let some enumDecl := p.types.lookup enum | throw (IO.userError "enum declaration")
  let some [tag,array] := Automatic.members tupleDecl "Struct" | throw (IO.userError "tuple fields")
  let some [ok,_] := Automatic.members enumDecl "Enum" | throw (IO.userError "enum arms")
  for id in [tuple,enum,array] do
    require (Automatic.domain p id).isNone "payload became a parameter"
    refuse p {helper with params := [(arg,id)]} [[5]] "forbidden input"
    for op in [Impl.drop,.dup,.rename,.storeTemp] do
      let name := if op == .drop then "drop" else if op == .dup then "dup"
        else if op == .rename then "rename" else "store_temp"
      let decl : Decl := ⟨name,[.mkObj [("Type",.mkObj [("id",Lean.toJson id)])]]⟩
      if id != enum || op != .storeTemp then
        require (Automatic.ruleFor p decl op).isNone s!"permitted {name}"
  let fresh := p.types.foldl (fun n t => max n t.1) 0 + 1
  for id in [rc,field,tag,ok,array,tuple,enum] do
    let some decl := p.types.lookup id | throw (IO.userError "type")
    let some shape := p.sizes.lookup id | throw (IO.userError "unknown layout")
    checkHelper {p with types := (fresh,decl) :: p.types, sizes := (fresh,shape) :: p.sizes}
      "ambiguous declaration"
    let flags ← match Automatic.properties p id with
      | some [a,b,d,e] => pure [a,b,!d,e]
      | _ => throw (IO.userError "unknown type properties")
    let q := {p with declared := (id,flags) :: p.declared.filter (·.1 != id)}
    let .error why := AutomaticOutcome.check q c cert md | throw (IO.userError "accepted false flags")
    -- Signed casts and splits check the linear RC declaration during
    -- analysis, before the final program-wide flag pass.
    let early := if id != rc then none
      else if (f.params[1]?).any (fun arg => plainType p arg.2 "i8") then some (11,"downcast")
      else if (sourceAt p md 8).any (fun op => op.1 == .downcastNonnegative (2^64)) then some (8,"downcast")
      else if (f.params[1]?).any (fun arg => plainType p arg.2 "i128") then some (128,"bounded_int_constrain")
      else none
    if let some (i,op) := early then
      require (!Automatic.propertiesMatch q rc &&
        why == s!"OBL-AUTO-TYPE: statement {i}: no typing rule for {op} or its arguments") why
    else require (why.contains "inconsistent or unsupported properties") why
  for id in [tag,ok,tuple,enum] do
    let some decl := p.types.lookup id | throw (IO.userError "nominal type")
    let changed := {decl with args := .mkObj [("UserType", .mkObj [("id",.arr #[.num 0])])] :: decl.args.drop 1}
    checkHelper {p with types := (id,changed) :: p.types.filter (·.1 != id)} "forged nominal tag"
  let mut arms := 0
  let some main := p.funcs[1]? | throw (IO.userError "caller")
  for i in [f.entry:main.entry] do
    let some (.enumInit 1 _,_,_) := sourceAt p md i | continue
    -- Include branches never taken even on any legal input, such as a
    -- mathematically redundant division check or a provably small sum.
    for j in [:4] do
      refuse (change (i+j) (.ret [])) f args s!"altered error arm {i} + {j}"
    -- A selector of one may also denote Boolean true. Keep the mutation
    -- checks on every such selector but count only this function's error enum.
    let some id := selectorOne p md i | throw (IO.userError "invalid enum constructor")
    if id == enum then arms := arms + 1
  require (arms > 0) "missing wrapped error arm"
  if main.params.isEmpty then
    for j in [:3] do refuse (change (main.entry+1+j) (.ret [])) main [] "plain error wrap"
  else
    let some next := p.funcs[2]? | throw (IO.userError "missing wrapper")
    let bad := change (next.entry-1) (.ret [])
    refuse bad main [[0]] "incorrect tail forwarding"
  require (AutomaticOutcome.check p c {cert with complete := false} md).toOption.isNone "partial certificate"
  require (AutomaticOutcome.check p {c with bytecode := c.bytecode.set! 0 0} cert md).toOption.isNone
    "altered bytecode"
  return arms


-- Check the whole error continuation, even when the pinned caller succeeds.
-- Both signed profiles use the same concrete result for multiple calls.
private def nestedShape (p : V1.Sierra) (md : Meta) (f main : SFunc)
    (matchCount : Nat) (shared := false) (inputs : List Value := [[0]]) : IO Unit := do
  let [_,child] := f.rets | throw (IO.userError "missing child enum")
  let [_,parent] := main.rets | throw (IO.userError "missing parent enum")
  require ((child == parent) == shared) "wrong result identity"
  discard <| IO.ofExcept (AutomaticOutcome.evaluate p md main inputs)
  let refuse := fun program label => do
    let .error why := AutomaticOutcome.evaluate program md main inputs
      | throw (IO.userError s!"accepted {label}")
    require (why.startsWith "OBL-AUTO-" && !why.endsWith "outside semantic domain") why
  let change := fun (i : Nat) (s : SStmt) => {p with stmts := p.stmts.set! i s}
  let some first := p.funcs.find? (·.entry > main.entry) | throw (IO.userError "missing function after caller")
  for id in [child,parent] do
    let some d := p.types.lookup id | throw (IO.userError "missing declared result")
    let some [ok,_] := Automatic.members d "Enum" | throw (IO.userError "result fields")
    for n in [id,ok] do
      let some t := p.types.lookup n | throw (IO.userError "missing nominal result member")
      let some size := p.sizes.lookup n | throw (IO.userError "missing member width")
      let wrong := {t with args := .mkObj [("UserType", .mkObj [("id",.arr #[.num 42])])] :: t.args.drop 1}
      refuse {p with types := (n,wrong) :: p.types.filter (·.1 != n)} "wrong nested nominal type"
      refuse {p with sizes := (n,{size with size := size.size+1}) :: p.sizes.filter (·.1 != n)}
        "wrong nested result width"
  let mut checked := 0
  for i in [main.entry:first.entry] do
    let some (.invoke lf [x] [⟨none,[good]⟩,⟨some j,[bad]⟩]) := p.stmts[i]? | continue
    let some matchOp := p.libfuncs.lookup lf | throw (IO.userError "missing enum declaration")
    unless matchOp.args.mapM typeArg == some [child] do continue
    let some (.invoke callee args [⟨none,[r,_]⟩]) := p.stmts[i-1]? | throw (IO.userError "nested call")
    let mutator := fun a b => change i (.invoke lf [x] [⟨none,[a]⟩,⟨some j,[b]⟩])
    refuse (change (i-1) (.invoke callee args [⟨none,[x,r]⟩])) "swapped call results"
    refuse (change i (.invoke lf [r] [⟨none,[good]⟩,⟨some j,[bad]⟩])) "wrong matched variable"
    refuse (change i (.invoke lf [x] [⟨some j,[bad]⟩,⟨none,[good]⟩])) "swapped result arms"
    refuse (mutator r bad) "aliased success binding"
    refuse (mutator good r) "aliased error binding"
    refuse (change (i+1) (.ret [])) "missing success continuation"
    let wrong ← if shared then do
      let some (_,word) := f.params[1]? | throw (IO.userError "missing signed word")
      pure word
    else pure parent
    let forged := {matchOp with args := [.mkObj [("Type", .mkObj [("id",Lean.toJson wrong)])]]}
    refuse {p with libfuncs := (lf,forged) :: p.libfuncs.filter (·.1 != lf)} "wrong nominal enum"
    let mut reached := false
    for n in [j:first.entry] do
      if let some (.drop,_,_) := sourceAt p md n then
        let some (.invoke dropId [saved] br) := p.stmts[n]? | throw (IO.userError "saved value drop")
        let some (other,_) := p.libfuncs.find? (fun (id,d) => id != dropId && d.generic == "drop")
          | throw (IO.userError "alternate drop")
        refuse (change n (.invoke dropId [bad] br)) "dropped error payload"
        refuse (change n (.invoke dropId [r] br)) "dropped range pointer"
        refuse (change n (.invoke other [saved] br)) "wrong nominal saved value"
      refuse (change n (.ret [])) s!"altered nested error statement {n}"
      if let some (.ret _) := p.stmts[n]? then
        reached := true
        break
    require reached "unterminated failure path"
    checked := checked + 1
  require (checked == matchCount) "nested continuation count"

private def nestedControls (p : V1.Sierra) (md : Meta) (c : V1.Casm) (cert : Cert)
    (f main : SFunc) (matchCount original replacement advance : Nat) : IO Unit := do
  nestedShape p md f main matchCount
  -- Mutate an actual caller constant so the nested callee fails. The pure
  -- family must still preserve both pointers. The original CASM certificate
  -- must not attest the substituted operand.
  let mut changed := false
  let mut types := []
  for (id,d) in p.types do
    if let [ty,v] := d.args then
      if d.generic == "Const" && valueArg v == some (Int.ofNat original) then
        types := (id,{d with args := [ty,value replacement]}) :: types
        changed := true
        continue
    types := (id,d) :: types
  require changed "missing substituted caller constant"
  let q := {p with types := types.reverse}
  sample q md main [[0]] (.failure (some (Felt.ofNat' advance)) 0)
  require (AutomaticOutcome.check q c cert md).toOption.isNone "changed operand with old certificate"

private def variantControls (p : V1.Sierra) (md : Meta) (c : V1.Casm) (cert : Cert)
    (f main : SFunc) : IO Unit := do
  nestedShape p md f main 3 true
  selectors p md f main [] [29,82,90,96,101] []
  discard <| IO.ofExcept (V1.Area.inspect p md)
  -- Every instruction on every arm and in both called helpers matters.
  for i in List.range 41 ++ List.range' 105 4 ++ List.range' 113 6 do
    let changed := {p with stmts := p.stmts.set! i (.ret [])}
    require (!(V1.Area.inspect changed md).isOk) s!"area proof skipped statement {i}"
  -- These are type-correct substitutions. They preserve the ABI and still
  -- invalidate the independent function specification.
  for (i,j) in ([(35,41),(28,89)] : List (Nat × Nat)) do
    let some (.invoke _ args br) := p.stmts[i]? | throw (IO.userError "area substitution site")
    let some (.invoke lf _ _) := p.stmts[j]? | throw (IO.userError "area substitute operation")
    let changed := {p with stmts := p.stmts.set! i (.invoke lf args br)}
    require (AutomaticOutcome.entryValid changed md f && !(V1.Area.inspect changed md).isOk &&
      !(AutomaticOutcome.check changed c cert md).isOk) "accepted substituted area constant or panic"
    if i == 35 then sample changed md f [[11],[1,0,0]] (.success [[11],[0,0,7]])
  let some v := Automatic.variantLayout p | throw (IO.userError "undeclared Shape")
  let some word := Automatic.uniqueType p "u32" typeArg [] | throw (IO.userError "u32")
  require (Automatic.domain p v.id == some v.ty && !v.ty.flat &&
    f.params.map Prod.snd == main.params.map Prod.snd ++ [v.id]) "erased nominal domain"
  let some (.invoke matchId args [a,b,d]) := p.stmts[f.entry]? | throw (IO.userError "three branches")
  let some dispatch := p.libfuncs.lookup matchId | throw (IO.userError "match declaration")
  let some (op,_,_) := sourceAt p md f.entry | throw (IO.userError "match operation")
  let some r := Automatic.ruleFor p dispatch op | throw (IO.userError "match rule")
  let expected := [[scalar (.word 32)], [.mk (some v.pair) [.word 32,.word 32]], [.mk (some v.unit) []]]
  require (r.inputs == [v.ty] && r.outputs == expected) "erased match payload"
  for bad in [Impl.enumMatchN 3 [1,2,0] [], .enumMatchN 2 [2,1,0] [],
      .enumV2 false [2,1,0] #[], .enumV2 true [1,2,0] #[], .enumMatch 2 1 2] do
    require (Automatic.ruleFor p dispatch bad).isNone "invalid dispatch mode or variant widths"
  for br in [[a,d,b],[b,a,d],[d,b,a],[a,b],[a,b,d,d]] do
    let q := {p with stmts := p.stmts.set! f.entry (.invoke matchId args br)}
    require (!AutomaticOutcome.entryValid q md f) "reordered or missing match arm"
  for (i,index,k,pad) in ([(42,0,5,1),(51,1,3,0),(62,2,1,2)] : List (Nat × Nat × Int × Nat)) do
    let some (.invoke lf _ _) := p.stmts[i]? | throw (IO.userError "missing variant constructor")
    let some decl := p.libfuncs.lookup lf | throw (IO.userError "missing constructor specialization")
    let [t,idx] := decl.args | throw (IO.userError "constructor arity")
    let init := Impl.enumInit k pad
    let some rule := Automatic.ruleFor p decl init | throw (IO.userError "constructor rule")
    require (typeArg t == some v.id && valueArg idx == some index &&
      rule.inputs == expected[index]! && rule.outputs == [[v.ty]]) "wrong declaration index"
    for bad in [Impl.enumInit k (pad+1), .enumInit (k+1) pad, .enumInit index pad] do
      require (Automatic.ruleFor p decl bad).isNone "wrong selector or padding"
    let forged := {decl with args := [t,value ((index+1)%3)]}
    require (Automatic.ruleFor p forged init).isNone "wrong declaration index accepted"
  -- The type-driven gate, on one input. It evaluates only a program that it accepts.
  let typed := fun q => (AutomaticOutcome.evaluate q md f [[11],[1,0,0]]).isOk
  require (typed p) "type-driven gate refused the enum"
  let fresh := p.types.foldl (fun n t => max n t.1) 0 + 1
  for id in [v.id,v.pair,v.unit,word] do
    let some decl := p.types.lookup id | throw (IO.userError "missing nominal member")
    let some width := p.sizes.lookup id | throw (IO.userError "missing width")
    let wrong := {decl with args := .mkObj [("UserType", .mkObj [("id",.arr #[.num 42])])] :: decl.args.drop 1}
    let variants := [{p with types := (id,wrong) :: p.types.filter (·.1 != id)},
      {p with types := (fresh,decl) :: p.types, sizes := (fresh,width) :: p.sizes},
      {p with sizes := (id,{width with size := width.size+1}) :: p.sizes.filter (·.1 != id)},
      {p with declared := (id,[true,false,true,id == v.unit]) :: p.declared.filter (·.1 != id)},
      {p with declared := p.declared.filter (·.1 != id)}]
    for (q,k) in variants.zipIdx do
      -- The gate for named programs accepts none of these.
      require ((Automatic.variantLayout q).isNone && !AutomaticOutcome.entryValid q md f)
        "changed nominal payload, alias, width or permission"
      require (!typed q) "type-driven gate accepted a changed declaration"
      -- An identifier that is no hash of a name leaves the declaration readable, but the gate refuses it.
      unless id == v.id && k == 0 do
        require ((Automatic.domain q v.id).isNone && (Automatic.ruleFor q dispatch op).isNone)
          "changed payload, alias, width or permission"
  -- Members in another order, of another width or kind, and no members are another type.
  let some whole := p.types.lookup v.id | throw (IO.userError "missing enum")
  -- Under another name, with the identifier of that name, it is the same type and the program is accepted.
  let label := "another::Form"
  let tag := Json.mkObj [("UserType",.mkObj [("id",Lean.toJson (Keccak.userId label)),("debug_name",.str label)])]
  let renamed := {p with types := (v.id,{whole with args := tag :: whole.args.drop 1}) :: p.types.filter (·.1 != v.id)}
  require ((Automatic.variantLayout renamed).isNone && Automatic.domain renamed v.id == some v.ty && typed renamed &&
    (Automatic.ruleFor renamed dispatch op).any fun r => r.inputs == [v.ty] && r.outputs == expected)
    "a renamed enum has another type"
  let member := fun (n : Nat) => Json.mkObj [("Type",.mkObj [("id",Lean.toJson n)])]
  let some name := whole.args.head? | throw (IO.userError "missing enum name")
  for ids in [[v.pair,word,v.unit],[word,v.unit,v.pair],[word,v.pair],[word,v.pair,v.unit,v.unit],
      [word,word,v.unit],[word,v.pair,v.pair],[]] do
    let q := {p with types := (v.id,{whole with args := name :: ids.map member}) :: p.types.filter (·.1 != v.id)}
    require ((Automatic.variantAt q v.id).isNone && !typed q) "changed members"
  -- Force the first call, second call, and first addition to fail in turn.
  -- The latter two paths must dispose of exactly the saved values.
  for (original,replacement,advance) in [(7,65536,1),(3,2^32-1,2),(5,(2^32-1)/3,3)] do
    let q := {p with types := p.types.map fun (id,decl) =>
      match decl.generic, decl.args with
      | "Const", [t,x] => if typeArg t == some word && valueArg x == some original then
          (id,{decl with args := [t,value replacement]}) else (id,decl)
      | _, _ => (id,decl)}
    sample q md main [[0]] (.failure (some (Felt.ofNat' advance)) 0)
    require (AutomaticOutcome.check q c cert md).toOption.isNone "unchanged certificate for new caller"

private def signedValue (k : Int) : Json :=
  let n := k.natAbs
  let limbs := (List.range 8).map fun i => n / 2^(32*i) % 2^32
  let digits := (limbs.reverse.dropWhile (· == 0)).reverse
  Json.mkObj [("Value",.arr #[Lean.toJson k.sign,Lean.toJson digits])]

private def changeSigned (p : V1.Sierra) (id : Nat) (old newValue : Int) : V1.Sierra :=
  {p with types := p.types.map fun (n,t) => (n, match t.args with
    | [a,b] => if t.generic == "Const" && typeArg a == some id && valueArg b == some old
        then {t with args := [a,signedValue newValue]} else t
    | _ => t)}

private def signedRule (p : V1.Sierra) (md : Meta) (i : Nat) (op : Impl) : IO (Rule op.sem) := do
  let some (.invoke lf _ _) := p.stmts[i]? | throw (IO.userError "missing signed statement")
  let some decl := p.libfuncs.lookup lf | throw (IO.userError "missing signed declaration")
  let some (actual,_,_) := sourceAt p md i | throw (IO.userError "missing signed relation")
  require (actual == op) s!"unexpected signed relation at {i}"
  let some rule := Automatic.ruleFor p decl op | throw (IO.userError s!"missing signed rule at {i}")
  let refuse := fun q d reason =>
    require (Automatic.ruleFor q d op).isNone s!"accepted {reason} at {i}"
  refuse p {decl with args := decl.args ++ decl.args} "surplus arguments"
  refuse p {decl with args := decl.args.drop 1} "missing argument"
  refuse p {decl with generic := "rename"} "wrong operation"
  if decl.args != decl.args.reverse then
    let other := {decl with args := decl.args.reverse}
    -- A commuted sum or product is another valid declaration. It must swap its operand types too.
    if ["bounded_int_add","bounded_int_mul"].contains decl.generic then
      require ((Automatic.ruleFor p other op).all fun r =>
        r.inputs == rule.inputs.reverse && r.inputs != rule.inputs && r.outputs == rule.outputs)
        s!"commuted operands at {i}"
    else refuse p other "reversed arguments"
  let types := rule.inputs ++ rule.outputs.flatten
  let members := p.types.filter fun (id,_) => (Automatic.domain p id).any types.contains ||
    decl.args.any (fun a => typeArg a == some id)
  let fresh := p.types.foldl (fun n t => max n t.1) 0 + 1
  for (id,t) in members do
    let some size := p.sizes.lookup id | throw (IO.userError "missing interval width")
    let some [a,b,c,d] := Automatic.properties p id | throw (IO.userError "missing interval permissions")
    refuse {p with types := p.types.filter (·.1 != id)} decl "missing declared domain"
    refuse {p with types := (fresh,t) :: p.types,sizes := (fresh,size) :: p.sizes} decl "ambiguous domain"
    refuse {p with sizes := (id,{size with size := 2}) :: p.sizes.filter (·.1 != id)} decl "wrong width"
    for flags in [[a,!b,c,d],[a,b,!c,d]] do
      refuse {p with declared := (id,flags) :: p.declared.filter (·.1 != id)} decl "wrong permissions"
    if t.generic == "BoundedInt" then
      let some [lo,hi] := t.args.mapM valueArg | throw (IO.userError "interval endpoints")
      for bounds in [[lo-1,hi],[lo,hi+1]] do
        let bad := {t with args := bounds.map signedValue}
        let q := {p with types := (id,bad) :: p.types.filter (·.1 != id)}
        -- The result of these can still fit, as for [-127, 127] * [-1, 0],
        -- or a cast to a type with a lower minimum. The rule must
        -- then demand exactly the changed operand types, never the original signature.
        if ["bounded_int_add","bounded_int_sub","bounded_int_mul","upcast","downcast"].contains decl.generic then
          if let some r := Automatic.ruleFor q decl op then
            let cast := ["upcast","downcast"].contains decl.generic
            let args := if cast then decl.args.take 1 else decl.args
            let ins := if decl.generic == "downcast" then r.inputs.drop 1 else r.inputs
            let now := args.mapM fun a => typeArg a >>= Automatic.domain q
            require (now == some ins && (r.inputs, r.outputs) != (rule.inputs, rule.outputs))
              s!"stale operand domain at {i}"
        else refuse q decl "wider interval"
  return rule

private def signedByteRules (p : V1.Sierra) (md : Meta) : IO Unit := do
  let start := Felt.ofNat' (PRIME-1)
  let narrow ← signedRule p md 11 (.downcastBoth (-128) 128)
  let trim ← signedRule p md 26 (.trim (-128))
  let split ← signedRule p md 39 (.constrainInt 0)
  let minus := Felt.ofInt (-1)
  for n in [:65536] do
    let k := (n : Int)-32768
    let x := Felt.ofInt k
    let expected := if -128 ≤ k && k < 128 then (0,[[1],[x]]) else (1,[[0]])
    require (narrow.eval [[start],[x]] == expected) "wrong signed narrowing or pointer"
  for n in [:256] do
    let k := (n : Int)-128
    let x := Felt.ofInt k
    require (trim.eval [[x]] == if k == -128 then (0,[]) else (1,[[x]])) "incorrect endpoint rejection"
    require (split.eval [[start],[x]] == (if k < 0 then 0 else 1,[[0],[x]])) "incorrect split at zero"
  for (i,lo,hi) in ([(36,-127,127),(42,-128,-1),(48,0,128),(50,0,126)] : List (Nat × Int × Int)) do
    let mul ← signedRule p md i (.feltBinOp .mul)
    for n in [:(hi-lo+1).toNat] do
      let k := lo+n
      let args := [[Felt.ofInt k],[minus]]
      require (decide (Typed mul.inputs args) && mul.eval args == (0,[[Felt.ofInt (-k)]]))
        "incorrect signed magnitude"
    for k in [lo-1,hi+1] do
      require (!decide (Typed mul.inputs [[Felt.ofInt k],[minus]])) "bad negation input"
    for y in [0,1,Felt.ofInt (-2)] do
      require (!decide (Typed mul.inputs [[Felt.ofInt lo],[y]])) "multiplier other than minus one"
  for (i,lo,hi) in ([(37,-127,127),(49,-128,0),(51,-126,0),(63,0,127),(64,0,126)] :
      List (Nat × Int × Int)) do
    let cast ← signedRule p md i .passthrough
    for k in [lo,hi,0] do
      let args := [[Felt.ofInt k]]
      require (decide (Typed cast.inputs args) && cast.eval args == (0,args)) "changed sign or residue"
    for k in [lo-1,hi+1] do
      require (!decide (Typed cast.inputs [[Felt.ofInt k]])) "bad signed upcast domain"
  for (i,lo,hi) in ([(46,1,128),(62,0,127)] : List (Nat × Nat × Nat)) do
    let div ← signedRule p md i (.boundedDiv (hi+1) 128)
    require (div.inputs[2]? == some (scalar divisor8)) "incorrect signed divisor domain"
    for n in [lo:hi+1] do
      for d in [1:128] do
        let args := [[start],[Felt.ofNat' n],[Felt.ofNat' d]]
        require (decide (Typed div.inputs args) &&
          div.eval args == (0,[[2],[Felt.ofNat' (n/d)],[Felt.ofNat' (n%d)]])) "bad byte divmod"
    for d in [0,128,PRIME-1] do
      require (!decide (Typed div.inputs [[0],[1],[Felt.ofNat' d]])) "out-of-range divisor"
    for n in [hi+1,if lo == 1 then 0 else PRIME-1] do
      require (!decide (Typed div.inputs [[0],[Felt.ofNat' n],[1]])) "out-of-range dividend"
  for (i,wrong) in ([(11,.downcastBoth (-127) 128),(11,.downcastBoth (-128) 129),
      (26,.trim 127),(39,.constrainInt 1),(46,.boundedDiv 128 128),(46,.boundedDiv 129 129),
      (62,.boundedDiv 129 128),(62,.boundedDiv 128 127)] : List (Nat × Impl)) do
    let some (.invoke lf _ _) := p.stmts[i]? | throw (IO.userError "missing signed operation")
    let some d := p.libfuncs.lookup lf | throw (IO.userError "missing declaration")
    require (Automatic.ruleFor p d wrong).isNone "accepted wrong signed semantic index"

private def signedByteControls (p : V1.Sierra) (md : Meta) (c : V1.Casm) (cert : Cert)
    (f main : SFunc) : IO Unit := do
  let ⟨(entry,_),_,_⟩ ← IO.ofExcept (V1.SignedMix.check p c cert md)
  require (entry.id == f.id && entry.entry == f.entry) "signed numerical entry"
  let refuse := fun program reason =>
    require (V1.SignedMix.inspect program md).toOption.isNone s!"numerical proof accepted {reason}"
  -- Exercise all 85 body statements, the four selected failure helpers,
  -- and the six shared allocation instructions, including the dead branch.
  for i in (List.range 85 ++ List.range' 135 16 ++ List.range' 159 6) do
    refuse {p with stmts := p.stmts.set! i (.ret [])} s!"omitted instruction {i}"
  for i in ([0,5,11,26,39] : List Nat) do
    let some (.invoke lf args brs) := p.stmts[i]? | throw (IO.userError "signed branch")
    refuse {p with stmts := p.stmts.set! i (.invoke lf args brs.reverse)} s!"reversed branches at {i}"
  for i in ([0,5,9,36,46,62] : List Nat) do
    let some (.invoke lf args brs) := p.stmts[i]? | throw (IO.userError "signed operands")
    refuse {p with stmts := p.stmts.set! i (.invoke lf args.reverse brs)} s!"operand order at {i}"
  for (i,j) in ([(19,28),(28,73),(73,80),(80,19)] : List (Nat × Nat)) do
    let some (.invoke _ args brs) := p.stmts[i]? | throw (IO.userError "signed call")
    let some (.invoke other _ _) := p.stmts[j]? | throw (IO.userError "other signed call")
    let changed := {p with stmts := p.stmts.set! i (.invoke other args brs)}
    require (AutomaticOutcome.entryValid changed md f) "replacement helper is not well typed"
    refuse changed s!"wrong helper at {i}"
  signedByteRules p md
  selectors p md f main [] [20,29,74,81,113,120,126,131] []
  nestedShape p md f main 2 true
  for i in ([113,120] : List Nat) do
    for j in [:4] do
      let changed := {p with stmts := p.stmts.set! (i+j) (.ret [])}
      require (!AutomaticOutcome.entryValid changed md main) "omitted caller arithmetic panic arm"
  let some word := Automatic.uniqueType p "i8" typeArg [] | throw (IO.userError "signed byte type")
  let some den := Automatic.uniqueType p "BoundedInt" valueArg [0,127] | throw (IO.userError "divisor")
  let some one := Automatic.uniqueType p "BoundedInt" valueArg [-1,-1] | throw (IO.userError "minus one")
  let raw := changeSigned p
  for (id,old,n) in [(den,2,3),(word,0,1),(word,2,3)] do
    let changed := raw id old n
    require (AutomaticOutcome.entryValid changed md f) "replacement constant is not well typed"
    refuse changed s!"well-typed constant change from {old} to {n}"
  let some fld := Automatic.uniqueType p "felt252" typeArg [] | throw (IO.userError "field type")
  for fault in ([.multiplication,.negation,.underflow,.overflow] : List Refine.TypedFlow.SignedMix.Fault) do
    refuse (raw fld fault.code (fault.code+1)) s!"wrong panic code at {fault.entry}"
  for (id,old,bad) in [(den,2,0),(den,2,128),(den,2,(PRIME : Int)+2),
      (word,-40,-129),(word,-40,(PRIME : Int)-40),(word,15,128),(one,-1,1),(one,-1,(PRIME : Int)-1)] do
    require (!AutomaticOutcome.entryValid (raw id old bad) md main) "noncanonical operand or zero divisor"
  -- Force both nested propagations, the minimum, the rejected cast and
  -- the final addition overflow. No mutated input may reuse the old receipt.
  for (old,n,cost) in ([(-40,-106,1),(-40,-105,3),(-40,104,4),(15,119,8),(15,72,11),(15,50,13)] :
      List (Int × Int × Nat)) do
    let q := raw word old n
    sample q md main [[0]] (.failure (some (Felt.ofNat' cost)) 0)
    require (AutomaticOutcome.check q c cert md).toOption.isNone "changed signed operand with old certificate"

private def optionPointControls (p : V1.Sierra) (md : Meta) (c : V1.Casm) (cert : Cert)
    (f main : SFunc) : IO Unit := do
  let ⟨(entry,_),_,_⟩ ← IO.ofExcept (V1.Manhattan.check p c cert md)
  require (entry.id == f.id && entry.entry == f.entry) "incorrect distance entry"
  let refuse := fun program reason =>
    require (V1.Manhattan.inspect program md).toOption.isNone s!"distance law accepted {reason}"
  for i in (List.range 98 ++ List.range' 157 14) do
    refuse {p with stmts := p.stmts.set! i (.ret [])} s!"omitted instruction {i}"
  for i in ([5,8,20,31,37,40,51,65,69] : List Nat) do
    let some (.invoke lf args brs) := p.stmts[i]? | throw (IO.userError "point branch")
    refuse {p with stmts := p.stmts.set! i (.invoke lf args brs.reverse)} s!"reversed branches at {i}"
  for i in ([12,17,25,44,48,87] : List Nat) do
    let some (.invoke lf _ _) := p.stmts[i]? | throw (IO.userError "point jump")
    refuse {p with stmts := p.stmts.set! i (.invoke lf [] [⟨none,[]⟩])} s!"fallthrough jump {i}"
  let some (.invoke unpack vars _) := p.stmts[(0 : Nat)]? | throw (IO.userError "point unpack")
  let swapped := {p with stmts := p.stmts.set! 0 (.invoke unpack vars [⟨none,[3,2]⟩])}
  require (AutomaticOutcome.entryValid swapped md f) "swapped coordinates are not well typed"
  refuse swapped "changed panic order for two signed fields of identical type"
  let some (.invoke _ args brs) := p.stmts[(55 : Nat)]? | throw (IO.userError "negation panic")
  let some (.invoke wrong _ _) := p.stmts[(79 : Nat)]? | throw (IO.userError "addition panic")
  let changed := {p with stmts := p.stmts.set! 55 (.invoke wrong args brs)}
  require (AutomaticOutcome.entryValid changed md f) "replacement panic is not well typed"
  refuse changed "addition panic on negation"
  let limit : Int := 2^63
  let start := Felt.ofNat' (PRIME-1)
  for (x,y) in [(-limit,-limit),(-limit,0),(0,-limit),(1-limit,limit-1),(0,0)] do
    sample p md f [[start],[Felt.ofInt x,Felt.ofInt y]] (Refine.TypedFlow.Manhattan.result start x y)
  let cast ← signedRule p md 8 (.downcastNonnegative (2^64))
  let trim ← signedRule p md 20 (.trim (-limit))
  let mul ← signedRule p md 28 (.feltBinOp .mul)
  let up ← signedRule p md 29 .passthrough
  for k in [-limit,1-limit,-1,0,1,limit-1] do
    let x := Felt.ofInt k
    let result := if k < 0 then (1,[[0]]) else (0,[[0],[x]])
    require (decide (Typed cast.inputs [[start],[x]]) && cast.eval [[start],[x]] == result)
      "incorrect signed-to-unsigned branch or pointer"
    require (trim.eval [[x]] == if k == -limit then (0,[]) else (1,[[x]])) "wrong i64 endpoint"
    let product := [[x],[Felt.ofInt (-1)]]
    if k == -limit then
      require (!decide (Typed mul.inputs product) && !decide (Typed up.inputs [[x]]))
        "minimum signed value survived trim"
    else
      let y := Felt.ofInt (-k)
      require (decide (Typed mul.inputs product) && mul.eval product == (0,[[y]]) &&
        decide (Typed up.inputs [[y]]) && up.eval [[y]] == (0,[[y]])) "incorrect signed negation"
  for k in [-limit-1,limit,2^64-1] do
    require (!decide (Typed cast.inputs [[start],[Felt.ofInt k]])) "invalid signed-to-unsigned input"
  let some (.invoke lf _ _) := p.stmts[(8 : Nat)]? | throw (IO.userError "missing signed cast")
  let some castDecl := p.libfuncs.lookup lf | throw (IO.userError "missing cast declaration")
  for wrong in [Impl.downcastNonnegative (2^63), .downcastNonnegative (2^64+1),
      .downcastBoth 0 (2^64), .downcast (2^64) (2^64)] do
    require (Automatic.ruleFor p castDecl wrong).isNone "incorrect signed-to-unsigned relation"
  let some signed := Automatic.uniqueType p "i64" typeArg [] | throw (IO.userError "i64")
  let some word := Automatic.uniqueType p "u64" typeArg [] | throw (IO.userError "u64")
  let some (_,point) := f.params[1]? | throw (IO.userError "point")
  let some opt := selectorOne p md 93 | throw (IO.userError "missing empty option")
  let some d := p.types.lookup opt | throw (IO.userError "option declaration")
  let some [payload,unit] := Automatic.members d "Enum" | throw (IO.userError "option members")
  let indices := (List.range p.stmts.size).filter fun i => selectorOne p md i == some opt
  require (indices == [93] && payload == word && !f.rets.contains opt && !main.rets.contains opt)
    "Option::None counted as panic"
  selectors p md f main [] [56,80] [142,148,153]
  nestedShape p md f main 2
  for id in [point,opt,unit] do
    let some decl := p.types.lookup id | throw (IO.userError "nominal option member")
    let tag := Json.mkObj [("UserType",Json.mkObj [("id",.arr #[.num 1])])]
    let bad := {decl with args := tag :: decl.args.drop 1}
    let q := {p with types := (id,bad) :: p.types.filter (·.1 != id)}
    require (!AutomaticOutcome.entryValid q md main) "forged nominal option member"
  for flags in [[true,false,true,false],[true,true,false,false]] do
    let q := {p with declared := (word,flags) :: p.declared.filter (·.1 != word)}
    require (!AutomaticOutcome.entryValid q md main) "invalid saved word permissions"
  for i in ([107,124,139,140,141,142,143,144,145] : List Nat) do
    let q := {p with stmts := p.stmts.set! i (.ret [])}
    require (!AutomaticOutcome.entryValid q md main) "omitted option dispatch or caller overflow"
  -- Changing the comparison operand makes each otherwise unreachable
  -- failed downcast return None, a successful result with a zero pad.
  let altered := fun k => changeSigned p signed 0 k
  for (k,x,y,cost) in ([(-2,-1,0,2),(2,1,0,2),(-2,3,-1,4),(2,3,1,4)] :
      List (Int × Int × Int × Nat)) do
    let q := altered k
    refuse q "nonzero comparison admitting None"
    sample q md f [[0],[Felt.ofInt x,Felt.ofInt y]] (.success [[Felt.ofNat' cost],[0,1,0]])
    require (AutomaticOutcome.check q c cert md).toOption.isNone "changed comparison with old receipt"
  for (k,cost,value) in ([(-20,7,0),(-5,10,42)] : List (Int × Felt × Felt)) do
    let q := altered k
    sample q md main [[0]] (.success [[cost],[0,0,value]])
    require (AutomaticOutcome.check q c cert md).toOption.isNone "zero fallback with stale receipt"
  for (old,cost) in ([(-17,1),(25,3),(3,6),(-4,8)] : List (Int × Nat)) do
    let q := changeSigned p signed old (-limit)
    sample q md main [[0]] (.failure (some (Felt.ofNat' cost)) 0)
    require (AutomaticOutcome.check q c cert md).toOption.isNone "changed point with old receipt"
  let large := changeSigned (changeSigned p signed (-17) (limit-1)) signed 25 (2-limit)
  sample large md main [[0]] (.failure (some 11) 0)
  require (AutomaticOutcome.check large c cert md).toOption.isNone "overflow with stale receipt"
  for bad in [-limit-1,limit,(PRIME : Int)-17] do
    require (!AutomaticOutcome.entryValid (changeSigned p signed (-17) bad) md main) "noncanonical point"

private def signedProductRules (p : V1.Sierra) (md : Meta) : IO Unit := do
  let bound : Nat := 2^127
  let limit : Int := bound
  let start := Felt.ofNat' (PRIME-1)
  let split ← signedRule p md 128 (.constrainInt 0)
  let negative ← signedRule p md 131 (.feltBinOp .mul)
  let positiveCast ← signedRule p md 168 (.downcast (2^128) bound)
  let positive ← signedRule p md 170 .passthrough
  let negativeCast ← signedRule p md 181 (.downcast (2^128) (bound+1))
  let negate ← signedRule p md 184 (.feltBinOp .mul)
  let restore ← signedRule p md 185 .passthrough
  let minus := Felt.ofInt (-1)
  for k in [-limit,1-limit,-1,0,1,limit-1] do
    let x := Felt.ofInt k
    require (decide (Typed split.inputs [[start],[x]]) &&
      split.eval [[start],[x]] == (if k < 0 then 0 else 1,[[0],[x]])) "signed product split"
    if k < 0 then
      require (decide (Typed negative.inputs [[x],[minus]]) &&
        negative.eval [[x],[minus]] == (0,[[Felt.ofInt (-k)]])) "lost minimum magnitude"
    else require (!decide (Typed negative.inputs [[x],[minus]])) "positive input to negative branch"
  for k in [0,1,bound-1,bound,bound+1,2*bound-1] do
    let x := Felt.ofNat' k
    let y := Felt.ofInt (-(k : Int))
    let good := (0,[[0],[x]])
    let bad := (1,[[0]])
    let args := [[start],[x]]
    require (positiveCast.eval args == (if k < bound then good else bad) &&
      negativeCast.eval args == (if k ≤ bound then good else bad)) "incorrect magnitude threshold"
    require (decide (Typed positive.inputs [[x]]) == (k < bound) &&
      decide (Typed negate.inputs [[x],[minus]]) == (k ≤ bound) &&
      decide (Typed restore.inputs [[y]]) == (k ≤ bound)) "wrong signed result domains"
    if k < bound then require (positive.eval [[x]] == (0,[[x]])) "positive value changed"
    if k ≤ bound then
      require (negate.eval [[x],[minus]] == (0,[[y]]) &&
        restore.eval [[y]] == (0,[[y]])) "wrong negated magnitude"
  for (i,bad) in ([(128,.constrainInt 1),(168,.downcast (2^128) (bound+1)),
      (181,.downcast (2^128) bound),(168,.downcast (2^127) bound)] : List (Nat × Impl)) do
    let some (.invoke lf _ _) := p.stmts[i]? | throw (IO.userError "missing signed operation")
    let some d := p.libfuncs.lookup lf | throw (IO.userError "unknown signed operation")
    require (Automatic.ruleFor p d bad).isNone "incorrect product cast or split relation"

private def signedProductControls (p : V1.Sierra) (md : Meta) (c : V1.Casm) (cert : Cert)
    (f main mul : SFunc) : IO Unit := do
  signedProductRules p md
  let some word := Automatic.uniqueType p "i128" typeArg [] | throw (IO.userError "i128")
  let some id := Automatic.productToken p | throw (IO.userError "signed product guarantee")
  let [rc,result] := mul.rets | throw (IO.userError "signed product returns")
  require (mul.params.map Prod.snd == [rc,word,word] && f.params.map Prod.snd == [rc,word] &&
    main.params.map Prod.snd == [rc] && f.rets == [rc,result] && main.rets == [rc,result])
    "wrong signed product or polynomial signature"
  let k : Nat := 2^128
  let m : Int := 2^127
  let producer := produceProduct id
  let verify := consumeProduct id
  let start := Felt.ofNat' (PRIME-1)
  let ⟨run,_⟩ ← IO.ofExcept (AutomaticOutcome.prepare p md mul)
  let points := [-m,1-m,-m/2,-(2^64),-3,-2,-1,0,1,2,3,2^64-1,2^64,m/2,m-1]
  for a in points do
    for b in points do
      let z := a*b
      let actual ← IO.ofExcept (run [[start],[Felt.ofInt a],[Felt.ofInt b]])
      require (decide (actual = signedProductAnswer start z)) "signed product overflow, sign or RC"
      let x := Felt.ofNat' a.natAbs
      let y := Felt.ofNat' b.natAbs
      let hi := Felt.ofNat' (z.natAbs / k)
      let lo := Felt.ofNat' (z.natAbs % k)
      let token := [x,y,hi,lo]
      require (producer.eval [[x],[y]] == (0,[[hi],[lo],token]) &&
        decide (Typed verify.inputs [[start],token]) && verify.eval [[start],token] == (0,[[8]]))
        "signed product evidence or verifier advance"
      for i in [2,3] do
        let forged := token.set i (token[i]! + 1)
        require (!decide (Typed verify.inputs [[start],forged])) "wrong high or low token limb"
  for n in [-m-1,m] do
    for i in ([1,2] : List Nat) do
      let .error why := run ([[0],[0],[0]].set i [Felt.ofInt n])
        | throw (IO.userError "invalid signed multiplicand")
      require (why.endsWith "outside semantic domain") why
  let change := fun (i : Nat) (s : SStmt) => {p with stmts := p.stmts.set! i s}
  let reject := fun q reason => do
    require (!AutomaticOutcome.entryValid q md mul) s!"accepted {reason}"
    require (AutomaticOutcome.check q c cert md).toOption.isNone s!"receipt accepted {reason}"
  let some (.invoke prod xs [⟨none,[hi,lo,w]⟩]) := p.stmts[(161 : Nat)]?
    | throw (IO.userError "missing product")
  let some (.invoke consumer [ptr,t] [⟨none,[next]⟩]) := p.stmts[(162 : Nat)]?
    | throw (IO.userError "missing verifier")
  require (w == t && pairedAt p md 161 && Automatic.properties p id == some [true,false,false,false] &&
    (Automatic.domain p id).isNone && (Automatic.resultDomain p id).isNone) "escaping multiplication token"
  for q in [change 161 (.invoke prod xs [⟨none,[hi,lo]⟩]),
      change 161 (.invoke prod xs [⟨none,[hi,t,lo]⟩]),change 162 (.ret []),
      change 162 (.invoke consumer [t,ptr] [⟨none,[next]⟩]),
      change 162 (.invoke consumer [ptr,lo] [⟨none,[next]⟩])] do
    require (!pairedAt q md 161) "detached signed product verifier"
    reject q "missing or misrouted guarantee"
  reject (change 163 (.invoke consumer [next,t] [⟨none,[next]⟩])) "reused guarantee"
  reject (change 161 (.invoke prod xs [⟨none,[hi,hi,t]⟩])) "aliased product limbs"
  let swapped := change 161 (.invoke prod xs [⟨none,[lo,hi,t]⟩])
  require (AutomaticOutcome.check swapped c cert md).toOption.isNone "stale receipt after swapping product limbs"
  for flags in [[true,true,false,false],[true,false,true,false]] do
    reject {p with declared := (id,flags) :: p.declared.filter (·.1 != id)} "copyable or droppable token"
  let some size := p.sizes.lookup id | throw (IO.userError "missing token shape")
  reject {p with sizes := (id,{size with size := 3}) :: p.sizes.filter (·.1 != id)} "short token"
  for i in [194:204] do reject (change i (.ret [])) "omitted high-word panic path"
  for i in [103:117] do
    require (!AutomaticOutcome.entryValid (change i (.ret [])) md main) "omitted subtraction failure"
  -- Force the third nested multiplication and each signed arithmetic failure
  -- independently. Check both pointer propagation and receipt invalidation.
  let replace := fun q => changeSigned q word
  let stale := fun q =>
    require (AutomaticOutcome.check q c cert md).toOption.isNone "mutated polynomial with old certificate"
  for (old,v,x,cost) in ([(17,m-1,2,36),(17,m-1,3,35),(17,-m,1,37),
      (5,m-1,6,38),(5,-m,1,38)] : List (Int × Int × Int × Nat)) do
    let q := replace p old v
    sample q md f [[0],[Felt.ofInt x]] (.failure (some (Felt.ofNat' cost)) 0)
    stale q
  let under := replace (replace p 3 (-2)) 17 (m-1)
  sample under md f [[0],[1]] (.failure (some 37) 0)
  stale under
  let first : Int := -1234567890123
  let second : Int := 987654321
  for (old,cost) in ([(first,11),(second,49)] : List (Int × Nat)) do
    let q := replace p old (m-1)
    sample q md main [[0]] (.failure (some (Felt.ofNat' cost)) 0)
    stale q
  let linear := replace (replace (replace p 3 0) 17 (m-1)) 5 0
  for sign in ([-1,1] : List Int) do
    let q := replace (replace linear first sign) second (-sign)
    sample q md main [[0]] (.failure (some 77) 0)
    stale q
  for bad in [(PRIME : Int)+first,m,-m-1] do
    require (!AutomaticOutcome.entryValid (replace p first bad) md main) "noncanonical polynomial operand"

private def divisionControls (p : V1.Sierra) (md : Meta) (c : V1.Casm) (cert : Cert)
    (f mul : SFunc) (args : List Value) : IO Unit := do
  let some pair := Automatic.pairId p | throw (IO.userError "u256")
  let some divisor := Automatic.uniqueType p "NonZero" typeArg [pair] 2 | throw (IO.userError "divisor")
  let some id := Automatic.productToken p | throw (IO.userError "product guarantee")
  let some (.ordinary [_, data]) := AutomaticOutcome.post p mul | throw (IO.userError "missing helper ABI")
  let [rc,product] := mul.rets | throw (IO.userError "multiplication returns")
  let some tup := p.types.lookup product | throw (IO.userError "multiplication tuple")
  let some [_,bit] := Automatic.members tup "Struct" | throw (IO.userError "multiplication fields")
  require (data == .mk (some product) [.word 128,.word 128,.bit] &&
    mul.params.map Prod.snd == [rc,pair,pair] && f.params.map Prod.snd == [rc,pair,pair]) "helper shape"
  let k := 2^128
  let m := k*k
  let limbs := fun n : Nat => [Felt.ofNat' (n%k),Felt.ofNat' (n/k)]
  let div := dividePair pair divisor id
  let verify := consumeProduct id
  let start := Felt.ofNat' (PRIME-1)
  for a in [0,1,k-1,k,k+1,m-1] do
    for b in [1,65536,k-1,k,k+1,m-1] do
      let q := a/b
      let x := q%k
      let y := b%k
      let proof := [x,y,x*y/k,x*y%k].map Felt.ofNat'
      let ins := [[start],limbs a,limbs b]
      let outs := [[5],limbs q,limbs (a%b),proof]
      require (decide (Typed div.inputs ins) && div.eval ins == (0,outs) &&
        decide (Typed verify.inputs [[5],proof]) && verify.eval [[5],proof] == (0,[[14]]))
        "u256 division, remainder, RC wrap or product limbs"
      for i in [2,3] do
        let forged := proof.set i (proof[i]! + 1)
        require (!decide (Typed verify.inputs [[5],forged])) "forged division token limb"
  for ins in [[[0],[0,0],[0,0]],[[0],[Felt.ofNat' k,0],[1,0]],[[0],[1,0],[0,Felt.ofNat' k]]] do
    require (!decide (Typed div.inputs ins)) "zero divisor or limb out of range"
  -- Check the helper independently against the deterministic evaluator and
  -- the mathematical product, including both operand orders and both carries.
  for (a,b,cost) in [(0,0,30),(1,k+1,30),(k+1,1,31),(k,k,31),(k-1,k-1,30),
      (m-1,1,31),(1,m-1,30),(m-1,k-1,29),(k-1,m-1,29),(m-1,m-1,29)] do
    let vs := [[start],limbs a,limbs b]
    let expected := [[Felt.ofNat' (cost-1)],limbs (a*b%m) ++ [if a*b ≥ m then 1 else 0]]
    let actual ← IO.ofExcept (Automatic.evaluate p md mul vs)
    require (actual == expected) "wrong overflowing product, flag or range pointer"
    sample p md mul vs (.success expected)
  let refuse := fun program label => do
    let .error why := AutomaticOutcome.evaluate program md f args | throw (IO.userError s!"accepted {label}")
    require (why.startsWith "OBL-AUTO-") why
  let change := fun (i : Nat) (s : SStmt) => {p with stmts := p.stmts.set! i s}
  let some (.invoke call actual [⟨none,[r,v]⟩]) := p.stmts[(4 : Nat)]? | throw (IO.userError "helper call")
  refuse (change 4 (.invoke call actual [⟨none,[v,r]⟩])) "swapped multiplication outputs"
  refuse (change 4 (.invoke call actual [⟨none,[r]⟩])) "missing multiplication output"
  refuse (change 4 (.invoke call actual [⟨none,[r,r]⟩])) "aliased multiplication outputs"
  for entry in ([239,248] : List Nat) do
    let some (.ret returns) := p.stmts[entry]? | throw (IO.userError "multiplication return")
    refuse (change entry (.ret returns.reverse)) "swapped multiplication return"
  for (i,j) in ([(54,56),(58,60),(142,143),(145,146),(148,149)] : List (Nat × Nat)) do
    let some (.invoke lf [ptr,token] br) := p.stmts[j]? | throw (IO.userError "token verification")
    require (pairedAt p md i) "missing attached verifier"
    for bad in [change j (.ret []), change j (.invoke lf [token,ptr] br),
        change j (.invoke lf [ptr,token+1] br)] do
      require (!pairedAt bad md i) "accepted detached token"
      refuse bad "incorrect producer or consumer chain"
    if j == i+2 then
      let some (.invoke dropId [_] bs) := p.stmts[i+1]? | throw (IO.userError "ordinary drop")
      for z in [ptr,token] do
        let bad := change (i+1) (.invoke dropId [z] bs)
        require (!pairedAt bad md i) "accepted dropped linear resource"
        refuse bad "dropped pointer or token"
  require ((Automatic.domain p id).isNone && (Automatic.resultDomain p id).isNone &&
    Automatic.properties p id == some [true,false,false,false]) "token escaped"
  for flags in [[true,true,false,false],[true,false,true,false]] do
    let bad := {p with declared := (id,flags) :: p.declared.filter (·.1 != id)}
    let .error why := AutomaticOutcome.check bad c cert md | throw (IO.userError "accepted token permissions")
    require (why.contains "inconsistent or unsupported properties") why
  for n in [pair,product,bit] do
    let some d := p.types.lookup n | throw (IO.userError "nominal type")
    let changed := {d with args := .mkObj [("UserType", .mkObj [("id",.arr #[.num 42])])] :: d.args.drop 1}
    refuse {p with types := (n,changed) :: p.types.filter (·.1 != n)} "forged multiplication type"
  for n in [pair,product,bit,divisor,id] do
    let some size := p.sizes.lookup n | throw (IO.userError "missing declaration width")
    refuse {p with sizes := (n,{size with size := size.size+1}) :: p.sizes.filter (·.1 != n)}
      "incorrect division declaration size"

-- Change only the designated pair literal in the pure Sierra test. The
-- enclosing type may be NonZero<u256>. Each replacement has its own limbs.
private def substitutePair (p : V1.Sierra) (i n : Nat) : Option V1.Sierra := do
  let .invoke lf [] _ ← p.stmts[i]? | none
  let op ← p.libfuncs.lookup lf
  guard (op.generic == "const_as_immediate")
  let [id] ← op.args.mapM typeArg | none
  let c ← p.types.lookup id
  let pair ← match c.args with
    | [_,x] => typeArg x
    | _ => some id
  let target ← p.types.lookup pair
  let [ty,low,_] := target.args | none
  guard (typeArg ty == Automatic.pairId p && target.generic == "Const")
  let limb ← p.types.lookup (← typeArg low)
  let [word,_] := limb.args | none
  let fresh := p.types.foldl (fun a t => max a t.1) 0 + 1
  let arg := fun (x : Nat) => Json.mkObj [("Type",.mkObj [("id",Lean.toJson x)])]
  let changed := {target with args := [ty,arg fresh,arg (fresh+1)]}
  let types := p.types.map fun (j,t) => (j, if j == pair then changed else t)
  return {p with types := (fresh,{limb with args := [word,value (n%2^128)]}) ::
    (fresh+1,{limb with args := [word,value (n/2^128)]}) :: types}

private def wideDivisionControls (p : V1.Sierra) (md : Meta) (c : V1.Casm) (cert : Cert)
    (f main mul : SFunc) : IO Unit := do
  let some (pair,quad,divisor,_) := Automatic.divisionIds p | throw (IO.userError "wide identities")
  let some (.ordinary [_, data]) := AutomaticOutcome.post p mul | throw (IO.userError "wide helper")
  let [rc,_,_,_,bit] := f.params.map Prod.snd | throw (IO.userError "wide operands")
  require (data == .mk (some quad) (List.replicate 4 (.word 128)) &&
    mul.params.map Prod.snd == [rc,pair,pair] && mul.rets == [rc,quad] &&
    f.params.map Prod.snd == [rc,pair,pair,divisor,bit]) "wide helper signature"
  let some option := selectorOne p md 131 | throw (IO.userError "missing None")
  let some decl := p.types.lookup option | throw (IO.userError "missing option")
  let some [payload,unit] := Automatic.members decl "Enum" | throw (IO.userError "option members")
  require (payload == pair && option != bit &&
    (List.range p.stmts.size).filter (fun i => selectorOne p md i == some option) == [131])
    "misclassified None constructor"
  let k := 2^128
  let m := k*k
  let limbs := fun (n count : Nat) => (List.range count).map fun j => Felt.ofNat' (n/k^j%k)
  for (a,b) in [(0,1),(1,m-1),(k,k),(k-1,k+1),(m-2,m-3),(m-1,m-1)] do
    let input := [[0],limbs a 2,limbs b 2]
    let expected := [[42],limbs (a*b) 4]
    let actual ← IO.ofExcept (Automatic.evaluate p md mul input)
    require (actual == expected) "ordinary four-limb product"
    sample p md mul input (.success expected)
  let refuse := fun program label => do
    let .error why := AutomaticOutcome.evaluate program md main [[0]] | throw (IO.userError s!"accepted {label}")
    require (why.startsWith "OBL-AUTO-") why
  for id in [pair,quad,option,bit,unit] do
    let some d := p.types.lookup id | throw (IO.userError "wide declaration")
    let changed := {d with args := .mkObj [("UserType",.mkObj [("id",.arr #[.num 42])])] :: d.args.drop 1}
    refuse {p with types := (id,changed) :: p.types.filter (·.1 != id)} "wrong wide nominal type"
  for id in [unit,pair,bit] do
    let some [a,_,d,e] := Automatic.properties p id | throw (IO.userError "missing cleanup type")
    refuse {p with declared := (id,[a,false,d,e]) :: p.declared.filter (·.1 != id)} "undroppable cleanup"
  for j in [5:10] do
    let some (.invoke op [r,t] br) := p.stmts[j]? | throw (IO.userError "division verifier")
    let bad := {p with stmts := p.stmts.set! j (.invoke op [r,t+1] br)}
    require (pairedAt p md 4 && !pairedAt bad md 4) "skipped wide product"
    refuse bad "wrong wide verifier"
  -- A quotient of 2^256-1 with a positive remainder fails on rounding up.
  -- Force this on each of the three nested continuations in turn. The
  -- final two substitutions instead fail an unwrap on Option::None.
  let some (.invoke trueOp _ _) := p.stmts[(158 : Nat)]? | throw (IO.userError "true literal")
  let some (.invoke _ xs ys) := p.stmts[(142 : Nat)]? | throw (IO.userError "false literal")
  let up := {p with stmts := p.stmts.set! 142 (.invoke trueOp xs ys)}
  -- The compiler may schedule the second and third pairs of constants
  -- in either order. Recover the operand positions by declared type.
  let positions := fun (index : Nat) => do
    let sites ← [index,index+1].mapM fun i => do
      let .invoke lf [] _ ← p.stmts[i]? | none
      let op ← p.libfuncs.lookup lf
      let [id] ← op.args.mapM typeArg | none
      let d ← p.types.lookup id
      return (← typeArg (← d.args.head?), i)
    return (← sites.lookup pair, ← sites.lookup divisor)
  let some (b2,d2) := positions 156 | throw (IO.userError "second pair constants")
  let some (b3,d3) := positions 171 | throw (IO.userError "third pair constants")
  for (start,edits,cost) in [
      (up,[(139,m-2),(140,m-3),(138,m-4)],99),
      (p, [(139,m-2),(140,1),(b2,m-3),(d2,m-4)],198),
      (up,[(139,2),(b3,m-2),(d3,m-3)],297),
      (p, [(139,m-1)],99),
      (p, [(139,m-1),(140,1),(d2,1)],198)] do
    let mut program := start
    for (i,v) in edits do
      let some next := substitutePair program i v | throw (IO.userError s!"substitution at {i}")
      program := next
    sample program md main [[0]] (.failure (some (Felt.ofNat' cost)) 3)
    require (AutomaticOutcome.check program c cert md).toOption.isNone "changed operands with old certificate"

-- The ordinary child and the record-dependent caller have separate
-- conclusions. Neither existing all-functions policy may accept this case.
private def byteControls (p : V1.Sierra) (md : Meta) (c : V1.Casm) (cert : Cert)
    (obs hashes : Json) : IO Unit := do
  let (d,report) ← IO.ofExcept (AutomaticByte.check p c cert md)
  require (report.kernel && report.uncertified.isEmpty) "incomplete byte backend"
  require ((Automatic.check p c cert md).toOption.isNone &&
    (AutomaticOutcome.check p c cert md).toOption.isNone &&
    p.funcs.map (AutomaticOutcome.entryValid p md) == [true,false,true,true]) "unconditional byte claim"
  let [f,main,wrapper,helper] := p.funcs | throw (IO.userError "byte signatures")
  require (d.left == 200 && d.right == 77 && d.mix.id == f.id && d.caller.id == main.id) "byte literals"
  let some word := Automatic.uniqueType p "u8" typeArg [] | throw (IO.userError "byte ID")
  let some (_,divisor) := p.libfuncs.find? (·.2.generic == "bounded_int_div_rem") | throw (IO.userError "division")
  let some [wide,den] := divisor.args.mapM typeArg | throw (IO.userError "division arguments")
  let some nz := Automatic.uniqueType p "NonZero" typeArg [den] | throw (IO.userError "wrapped divisor")
  let some (_,upcast) := p.libfuncs.find? (·.2.generic == "upcast") | throw (IO.userError "upcast")
  let some [small,dst] := upcast.args.mapM typeArg | throw (IO.userError "upcast arguments")
  let op := Impl.boundedDiv 65536 257
  let some div := Automatic.ruleFor p divisor op | throw (IO.userError "missing division rule")
  let some cast := Automatic.ruleFor p upcast .passthrough | throw (IO.userError "missing cast")
  require (dst == word && div.inputs == [scalar .rc,scalar (.word 16),
    scalar (.positive 256 256 (by decide) true)]) "lost NonZero wrapper"
  let start := Felt.ofNat' (PRIME-1)
  for n in [:65536] do
    let input := [[start],[Felt.ofNat' n],[256]]
    let q := Felt.ofNat' (n/256)
    let r := Felt.ofNat' (n%256)
    require (div.eval input == (0,[[2],[q],[r]]) && cast.eval [[q]] == (0,[[q]]) &&
      cast.eval [[r]] == (0,[[r]]) && decide (Typed cast.inputs [[q]]) &&
      decide (Typed cast.inputs [[r]])) "incorrect byte split, upcast or pointer"
  for bad in [0,1,255,257,65535,PRIME-1] do
    require (!decide (Typed div.inputs [[0],[1],[Felt.ofNat' bad]])) "non-singleton divisor"
  require (!decide (Typed div.inputs [[0],[65536],[256]]) && !decide (Typed cast.inputs [[256]]))
    "bad split width"
  for wrong in [Impl.boundedDiv 65536 256,.boundedDiv 65535 257,.constantDiv 65536 256] do
    require (Automatic.ruleFor p divisor wrong).isNone "wrong division relation"
  for bad in [{divisor with args := divisor.args.reverse},{divisor with args := divisor.args ++ divisor.args},
      {divisor with generic := "u16_safe_divmod"}] do
    require (Automatic.ruleFor p bad op).isNone "wrong division specialization"
  for id in [wide,den,nz,small] do
    let missing := {p with types := p.types.filter (·.1 != id)}
    let wrong := {p with declared := (id,[true,false,false,false]) :: p.declared.filter (·.1 != id)}
    require ((Automatic.ruleFor missing divisor op).isNone && (Automatic.ruleFor wrong divisor op).isNone)
      "unknown or linearized division domain"
  let refuse := fun program label => do
    require (AutomaticByte.inspect program md).toOption.isNone s!"accepted {label}"
  for id in [word,wide,den,nz,small,d.bit] do
    let some decl := p.types.lookup id | throw (IO.userError "byte type")
    let some size := p.sizes.lookup id | throw (IO.userError "byte size")
    let fresh := p.types.foldl (fun n t => max n t.1) 0 + 1
    refuse {p with types := (fresh,decl) :: p.types,sizes := (fresh,size) :: p.sizes} "ambiguous byte type"
    refuse {p with sizes := (id,{size with size := size.size+1}) :: p.sizes.filter (·.1 != id)}
      "wrong byte width"
  for flags in [[true,true,false,false],[true,false,true,false]] do
    refuse {p with declared := (d.bit,flags) :: p.declared.filter (·.1 != d.bit)} "copyable or disposable pointer"
  for (id,lo,hi) in [(den,255,256),(den,256,257),(small,1,255),(small,0,256)] do
    refuse {p with types := (id,⟨"BoundedInt",[value lo,value hi]⟩) :: p.types.filter (·.1 != id)}
      "wrong interval endpoints"
  -- Match success and failure branches independently. The literal divisors
  -- keep the error path unreachable on the original inputs.
  for a in [0,1,2,3,6,7,127,128,200,254,255] do
    for b in [0,1,2,3,6,7,77,127,128,254,255] do
      let expected := [0,(a+b)%256,(a+256-b)%256,a*b%256,a/3+b%7].map Felt.ofNat'
      sample p md f [[start],[Felt.ofNat' a],[Felt.ofNat' b]] (.success [[11],expected])
  sample p md wrapper [] .payload
  sample p md helper [[start]] .payload
  for args in [[[0],[256],[0]],[[0],[0],[256]],[[0],[0,1],[0]]] do
    require (AutomaticOutcome.evaluate p md f args).toOption.isNone "out-of-domain byte operands"
  let raw := fun (program : V1.Sierra) (id old newValue : Nat) =>
    {program with types := program.types.map fun (n,t) => (n, match t.args with
      | [a,b] => if t.generic == "Const" && typeArg a == some id && valueArg b == some (Int.ofNat old)
          then {t with args := [a,value newValue]} else t
      | _ => t)}
  for (id,old,newValue) in [(den,256,257),(den,256,PRIME+256),(word,3,0),(word,3,PRIME+3),
      (word,200,256),(word,200,PRIME+200)] do
    refuse (raw p id old newValue) "noncanonical byte operand or zero divisor"
  let changed := raw (raw (raw p word 3 1) word 200 255) word 77 1
  let altered ← IO.ofExcept (AutomaticByte.inspect changed md)
  sample changed md f (AutomaticByte.inputs altered 0) (.failure (some 12) 2)
  require (AutomaticByte.check changed c cert md).toOption.isNone "altered operands with old certificate"
  let edit := fun i s => {p with stmts := p.stmts.set! i s}
  for i in [50:p.stmts.size] do
    refuse (edit i (.ret [])) s!"removed byte statement {i}"
  for i in ([70,74,78] : List Nat) do
    let some (.invoke lf [ptr,x,y] [⟨none,[next,a,z,b]⟩]) := p.stmts[i]? | throw (IO.userError "record")
    refuse (edit i (.invoke lf [ptr,y,x] [⟨none,[next,a,z,b]⟩])) "swapped record inputs"
    refuse (edit i (.invoke lf [ptr,x,y] [⟨none,[next,z,a,b]⟩])) "swapped middle lane"
    refuse (edit i (.invoke lf [ptr,x,y] [⟨none,[next,a,b,z]⟩])) "aliased OR and XOR"
    let bad := {p with libfuncs := (lf,⟨"u16_bitwise",[]⟩) :: p.libfuncs.filter (·.1 != lf)}
    refuse bad "substituted builtin width"
  require ((AutomaticByte.check p c {cert with complete := false} md).toOption.isNone &&
    (AutomaticByte.check p {c with bytecode := c.bytecode.set! 0 0} cert md).toOption.isNone)
    "partial or altered byte backend"
  let o ← IO.ofExcept (AutomaticOutcome.evaluate p md d.mix (AutomaticByte.inputs d 0))
  let .success [[q],[tag,x,y,z,w]] := o | throw (IO.userError "mix success")
  let result := Byte.lane (Byte.lane (Byte.lane x y) z) w
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let words ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  let builtins ← IO.ofExcept (obs.getObjVal? "resources" >>= (·.getObjVal? "builtins"))
  let range ← IO.ofExcept (builtins.getObjValAs? Nat "range_check_builtin")
  let bitwise ← IO.ofExcept (builtins.getObjValAs? Nat "bitwise_builtin")
  require (tag == 0 && result.val == 4 && q.val == 12 && status == "success" &&
    words == [toString result.val] && q.val == range && bitwise == 3) "byte observation"
  IO.println (Json.mkObj [("case",.str "u8_math"),("upstream",.str cert.upstream.marker),
    ("functions",.num p.funcs.length),("statements",.num p.stmts.size),("hashes",hashes),
    ("scope",.str "conditional-bitwise-caller"),("records",.num bitwise),
    ("sierra",.str "safe-exact-record-relation"),("casm",.str "conditional-on-Automatic.Run"),
    ("total_entries",.num 3),("panic_contents",.str "not-modeled"),("production",.bool false),
    ("theorem",.str "HairyCairoChecker.V1.AutomaticByte.check_sound"),
    ("provision", .str "HairyCairoChecker.V1.AutomaticByte.provision"),
    ("memory", .str "HairyCairoChecker.V1.AutomaticByte.check_cells"),
    ("requires", .str "exact-bitwise-records-for-xor-on-success"),
    ("arithmetic",.str "HairyCairoChecker.V1.AutomaticByte.check_xor")]).compress

private structure Proposal where
  index : Nat
  args : List (List Nat)
  steps : Nat
  cells : List (Nat × Nat)
  word : Option Nat
  deriving Lean.FromJson

private def execute (version name : String) (p : V1.Sierra) (c : V1.Casm) (cert : Cert)
    (md : Meta) (obs : Json) (work : System.FilePath) : IO Json := do
  let (j,digest) ← load (work / "outcome-runs.json")
  let law ← if name == "match_enum" then do
    let ⟨(entry,_),source,_⟩ ← IO.ofExcept (V1.Area.check p c cert md)
    pure (some (⟨entry,source⟩ : {f // V1.Area.Source p md f}))
  else pure none
  let rows : List Proposal ← IO.ofExcept (Lean.fromJson? j)
  let .ok ⟨_,ok⟩ := Automatic.attach (AutomaticOutcome.check p c cert md)
    | throw (IO.userError "outcome check failed")
  let mut steps := 0
  let mut allocated := 0
  let mut seen := []
  for x in rows do
    let some f := p.funcs[x.index]? | throw (IO.userError "unknown function")
    let mut image := Array.replicate 5121 (0 : Felt)
    let mut indices := #[]
    for (i,v) in x.cells do
      require (i < image.size && v < PRIME && (indices.back?.getD 0 < i)) "noncanonical cell"
      indices := indices.push i
      image := image.setIfInBounds i (Felt.ofNat' v)
    require (x.args.flatten.all (· < PRIME) && x.word.all (· < PRIME) && x.steps < 3000) "bad argument"
    let args := x.args.map (·.map Felt.ofNat')
    let word := x.word.map Felt.ofNat'
    let run := AutomaticOutcome.realize p c cert md f image x.steps args ok
    let ⟨o,proof⟩ ← IO.ofExcept (run 5120 word)
    let done := proof.choose_spec.choose_spec
    if let some ⟨g,source⟩ := law then
      if x.index == 0 then
        if hf : f = g then
          have _area := V1.Area.Source.execution (f := f) (hf.symm ▸ source) done
          pure ()
        else throw (IO.userError "wrong area entry")
    if x.index == 1 then
      let status ← IO.ofExcept (obs.getObjValAs? String "status")
      let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
      match o with
      | .failure .. =>
        require (status == "panic" && values == x.word.toList.map toString) "pinned panic payload"
      | .success [[q],tag :: data] =>
        let counts ← IO.ofExcept (obs.getObjVal? "resources" >>= (·.getObjVal? "builtins"))
        let rc ← IO.ofExcept (counts.getObjValAs? Nat "range_check_builtin")
        require (tag.val == 0 && status == "success" && q.val == 4096 + rc && values.length ≤ data.length &&
          data.take (data.length-values.length) == List.replicate (data.length-values.length) 0 &&
          (data.drop (data.length-values.length)).map (fun v => toString v.val) == values)
          "pinned success payload"
      | _ => throw (IO.userError "unexpected main layout")
    if x.index + 1 == p.funcs.length then
      require (x.args == [x.word.toList]) "helper did not return its input"
    if word.isSome then
      require (indices.back? == some 5120) "missing allocation"
      let .error "OBL-OUTCOME-RUN: allocation or return mismatch" := run 5120 (word.map (·+1))
        | throw (IO.userError "wrong panic word accepted")
      let .error "OBL-OUTCOME-RUN: allocation or return mismatch" := run 5119 word
        | throw (IO.userError "wrong panic pointer accepted")
      allocated := allocated + 1
    if !seen.contains x.index then
      let .error _ := AutomaticOutcome.realize p c cert md f image (x.steps+1) args ok 5120 word
        | throw (IO.userError "extended run accepted")
      seen := x.index :: seen
    steps := steps + x.steps + 1
  require (seen.length == p.funcs.length) "unexecuted function"
  return Json.mkObj [("profile",.str version),("sha256",.str digest),("runs",.num rows.length),
    ("steps",.num steps),("allocations",.num allocated),("entries",.num seen.length),
    ("theorem",.str "HairyCairoChecker.V1.AutomaticOutcome.Realized.total")]


private def runCase (version name : String) (base work : System.FilePath) : IO Unit := do
  let (sj,sh) ← load (base / "program.sierra.json")
  let (cj,ch) ← load (base / "program.casm.json")
  let (tj,th) ← load (work / "cert.json")
  let (m,mh) ← load (work / "meta.json")
  let (k,kh) ← load (work / "costs.json")
  let (obs,rh) ← load (base / "run.json")
  let p ← IO.ofExcept (V1.Sierra.parse sj)
  let c ← IO.ofExcept (V1.Casm.parse cj)
  let cert ← IO.ofExcept (Cert.parse tj)
  let md ← IO.ofExcept (metered version p c cert sj m k sh)
  let hashes := Json.mkObj [("sierra",.str sh),("casm",.str ch),("certificate",.str th),
    ("meta",.str mh),("costs",.str kh),("observation",.str rh)]
  if name == "u8_math" then return ← byteControls p md c cert obs hashes
  let report ← IO.ofExcept (AutomaticOutcome.check p c cert md)
  require (report.kernel && report.uncertified.isEmpty) "incomplete backend"
  require (Automatic.check p c cert md).toOption.isNone "nondeterminism entered deterministic mode"
  let f :: main :: rest := p.funcs | throw (IO.userError "entry points")
  let some helper := rest.getLast? | throw (IO.userError "payload helper")
  let _ ← IO.ofExcept (HairyCairoChecker.Source.CompiledPayload.verify p c cert md helper)
  let args ← arithmetic name p md f
  let mut wrappers := rest.dropLast
  if name == "i128_math" then
    let mul :: tail := wrappers | throw (IO.userError "missing signed product helper")
    selectors p md f main [134] [39,46,53,60,66,72,78,106,113,119,124,200] []
    nestedShape p md f main 2 true
    nestedShape p md mul f 3 true [[0],[0]]
    signedProductControls p md c cert f main mul
    wrappers := tail
  if name == "u256_math" then
    let mul :: tail := wrappers | throw (IO.userError "missing multiplication helper")
    selectors p md f main [21,73,157,197,216,229,243] [118,127] []
    divisionControls p md c cert f mul args
    wrappers := tail
  if name == "u256_muldiv" then
    let mul :: tail := wrappers | throw (IO.userError "missing wide product")
    selectors p md f main [16,56,158] [89] [210,225,236,244]
    nestedShape p md f main 3
    wideDivisionControls p md c cert f main mul
    wrappers := tail
  for wrapper in wrappers do sample p md wrapper [] .payload
  for x in [0,1,Felt.ofNat' (PRIME-1)] do sample p md helper [[x]] .payload
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  if name == "panic_path" then
    require (status == "panic") "expected observed panic"
    sample p md main [] (.failure none 0)
  else
    require (status == "success") "expected observed success"
    let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
    let resources ← IO.ofExcept (obs.getObjVal? "resources" >>= (·.getObjVal? "builtins"))
    let count ← IO.ofExcept (resources.getObjValAs? Nat "range_check_builtin")
    let width := if name == "u256_muldiv" then 5
      else if ["wide_mul","small_checks","u256_math"].contains name then 2 else 1
    require (values.length == width) "observed result width"
    let words ← values.mapM fun word => do
      let some n := word.toNat? | throw (IO.userError "invalid observation")
      require (n < 2^128 && toString n == word) "noncanonical observation"
      pure (Felt.ofNat' n)
    sample p md main [[0]] (.success [[Felt.ofNat' count], 0 :: List.replicate (2-words.length) 0 ++ words])
  if name == "small_checks" then
    selectors p md f main [] [28,45] [83,88]
    nestedControls p md c cert f main 2 60000 65535 1
    nestedControls p md c cert f main 2 712 1 2
  if name == "match_enum" then variantControls p md c cert f main
  if name == "struct_option" then optionPointControls p md c cert f main
  if name == "i8_math" then signedByteControls p md c cert f main
  if name == "u128_math" then selectors p md f main [11] [62,72] []
  if name == "tuple_struct" then
    selectors p md f main [108] [21,32,58,68,120,129,139,149,160,171] [207]
    nestedControls p md c cert f main 1 10 (2^63-1) 2
  let arms ← controls p md c cert f helper args
  let machine ← execute version name p c cert md obs work
  let entryTheorem := match name with
    | "i8_math" => Json.str "HairyCairoChecker.V1.SignedMix.Source.evaluation_iff"
    | "struct_option" => Json.str "HairyCairoChecker.V1.Manhattan.Source.evaluation_iff"
    | "match_enum" => Json.str "HairyCairoChecker.V1.Area.Source.evaluation_iff"
    | _ => Json.null
  let payload := Json.mkObj [("entry",.num helper.entry),
    ("execution",.str "HairyCairoChecker.Source.CompiledPayload.execute"),
    ("returns",.str "HairyCairoChecker.Source.CompiledPayload.all_returns"),
    ("ownership",.str "requires-prior-ownership")]
  IO.println (Json.mkObj [("case", .str name), ("upstream",.str cert.upstream.marker),
    ("first_entry_theorem",entryTheorem), ("terminal_payload",payload),
    ("functions", .num p.funcs.length), ("statements", .num p.stmts.size), ("checked_error_arms", .num arms),
    ("scope",.str "all-functions-outcomes"), ("sierra",.str "total-exact-return-family"),
    ("casm",.str "conditional-on-Automatic.Run"), ("panic_contents",.str "not-modeled"),
    ("theorem",.str "HairyCairoChecker.V1.AutomaticOutcome.check_sound"),
    ("hashes",hashes), ("machine",machine), ("production",.bool false)]).compress

/-- Read every program and the independently generated metered inputs for its profile. -/
def main (args : List String) : IO Unit := do
  let version :: root :: scratch :: names := args | throw (IO.userError "expected profile and roots")
  require (!names.isEmpty) "expected at least one case"
  for name in names do
    runCase version name (System.FilePath.mk root / name) (System.FilePath.mk scratch / name)
