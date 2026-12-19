import HairyCairoChecker.SierraCasm.AutomaticOutcome
import HairyCairoChecker.LirSierra.Format
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Sha256

/-! Metered controls for the second, nondeterministic outcome policy.
Compare the pinned caller's status and successful words only. The Sierra
relations make no claim about the contents of an allocated error array. -/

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
    | .success vs => require (v == vs && (vs.getLast?.bind List.head?) == some 0) "success selector"
    | .failure r 0 =>
      require (v == r.toList.map (fun q => [q]) ++ [[1,ptr,ptr+1]]) "error layout"
    | .payload => require (v == [[ptr,ptr+1]]) "payload layout"
    | _ => throw (IO.userError "wrong error padding")

private def value (n : Nat) : Json :=
  let limbs := (List.range 5).map fun i => n / 2^(32*i) % 2^32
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
    (Automatic.ruleFor p {trim with args := trim.args ++ trim.args} trimOp).isNone &&
    (Automatic.ruleFor p {add with args := add.args.reverse} addOp).isNone) "wrong trim or operand order"
  let some [left,_] := add.args.mapM typeArg | throw (IO.userError "operand")
  let some [out,_] := up.args.mapM typeArg | throw (IO.userError "target")
  let bound := fun (program : V1.Sierra) (id hi : Nat) =>
    {program with types := program.types.map fun (i,d) =>
      (i,if i == id then {d with args := d.args.take 1 ++ [value hi]} else d)}
  let bad := bound (bound p left (k-1)) out k
  require ((Automatic.ruleFor bad trim trimOp).isNone && (Automatic.ruleFor bad add addOp).isNone &&
    (Automatic.ruleFor bad up .passthrough).isNone) "accepted carry exceeding u128"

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
  let .error e := AutomaticOutcome.evaluate p md f (args.set 1 [Felt.ofNat' (2^128)])
    | throw (IO.userError "accepted out-of-range argument")
  require (e.endsWith "outside semantic domain") e
  return args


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
    require (why.contains "inconsistent or unsupported properties") why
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
    arms := arms + 1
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
  let report ← IO.ofExcept (AutomaticOutcome.check p c cert md)
  require (report.kernel && report.uncertified.isEmpty) "incomplete backend"
  require (Automatic.check p c cert md).toOption.isNone "nondeterminism entered deterministic mode"
  let f :: main :: rest := p.funcs | throw (IO.userError "entry points")
  let some helper := rest.getLast? | throw (IO.userError "payload helper")
  let args ← arithmetic name p md f
  for wrapper in rest.dropLast do sample p md wrapper [] .payload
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
    require (values.length == (if name == "wide_mul" then 2 else 1)) "observed result width"
    let words ← values.mapM fun word => do
      let some n := word.toNat? | throw (IO.userError "invalid observation")
      require (n < 2^128 && toString n == word) "noncanonical observation"
      pure (Felt.ofNat' n)
    sample p md main [[0]] (.success [[Felt.ofNat' count], 0 :: List.replicate (2-words.length) 0 ++ words])
  let arms ← controls p md c cert f helper args
  let hashes := Json.mkObj [("sierra",.str sh),("casm",.str ch),("certificate",.str th),
    ("meta",.str mh),("costs",.str kh),("observation",.str rh)]
  IO.println (Json.mkObj [("case", .str name), ("upstream",.str cert.upstream.marker),
    ("functions", .num p.funcs.length), ("statements", .num p.stmts.size), ("checked_error_arms", .num arms),
    ("scope",.str "all-functions-outcomes"), ("sierra",.str "total-exact-return-family"),
    ("casm",.str "conditional-on-Automatic.Run"), ("panic_contents",.str "not-modeled"),
    ("theorem",.str "HairyCairoChecker.V1.AutomaticOutcome.check_sound"),
    ("hashes",hashes), ("production",.bool false)]).compress

/-- Read every program and the independently generated metered inputs for its profile. -/
def main (args : List String) : IO Unit := do
  let version :: root :: scratch :: names := args | throw (IO.userError "expected profile and roots")
  require (!names.isEmpty) "expected at least one case"
  for name in names do
    runCase version name (System.FilePath.mk root / name) (System.FilePath.mk scratch / name)
