import HairyCairoChecker.SierraCasm.AutomaticRun

/-! Check three real functions, canonical wide representations, relational
domains, and every required producer/consumer link in u512_divmod. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine.TypedFlow
open HairyCairoChecker.V1

private theorem divisor_iff (id : Nat) (x y : Felt) :
    (Ty.divisor256 id).Valid [x,y] ↔
      x.val < 2^128 ∧ y.val < 2^128 ∧ (x ≠ 0 ∨ y ≠ 0) := by
  change Good _ [x,y] ∧ 0 < wideValue x y ↔ _
  have nz : 0 < wideValue x y ↔ x ≠ 0 ∨ y ≠ 0 := by
    simp only [wideValue, Ne, Fin.ext_iff, show (0 : Felt).val = 0 by decide]
    omega
  rw [nz]
  constructor
  · rintro ⟨h, ok⟩
    cases h with | cons hx hs =>
    cases hs with | cons hy _ => exact ⟨hx, hy, ok⟩
  · rintro ⟨hx, hy, ok⟩
    exact ⟨.cons hx (.cons hy .nil), ok⟩

private def load (path : String) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

private def words (n k : Nat) : Value :=
  (List.range k).map fun i => Felt.ofNat' ((n / 2^(128*i)) % 2^128)

private def checkMath (p : Sierra) (mul main wide : SFunc) (dir : String) : IO Unit := do
  let x := 0x123456789abcdef0123456789abcdef0123
  let y := 0xfedcba9876543210fedcba98765432
  let d := 0xfffffffffffffffffffffffffffffffeffffffffffffffff
  let rc : Felt := 11
  let low := words ((x*y) % d) 2
  let observed ← IO.ofExcept ((← load s!"{dir}/run.json").getObjValAs? (List String) "values")
  require (low.map (fun n => toString n.val) == observed) "pinned remainder"
  let vs ← IO.ofExcept (Automatic.evaluate p {} main [[rc]])
  require (vs == [[rc+99], 0 :: low]) s!"wrong selector, value or resource use {vs.map (·.map Fin.val)}"
  let top := 2^256 - 1
  let k := 2^128
  for (a,b,n) in [(0,0,1), (1,1,k), (x,y,d), (k-1,k+1,k), (k,k+1,3),
      (top,top,top), (top,top,1), (top-1,top,top-2)] do
    let args := [[rc], words a 2, words b 2]
    let product ← IO.ofExcept (Automatic.evaluate p {} wide args)
    require (product == [[rc+42], words (a*b) 4]) "wide product or pointer"
    let remainder ← IO.ofExcept (Automatic.evaluate p {} mul (args ++ [words n 2]))
    require (remainder == [[rc+99], words ((a*b) % n) 2]) "remainder or pointer"
  let huge := Felt.ofNat' k
  let ok := [[rc], [1,2], [3,4], [0,1]]
  for bad in [ok.set 3 [0,0], ok.set 3 [1], ok.set 3 [1,0,0], ok.set 3 [huge,1],
      ok.set 3 [0,huge], ok.set 1 [1,huge], ok.set 2 [huge,0]] do
    let .error err := Automatic.evaluate p {} mul bad | throw (IO.userError "accepted invalid limb or divisor")
    require (err.endsWith "arguments outside semantic domain") err

private def checkProducts (p : Sierra) : IO Unit := do
  let some (pair, quad, nz, token) := Automatic.divisionIds p | throw (IO.userError "wide layout")
  let rule := divideQuad pair quad nz token
  let k := 2^128
  let arg := fun n d => [[9], words n 4, words d 2]
  let sample := arg 3 0
  require (!decide (Typed rule.inputs sample)) "zero divisor in primitive"
  for (n,d) in [(0,k), (1,1), (k^4-1,1), (k^4-1,k^2-1), (k^4-1,k+5)] do
    let result := rule.eval (arg n d)
    let q := n / d
    let a := q % k
    let b := q / k % k
    let c := q / k^2 % k
    let x := d % k
    let y := d / k
    let witness := fun a b => [a, b, a*b/k, a*b%k].map Felt.ofNat'
    let tokens := [witness a x, witness a y, witness b x, witness b y, witness c x]
    require (decide (Typed rule.inputs (arg n d)) && result ==
      (0, [[21], words q 4, words (n % d) 2] ++ tokens)) "quotient, remainder or product order"
    for v in tokens do
      require (decide (Typed (consumeProduct token).inputs [[5],v])) "valid product rejected"
  let args := [[Felt.ofNat' (k-1)], [Felt.ofNat' (k-3)]]
  let (0, [_, _, witness]) := (produceProduct token).eval args | throw (IO.userError "product shape")
  let valid := fun v => decide (Typed (consumeProduct token).inputs [[5],v])
  require (valid witness && !valid witness.tail && !valid (witness ++ [0])) "token length"
  for i in [:4] do
    require (!valid (witness.set i (witness[i]!+1))) s!"forged product cell {i}"
  require (!valid [Felt.ofNat' k, 0, 0, 0]) "unbounded operand with a zero factor"
  require (!valid [0,0,0,1]) "invalid product witness"

private def checkLinks (p : Sierra) (mul wide : SFunc) : IO Unit := do
  let mut count := 0
  for i in [:p.stmts.size] do
    let some (op, _, _) := sourceAt p {} i | continue
    unless op == .mulWitness || op == .quadDiv do continue
    let big := op == .quadDiv
    let f := if big then mul else wide
    let args := [[(0 : Felt)], [1,2], [3,4]] ++ if big then [[0,1]] else []
    require (pairedAt p {} i) s!"unpaired producer {i}"
    if big then
      -- Reorder two still-linear tokens. Their widths and individual
      -- equations remain valid, but this is no certified sequence.
      let some (.invoke l [r,s] a) := p.stmts[i+2]? | throw (IO.userError "first verifier")
      let some (.invoke k [v,w] b) := p.stmts[i+3]? | throw (IO.userError "second verifier")
      let swapped := (p.stmts.set! (i+2) (.invoke l [r,w] a)).set! (i+3) (.invoke k [v,s] b)
      let changed := {p with stmts := swapped}
      require (!pairedAt changed {} i && (Automatic.evaluate changed {} f args).toOption.isNone)
        "unchecked verification order"
    for k in [:(if big then 5 else 1)] do
      let j := i + (if big then 2 else 1) + k
      let some (.invoke id [rc,_] brs) := p.stmts[j]? | throw (IO.userError s!"verifier at {j}")
      let some (.verifyMul,_,_) := sourceAt p {} j | throw (IO.userError s!"wrong verifier {j}")
      let q := {p with stmts := p.stmts.set! j (.invoke id [rc,rc] brs)}
      require (!pairedAt q {} i) s!"ignored verifier {j}"
      let .error e := Automatic.evaluate q {} f args | throw (IO.userError "typed unpaired result")
      require (e.startsWith s!"OBL-AUTO-TYPE: statement {i}: no typing rule") e
      count := count + 1
  require (count == 9) "expected five division products and four wide multiply products"


private def typeRef (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id",Lean.toJson id)])]

private def setType (p : Sierra) (id : Nat) (d : Decl) : Sierra :=
  let ts := (id, d) :: p.types.filter (·.1 != id)
  {p with types := ts, sizes := typeSizes (ts.map fun (n,e) => ⟨n,e.generic,e.args.map typeArgOf⟩)}

private def checkDomains (p : Sierra) (c : Casm) (cert : Cert) (main : SFunc) : IO Unit := do
  let some (pair, quad, nz, token) := Automatic.divisionIds p | throw (IO.userError "wide layout")
  let some pairDecl := p.types.lookup pair | throw (IO.userError "pair")
  let some quadDecl := p.types.lookup quad | throw (IO.userError "quad")
  let some tokenDecl := p.types.lookup token | throw (IO.userError "token")
  let fresh := 1 + p.types.foldl (fun n t => max n t.1) 0
  for id in [pair,quad,nz,token] do
    let some d := p.types.lookup id | throw (IO.userError "missing type")
    require (Automatic.divisionIds (setType p fresh d)).isNone "duplicate nominal declaration"
  for bad in [setType p pair {pairDecl with args := quadDecl.args.take 1 ++ pairDecl.args.drop 1},
      setType p quad {quadDecl with args := pairDecl.args.take 1 ++ quadDecl.args.drop 1},
      setType p nz ⟨"NonZero", [typeRef quad]⟩,
      setType p token {tokenDecl with args := [typeRef pair]}] do
    require (Automatic.divisionIds bad).isNone "admitted wrong nominal identity"
  let [_,result] := main.rets | throw (IO.userError "caller signature")
  for id in [token,result] do
    require (Automatic.inputDomains p {main with params := [(0,id)]}).isNone "direct parameter"
    let t := {pairDecl with args := pairDecl.args.take 1 ++ [typeRef id]}
    let nested := setType p fresh t
    require (Automatic.domain nested fresh).isNone "nested parameter"
  require ((Automatic.resultDomain p token).isNone && (Automatic.resultDomain p result).isSome)
    "token export or missing success postcondition"
  let ref := typeRef token
  for (name,op) in [("dup",.dup), ("snapshot_take",.dup), ("drop",.drop),
      ("store_temp",.storeTemp), ("rename",.rename)] do
    require (Automatic.ruleFor p ⟨name,[ref]⟩ op).isNone s!"admitted {name} on a product"
  let tag := Lean.Json.mkObj [("Value",.arr #[1,.arr #[1]])]
  require (Automatic.ruleFor p ⟨"enum_init",[typeRef result,tag]⟩ (.enumInit 1 0)).isNone
    "panic constructor"
  require ((optional? fresh pair (.divisor256 nz)).isNone &&
    (optional? fresh pair (.product token)).isNone) "erased relational type in option"
  for (id,expected) in [(token,[true,false,false,false]), (nz,[true,true,true,false])] do
    require (Automatic.properties p id == some expected) "bad inferred properties"
    for k in [:4] do
      let bad := expected.set k (!expected[k]!)
      let q := {p with declared := (id,bad) :: p.declared.filter (·.1 != id)}
      let .error err := Automatic.check q c cert {} | throw (IO.userError "accepted false flags")
      require (err.contains "inconsistent or unsupported properties") err

private def checkConstants (p : Sierra) (entry : SFunc) : IO Unit := do
  let x := 0x123456789abcdef0123456789abcdef0123
  let y := 0xfedcba9876543210fedcba98765432
  let k := 2^128
  let n := 0xfffffffffffffffffffffffffffffffeffffffffffffffff
  let zero := Lean.Json.mkObj [("Value",.arr #[0,.arr #[]])]
  let set := fun both => {p with types := p.types.map fun (i,d) => (i,
    if d.generic == "Const" && ((d.args[1]? >>= valueArg) == some (n % k) ||
        both && (d.args[1]? >>= valueArg) == some (n / k)) then
      {d with args := d.args.take 1 ++ [zero]} else d)}
  let high ← IO.ofExcept (Automatic.evaluate (set false) {} entry [[0]])
  require (high == [[99], 0 :: words ((x*y) % (n/k*k)) 2]) "high-only NonZero constant"
  require (Automatic.evaluate (set true) {} entry [[0]]).toOption.isNone "zero aggregate constant"


private def checkCarry (p : Sierra) : IO Unit := do
  let bounded := fun (n : Nat) => p.types.find? fun (_,d) =>
    d.generic == "BoundedInt" && d.args.mapM valueArg == some [0,(n : Int)]
  let some (one,_) := bounded 1 | throw (IO.userError "carry bit")
  let some (two,_) := bounded 2 | throw (IO.userError "intermediate carry")
  let some (three,_) := bounded 3 | throw (IO.userError "full carry")
  let some (word,_) := p.types.find? (·.2.generic == "u128") | throw (IO.userError "word")
  let add := fun a b => Automatic.ruleFor p ⟨"bounded_int_add", [typeRef a, typeRef b]⟩ (.feltBinOp .add)
  let cast := fun a b => Automatic.ruleFor p ⟨"upcast", [typeRef a, typeRef b]⟩ .passthrough
  for (upper,id,target) in [(1,one,two), (2,two,three)] do
    let some sum := add id one | throw (IO.userError "carry addition")
    let some widen := cast target word | throw (IO.userError "carry widening")
    let arg := fun n => [[Felt.ofNat' n], [1]]
    let v := [[Felt.ofNat' (upper+1)]]
    require (decide (Typed sum.inputs (arg upper)) && !decide (Typed sum.inputs (arg (upper+1))) &&
      sum.eval (arg upper) == (0,v) && sum.outputs == [widen.inputs] &&
      decide (Typed widen.inputs v) && !decide (Typed widen.inputs [[Felt.ofNat' (upper+2)]]))
      "inexact carry domain"
  require ((add two two).isNone && (cast word one).isNone) "undeclared sum or reversed cast"


/-- Run against the original Sierra, CASM and complete certificate. -/
def main (args : List String) : IO Unit := do
  let [dir, cert] := args | throw (IO.userError "expected directory and certificate")
  let p ← IO.ofExcept (Sierra.parse (← load s!"{dir}/program.sierra.json"))
  let c ← IO.ofExcept (Casm.parse (← load s!"{dir}/program.casm.json"))
  let t ← IO.ofExcept (Cert.parse (← load cert))
  let [mul, entry, wide] := p.funcs | throw (IO.userError "expected mulmod, main and wide multiply")
  discard <| IO.ofExcept (Automatic.check p c t {})
  checkMath p mul entry wide dir
  checkProducts p
  checkLinks p mul wide
  checkDomains p c t entry
  checkConstants p entry
  checkCarry p
  IO.println "checked wide division, multiplication and all guarantee links"
