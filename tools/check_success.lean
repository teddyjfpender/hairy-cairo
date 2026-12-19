import HairyCairoChecker.SierraCasm.AutomaticRun

/-! Check the structural success-only result against real programs and hostile changes. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine.TypedFlow
open HairyCairoChecker.V1

private theorem successful_return {p : Sierra} {f : SFunc} {md : Meta} {id : Nat}
    {t : Ty} {args vs : List Value} (sig : Automatic.outputDomains p f = some [successTy id t])
    (h : Automatic.evaluate p md f args = .ok vs) (H : RunContext) :
    ∃ xs, vs = [0 :: (List.replicate (2 - t.cells.length) 0 ++ xs)] ∧ Good t.cells xs := by
  obtain ⟨_, ⟨_, eq, ht⟩, _⟩ := Automatic.evaluate_sound h H
  rw [sig] at eq
  cases eq
  obtain ⟨v, rfl, hv⟩ := one ht
  obtain ⟨xs, rfl, hx⟩ := success_iff.mp hv
  exact ⟨xs, rfl, hx⟩

private def typeRef (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def tag (one : Bool) : Lean.Json :=
  Lean.Json.mkObj [("Value", if one then .arr #[1, .arr #[1]] else .arr #[0, .arr #[]])]

private def require (ok : Bool) (what : String) : IO Unit := do
  unless ok do throw (IO.userError what)

private def types (p : Sierra) (ts : List (Nat × Decl)) : Sierra :=
  {p with types := ts, sizes := typeSizes (ts.map fun (i,d) => ⟨i,d.generic,d.args.map typeArgOf⟩)}

private def replaceType (p : Sierra) (n : Nat) (d : Decl) : Sierra :=
  types p (p.types.map fun (i,u) => (i, if i == n then d else u))

private def replay (p : Sierra) (c : Casm) (cert : Cert) (mix entry : SFunc)
    (expected : List String) : IO Unit := do
  let image := #[0] ++ c.bytecode.map Felt.ofInt
  let verify := fun f cells steps args quotient => do
    match Automatic.checkRun p c cert {} f (image ++ cells) steps args with
    | .ok vs => require (vs == [[0, 0, quotient]]) "selector, padding or quotient"
    | .error err => throw (IO.userError err)
  let top := Felt.ofNat' (image.size + 4 + 9)
  let last := Felt.ofNat' (image.size + 6 + 9)
  for (x, y) in [(0,0), (1,0), (0,1), (Felt.ofInt (-1), 2), (1234567,89)] do
    let a := x*y
    let b := a+x
    let z := b-y
    let some q := Felt.div? z 7 | throw (IO.userError "no quotient")
    let cells := #[a,b,z,q,q*7,q*7-z,0,0,q]
    verify mix (#[x,y,top,top] ++ cells) 9 [[x],[y]] q
    if x == 1234567 then
      require (expected == [toString q.val]) "pinned observation"
      let frame := #[last,last,x,y,Felt.ofNat' (image.size+2),Felt.ofNat' c.bytecode.size]
      verify entry (frame ++ cells) 13 [] q
      for k in [6,7] do
        let .error _ := Automatic.checkRun p c cert {} entry (image ++ frame ++ cells.set! k 1) 13 []
          | throw (IO.userError "accepted forged CASM selector or padding")

private def check (dir path : String) : IO Unit := do
  let read := fun path => do
    let .ok j := Lean.Json.parse (← IO.FS.readFile path) | throw (IO.userError s!"invalid JSON {path}")
    pure j
  let .ok p := Sierra.parse (← read s!"{dir}/program.sierra.json") | throw (IO.userError "bad Sierra")
  let .ok c := Casm.parse (← read s!"{dir}/program.casm.json") | throw (IO.userError "bad CASM")
  let .ok cert := Cert.parse (← read path) | throw (IO.userError "bad certificate")
  let .ok expected := (← read s!"{dir}/run.json").getObjValAs? (List String) "values"
    | throw (IO.userError "missing expected value")
  let [mix, entry] := p.funcs | throw (IO.userError "expected two functions")
  replay p c cert mix entry expected
  let [result] := entry.rets | throw (IO.userError "expected one result")
  let get := fun n => do
    let some d := p.types.lookup n | throw (IO.userError s!"absent type {n}")
    pure d
  let payloads := fun d => do
    let some [a,b] := (Decl.args d).drop 1 |>.mapM typeArg | throw (IO.userError "wrong shape")
    pure (a,b)
  let e ← get result
  let (data, panic) ← payloads e
  let success ← get data
  let tuple ← get panic
  let (marker, array) ← payloads tuple
  let some [field] := (← get array).args.mapM typeArg | throw (IO.userError "array")
  let loose := {p with declared := []}
  require (Automatic.check loose c cert {}).isOk "infer omitted flags"
  for id in [array, panic, result] do
    require ((Automatic.properties p id) == some [true,true,false,false]) "incorrect ABI flags"
    for k in [:4] do
      let declared := p.declared.map fun (i,flags) =>
        (i, if i == id then flags.set k (!flags[k]!) else flags)
      let .error err := Automatic.check {p with declared} c cert {}
        | throw (IO.userError s!"accepted false property {k} on {id}")
      require (err.contains "inconsistent or unsupported properties") err
    require (Automatic.domain p id).isNone "admitted success/input or panic type"
    require (Automatic.inputDomains p {entry with params := [(0,id)]}).isNone "direct parameter"
    let detached := {p with funcs := []}
    require (Automatic.properties detached id).isNone "unrelated array or result"
    let ref := typeRef id
    for d in [⟨"dup",[ref]⟩,⟨"drop",[ref]⟩,⟨"rename",[ref]⟩,⟨"enum_match",[ref]⟩,
        ⟨"enum_snapshot_match",[ref]⟩] do
      let ctx : ImplCtx := {align := 0, outs := [], code := fun _ => []}
      if let some op := p.implFor d ctx then
        require (Automatic.ruleFor p d op).isNone s!"unexpected rule for {d.generic}"
  let fresh := (p.types.map Prod.fst).foldl max 0 + 1
  let markerDecl ← get marker
  let header := tuple.args.take 1
  for d in [⟨"Struct", header ++ [typeRef result]⟩,
      ⟨"Enum", e.args.take 1 ++ [typeRef result, typeRef marker]⟩] do
    let q := types p (p.types ++ [(fresh,d)])
    require (Automatic.inputDomains q {entry with params := [(0,fresh)]}).isNone "nested parameter"
    require (Automatic.resultDomain q fresh).isNone "nested success result"
  let reject := fun q => do
    require (Automatic.resultDomain q result).isNone "admitted forged result layout"
    require (Automatic.evaluateClosed q {} entry).isOk.not "accepted forged result"
  reject (replaceType p marker {markerDecl with args := header})
  reject (replaceType p panic {tuple with args := markerDecl.args ++ tuple.args.drop 1})
  reject (replaceType p array ⟨"Array",[typeRef data]⟩)
  reject (replaceType p result {e with args := e.args ++ [typeRef marker]})
  reject (replaceType p result {e with args := e.args.take 1 ++ [typeRef field,typeRef panic]})
  for name in ["RangeCheck", "GasBuiltin"] do
    let q := types p ((fresh, ⟨name,[]⟩) :: p.types)
    reject (replaceType q data {success with args := header ++ [typeRef fresh]})
  let init := fun q k pad =>
    Automatic.ruleFor q ⟨"enum_init",[typeRef result,tag (k == 1)]⟩ (.enumInit k pad)
  require (init p 1 0).isNone "panic constructor"
  require (init p 0 0).isNone "missing pad"
  require (init p 0 2).isNone "extra pad"
  -- The outer result consumes a level and a selector from the expansion budget.
  let big := replaceType p data {success with args := header ++ List.replicate 4096 (typeRef field)}
  require (Automatic.resultDomain big result).isNone "result expansion beyond the cell budget"
  for count in [0,1,2,3,5] do
    let q := replaceType p data {success with args := header ++ List.replicate count (typeRef field)}
    let some t := Automatic.resultDomain q result | throw (IO.userError "missing result")
    let some r := init q 0 (2-count) | throw (IO.userError "no success constructor")
    let xs : Value := List.replicate count 19
    let answer : Value := 0 :: (List.replicate (2-count) 0 ++ xs)
    require (r.eval [xs] == (0,[answer]) && r.outputs == [[t]]) "wrong constructor output"
    require (decide (Good t.cells answer)) "refused legitimate success"
    require (!decide (Good t.cells (1 :: answer.tail))) "admitted nonzero tag"
    if count < 2 then require (!decide (Good t.cells (answer.set 1 9))) "admitted nonzero padding"
  IO.println s!"{dir}: checked success returns, replay and declaration properties"

/-- Supply the pinned program directory and corresponding registry certificate. -/
def main (args : List String) : IO Unit := do
  let [dir, cert] := args | throw (IO.userError "usage: check_success.lean <case> <certificate>")
  check dir cert
