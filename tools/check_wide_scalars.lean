import HairyCairoChecker.SierraCasm.Automatic

/-! Exercise the actual widening and two-limb root declarations in a
single-instruction function. The original programs also contain nondeterministic
panic helpers, which still prevent all-functions typing. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoChecker.V1

private def load (root name : String) : IO Sierra := do
  let input ← IO.FS.readFile s!"{root}/{name}/program.sierra.json"
  IO.ofExcept (Lean.Json.parse input >>= Sierra.parse)

private def require (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

private def typeRef (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id",Lean.toJson id)])]

private def plain (p : Sierra) (name : String) : IO Nat := do
  let some (n,_) := p.types.find? (fun (n,_) => plainType p n name)
    | throw (IO.userError s!"missing {name}")
  return n

-- Keep the parsed type table and use the real resolver, runner and admission rules.
private def step (p : Sierra) (d : Decl) (ins outs : List Nat) (vs : List Value) :=
  let xs := List.range ins.length
  let ys := List.range' ins.length outs.length
  let f : SFunc := ⟨0, 0, xs.zip ins, outs⟩
  let q := {p with
    funcs := [f]
    libfuncs := [(0,d)]
    stmts := #[.invoke 0 xs [⟨none,ys⟩], .ret ys]}
  (Automatic.evaluate q {} f vs).toOption

private def casts (p : Sierra) (real : Bool) : IO Unit := do
  let widths := if real then [32,64] else [8,16,32,64,128]
  for a in widths do
    let src ← plain p s!"u{a}"
    for b in (if real then [128] else widths) do
      let dst ← plain p s!"u{b}"
      let d : Decl := ⟨"upcast", [typeRef src, typeRef dst]⟩
      let d ← if real then do
        let some (_,decl) := p.libfuncs.find? (fun (_,t) =>
          t.generic == "upcast" && t.args.mapM typeArg == some [src,dst])
          | throw (IO.userError "missing upcast")
        pure decl
      else pure d
      let run := fun decl x => step p decl [src] [dst] [[x]]
      let x := Felt.ofNat' (2^a-1)
      if a < b then
        require (run d 0 == some [[0]] && run d x == some [[x]]) "widening endpoints"
        require ((run d (Felt.ofNat' (2^a))).isNone && (run {d with args := d.args.reverse} 1).isNone)
          "accepted overflow or reversed declaration"
      else if a == b then
        require (run d x == some [[x]] && (run d (Felt.ofNat' (2^a))).isNone) "equal widths"
      else require (run d 0).isNone "narrowing widths"
    if !real then
      let signed ← plain p s!"i{a}"
      let dst ← plain p "u128"
      let d : Decl := ⟨"upcast", [typeRef signed,typeRef dst]⟩
      require (step p d [signed] [dst] [[1]]).isNone "signed substitution"

private def roots (p : Sierra) : IO Unit := do
  let some (_,d) := p.libfuncs.find? (·.2.generic == "u256_sqrt") | throw (IO.userError "root")
  let some f := p.funcs.head? | throw (IO.userError "roots signature")
  let [rc,_,_,pair] := f.params.map Prod.snd | throw (IO.userError "roots operands")
  let out ← plain p "u128"
  let run := fun program decl v => step program decl [rc,pair] [rc,out] [[11],v]
  let k := 2^128
  let hi := (k-1)^2
  for n in [0,1,2,3,4,k-1,k,k+1,hi-1,hi,hi+1,k^2-1] do
    let v := [Felt.ofNat' (n%k), Felt.ofNat' (n/k)]
    let some [[q],[x]] := run p d v | throw (IO.userError "root execution")
    require (q == 18 && x.val < k && x.val^2 ≤ n && n < (x.val+1)^2) "incorrect floor or pointer"
  let big := Felt.ofNat' k
  for bad in [[0],[0,0,0],[big,0],[0,big]] do require (run p d bad).isNone "invalid input"
  let some pairDecl := p.types.lookup pair | throw (IO.userError "u256")
  let fresh := p.types.foldl (fun k t => max k t.1) 0 + 1
  let alias := {p with types := (fresh,pairDecl) :: p.types}
  let some (_,other) := p.types.find? (fun (n,t) => n != pair && t.generic == "Struct")
    | throw (IO.userError "expected distinct nominal tag")
  let wrong := {p with types := p.types.map fun (n,t) => (n,
    if n == pair then {t with args := other.args.take 1 ++ t.args.drop 1} else t)}
  require ((run alias d [1,1]).isNone && (run wrong d [1,1]).isNone &&
    (run p {d with args := [typeRef pair]} [1,1]).isNone) "forged declaration"
  require (step p d [rc,pair] [rc,pair] [[11],[1,1]]).isNone "incorrect result type"

/-- Supply each pinned corpus root, including the generated 2.22 corpus. -/
def main (rootsToCheck : List String) : IO Unit := do
  require (!rootsToCheck.isEmpty) "expected at least one corpus root"
  for root in rootsToCheck do
    casts (← load root "int_consts") false
    for name in ["div_rem","integer_sqrt"] do
      let p ← load root name
      casts p true
      if name == "integer_sqrt" then roots p
      let some f := p.funcs.head? | throw (IO.userError "missing function")
      let args := [[0], [0], [0], if name == "integer_sqrt" then [0,0] else [0]]
      let .error e := Automatic.evaluate p {} f args | throw (IO.userError "unexpected acceptance")
      require (e.endsWith "callee return type") e
    IO.println s!"{root}: checked unsigned widening and two-limb floor roots"
