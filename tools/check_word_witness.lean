import HairyCairoChecker.Math.Coverage
import Lean

/-! Forced raw output family and verifier scope on both pinned corpora. -/

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.MathUnsigned
open HairyCairoSpec.Math.WordWitness HairyCairoChecker HairyCairoChecker.Math.WordWitness

private def failure (s : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] word witness: {s}"

private def require (s : String) (ok : Bool) : IO Unit :=
  unless ok do throw (failure s)

private def ctx : V1.ImplCtx := {align := 0, outs := [], code := fun _ => []}

private def literal (sign : Int) (limbs : List Nat) : Lean.Json :=
  Lean.Json.mkObj [("Value",.arr #[Lean.toJson sign,Lean.toJson limbs])]

private def rejected (p : V1.Sierra) (d : V1.Decl) (why : String) : IO Unit :=
  require ("accepted " ++ why) ((resolve p d ctx).isNone &&
    (HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val != some version)

private def malformed (p : V1.Sierra) (d : V1.Decl) (s : Signature) : IO Unit := do
  let some t := p.types.lookup s.token | throw (failure "token")
  let [lo,hi] := t.args | throw (failure "bounds")
  let replace := fun i x => {p with types := p.types.map fun (n,a) => (n,if i == n then x else a)}
  rejected p {d with generic := "u128_to_u64_guarantees"} "wrong producer"
  rejected p {d with args := [hi]} "generic argument"
  rejected (replace s.input ⟨"u64",[]⟩) d "wrong width"
  rejected (replace s.input ⟨"u128",[lo]⟩) d "specialized u128"
  rejected (replace s.token ⟨"BoundedInt",t.args⟩) d "ordinary integer token"
  for args in [[hi,lo],[lo],[lo,hi,hi],[lo,literal 1 [4294967294]],
      [lo,literal 1 [0,1]],[lo,literal 1 [4294967295,0]],[literal 1 [],hi],
      [literal 0 [0],hi],[lo,hi.setObjVal! "Type" (.num 1)]] do
    rejected (replace s.token {t with args}) d "malformed bounds"
  let flags := p.declared.filter (·.1 != s.token)
  for bad in [[true,true,false,false],[true,false,true,false],[true,false,false,true]] do
    rejected {p with declared := (s.token,bad) :: flags} d "token properties"
  rejected {p with declared := (s.token,[true,false,false,false]) :: p.declared} d "repeated flags"
  rejected {p with types := (0,t) :: p.types} d "duplicate token"
  rejected {p with types := (0,⟨"u128",[]⟩) :: p.types} d "duplicate u128"
  rejected {p with sizes := p.sizes.filter (·.1 != s.token)} d "missing size"

private def values (p : V1.Sierra) (d : V1.Decl) (token : Nat) : IO Unit := do
  let ok := check version p d ctx
  let run := Executable.run ⟨fun _ => none,0⟩ 0
  let distinct := 1 + 2*2^32 + 3*2^64 + 4*2^96
  for x in [0,1,2^32-1,2^32,2^64-1,2^64,2^96-1,2^96,distinct,2^128-1] do
    let xs := [[Felt.ofNat' x]]
    let ys := [0,32,64,96].map fun n => [Felt.ofNat' ((x >>> n) &&& (2^32 - 1))]
    let correct : Answer := ⟨0,ys⟩
    require "ordered canonical result" (ok xs correct &&
      run .wordWitness xs == some (0,ys) &&
      (TypedFlow.produceWords token).eval xs == (0,ys))
    require "wrong rule, branch or arity" (!check "other" p d ctx xs correct &&
      !ok xs ⟨1,ys⟩ && !ok xs ⟨0,ys.drop 1⟩ && !ok xs ⟨0,[ys.flatten]⟩ &&
      !ok (xs ++ xs) correct && !ok [] correct)
    for i in [:4] do
      require "changed token" (!ok xs ⟨0,ys.modify i (·.map (· + 1))⟩)
    if x == distinct then require "reordered tokens" (!ok xs ⟨0,ys.reverse⟩)
  require "wide input" (!ok [[Felt.ofNat' (2^128)]] ⟨0,[[0],[0],[0],[Felt.ofNat' (2^32)]]⟩)
  -- Every raw tuple below satisfies the equation for zero. Exactly one
  -- verifier must reject it, including the last case that reconstructs PRIME.
  let m := PRIME - 2^32
  let raw := [[m,1,0,0],[0,m,1,0],[0,0,m,1],[1,0,0,(PRIME-1)/2^96]]
  for digits in raw, missing in [:4] do
    let ys := digits.map fun n => [Felt.ofNat' n]
    require "discarded legal raw witness" (ok [[0]] ⟨0,ys⟩)
    for v in ys, i in [:4] do
      require "invalid settlement" ((run .verifyU32 [[128],v]).isNone == (i == missing))

private def program (path : String) (expected : List Nat) (direct : Bool) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (path ++ "/program.sierra.json")))
  let p ← IO.ofExcept (V1.Sierra.parse json)
  let [(lf,d)] := p.libfuncs.filter (·.2.generic == "u128_to_u32_guarantees")
    | throw (failure "producer declaration")
  let some sig := resolve p d ctx | throw (failure s!"declaration {path}")
  let uses : List Nat := (List.range p.stmts.size).filter fun (i : Nat) =>
    match p.stmts[i]? with
    | some (V1.SStmt.invoke g _ _) => g == lf
    | _ => false
  require "wrong statement set" (uses == expected && (p.implFor d ctx == some .wordWitness) &&
    (HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val == some version)
  for i in uses do
    require "settlement scope" (V1.pairedAt p {} i == direct && V1.exportsAt p {} i == !direct)
    if direct then
      for j in [i+1:i+5] do
        let bad := {p with stmts := p.stmts.set! j (.ret [])}
        require "missing verifier" (!V1.pairedAt bad {} i && V1.exportsAt bad {} i)
      let some (.invoke _ args [⟨none,ids⟩]) := p.stmts[i]? | throw (failure "unexpected outputs")
      let bad := {p with stmts := p.stmts.set! i (.invoke lf args [⟨none,ids.reverse⟩])}
      require "reversed verifier order" (!V1.pairedAt bad {} i)
  malformed p d sig
  values p d sig.token

private def profile (folder : String) : IO Unit := do
  program (folder ++ "/bounded_guarantees") [10] true
  program (folder ++ "/blake_guarantees") [3,5,7,8] false
  IO.println s!"{version}: one directly verified and four exported producer sites in {folder}"

run_cmd do
  for decl in [``complete,``strict_site,``paired,``evaluator,``MathWordWitness.each_required,
      ``HairyCairoSpec.Math.WordWitness.generated] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

/-- Use both pinned profiles whenever generated, or require them explicitly. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (failure "invalid options")
  profile "../conformance/corpus"
  let latest := "../build/targets/2.22.0/corpus"
  if !args.isEmpty || (← System.FilePath.pathExists latest) then profile latest
