import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.Source.FieldTranslation
import Lean

/-! Actual single-field result stores and negative controls at the ABI boundary. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Math.Store HairyCairoSpec.Refine
open HairyCairoSpec.Refine.MathStoreResult HairyCairoChecker HairyCairoChecker.Math.StoreResult

#guard resultId == HairyCairoChecker.Source.FieldTranslation.resultId

private def failure (s : String) := IO.userError s!"[OBL-LF-REFINE] result store: {s}"

private def require (s : String) (ok : Bool) : IO Unit :=
  unless ok do throw (failure s)

private def ctx : V1.ImplCtx := {align := 0, outs := [], code := fun _ => []}

private def typeId (i : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson i)])]

private def user (key : List Nat) : Lean.Json :=
  Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson key)])]

private def rejected (p : V1.Sierra) (d : V1.Decl) (why : String) : IO Unit :=
  require ("accepted " ++ why) ((resolve p d).isNone &&
    (HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val != some version)

private def malformed (p : V1.Sierra) (d : V1.Decl) (k : Signature) : IO Unit := do
  let some r := p.types.lookup k.id | throw (failure "result")
  let some data := p.types.lookup k.data | throw (failure "data")
  let some err := p.types.lookup k.error | throw (failure "error")
  let some marker := p.types.lookup k.marker | throw (failure "marker")
  let [tag,ok,bad] := r.args | throw (failure "outer shape")
  let [tuple,m,a] := err.args | throw (failure "error shape")
  let replace := fun i x => {p with types := p.types.map fun (n,t) => (n,if i == n then x else t)}
  let ordinary := {d with args := [ok]}
  require "ordinary data tuple misclassified" ((resolve p ordinary).isNone &&
    (HairyCairoChecker.Math.Store.resolve p ordinary).isSome)
  for args in [[],[bad],[typeId k.array],[typeId k.id,ok],[tag],[typeId (2^64)]] do
    rejected p {d with args} "changed argument"
  for args in [[tag,bad,ok],[tag,ok,ok],[tag,bad],[tuple,ok,bad],
      [user (resultId ++ [0]),ok,bad]] do
    rejected (replace k.id {r with args}) d "changed nominal result"
  rejected (replace k.data {data with args := [tag,typeId k.field]}) d "forged data tuple"
  rejected (replace k.error {err with args := [tuple,a,m]}) d "reordered fields"
  rejected (replace k.marker ⟨"Struct",[tuple]⟩) d "changed panic marker"
  rejected (replace k.field ⟨"u128",[]⟩) d "same width, wrong field"
  rejected (replace k.array ⟨"Array",[typeId k.data]⟩) d "wrong array element"
  rejected {p with funcs := []} d "missing result ABI"
  let fresh := 2^64 - 1
  -- Equal concrete UserType with different fields, and equal structural key.
  for t in [{r with args := [tag,bad,ok]}, {marker with args := marker.args ++ [ok]}, r, data, err] do
    rejected {p with types := (fresh,t) :: p.types} d "duplicate nominal declaration"
  for id in [k.id,k.data,k.marker,k.array,k.error,k.field] do
    let some t := p.types.lookup id | throw (failure "nested type")
    let some l := p.sizes.lookup id | throw (failure "nested size")
    let some f := V1.Automatic.properties p id | throw (failure "nested flags")
    rejected {p with types := (id,t) :: p.types} d "duplicate type id"
    rejected {p with sizes := (id,l) :: p.sizes} d "duplicate layout id"
    rejected {p with declared := (id,f) :: (id,f) :: p.declared} d "duplicate permission id"
    for wrong in [{l with size := l.size+1}, {l with storable := false}] do
      rejected {p with sizes := (id,wrong) :: p.sizes.filter (·.1 != id)} d s!"changed physical layout id={id} size={wrong.size} storable={wrong.storable}"
    for j in [:4] do
      let flags := (id,f.modify j (!·)) :: p.declared.filter (·.1 != id)
      rejected {p with declared := flags} d "changed permissions"
  for id in [k.id,k.error,k.array] do
    require "ordinary input" (V1.Automatic.domain p id).isNone
    for (name,i) in [("drop",Impl.drop),("dup",.dup),("snapshot_take",.dup),("rename",.rename)] do
      let op := V1.Decl.mk name [typeId id]
      require "unlicensed structural operation" ((V1.Automatic.ruleFor p op i).isNone &&
        (HairyCairoChecker.Math.Structural.resolve p op ctx).isNone && (resolve p op).isNone)

private def movement (p : V1.Sierra) (d : V1.Decl) (k : Signature) : IO Unit := do
  let max := Felt.ofNat' (PRIME-1)
  let some r := V1.Automatic.ruleFor p d .storeTemp | throw (failure "automatic success rule")
  require "typed boundary" (decide (r.inputs = [k.success] ∧ r.outputs = [[k.success]]))
  for xs in ([[0,0,max],[0,17,42],[1,8,9],[1,max,0],[1,0,0]] : List (List Felt)) do
    let args := [(k.id,xs)]
    let e : Effect Felt := ⟨0,args,xs,3,3⟩
    require "missing store" (check version p d args e)
    require "wrong rules version" (!check "other" p d args e)
    require "interpreted result" (Executable.run ⟨fun _ => none,0⟩ 5 .storeTemp [xs] == some (0,[xs]))
    require "widened automatic rule" (decide (TypedFlow.Typed r.inputs [xs]) == (xs == [0,0,max]))
    for wrong in [[],args ++ args,[(k.data,xs)],[(k.id,xs.drop 1)],[(k.id,2 :: xs.tail)],
        [(k.id,max :: xs.tail)],[(k.id,xs ++ [0])]] do
      require "accepted malformed input" (predict p d wrong).isNone
    for bad in [{e with branch := 1},{e with advance := 2},{e with steps := 4},
        {e with outputs := []},{e with outputs := args ++ args},{e with outputs := [(k.data,xs)]}] do
      require "changed effect" (!check version p d args bad)
    let rs := [stackRef 3]
    let some c := Impl.storeTemp.build 1000 rs | throw (failure "fragment")
    let mem := MathStore.image xs
    let mut regs := MathStore.state 3 0
    require "standalone setting" (c == MathStore.fragment 3 && c.size == 3 &&
      evalRefs mem regs rs == some [xs])
    for j in [:3] do
      let changed := xs.modify j (· + 1)
      require "changed cell" (!check version p d args {e with writes := changed} &&
        !check version p d args {e with outputs := [(k.id,changed)]})
      require "write" (mem regs.ap == xs[j]?)
      let wrong := fun i => if i == regs.ap then (mem i).map (· + 1) else mem i
      require "wrong destination" (V1.Automatic.hop wrong regs).isNone
      let some step := V1.Automatic.hop mem regs | throw (failure "VM step refused")
      regs := step.val
      require "register transition" (regs == MathStore.state 3 (j+1))
    require "exit" (regs.pc == c.size && evalRefs mem regs rs == some [xs])

private def program (path : String) : IO Unit := do
  let p ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path) >>= V1.Sierra.parse)
  let some (V1.SStmt.invoke id _ _) := p.stmts[20]? | throw (failure "statement 20")
  let some d := p.libfuncs.lookup id | throw (failure "declaration")
  let some k := resolve p d | throw (failure s!"missing result rule in {path}")
  require "wrong operation" (p.implFor d ctx == some .storeTemp &&
    (HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val == some version &&
    (HairyCairoChecker.Math.Store.resolve p d).isNone)
  malformed p d k
  movement p d k
  IO.println s!"{version} both physical result arms at statement 20 in {path}"

run_cmd do
  for decl in [``complete,``permissions,``no_structural,``automatic,``binding,``evaluator,``check_casm,``domain_iff,
      ``active_iff,``post_iff,``failure_family,``success_init,``failure_init] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

/-- Require both pinned references when requested and optionally check native pairs. -/
def main (args : List String) : IO Unit := do
  program "../conformance/corpus/felt_arith/program.sierra.json"
  let latest := "../build/targets/2.22.0/corpus/felt_arith/program.sierra.json"
  if !args.isEmpty || (← System.FilePath.pathExists latest) then program latest
  match args with
  | [] | ["--require-latest"] => pure ()
  | ["--require-latest","--native",legacy,current] => program legacy; program current
  | _ => throw (failure "invalid options")
