import HairyCairoSpec.Refine.MathArrayTrace
import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.SierraCasm.AutomaticRun
import Lean

/-! Raw arrays, physical storage and reservation controls on both pinned profiles. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoSpec.Math.Array HairyCairoSpec.Refine.MathArray
open HairyCairoChecker HairyCairoChecker.Math.Array

private def failure (s : String) := IO.userError s!"[OBL-LF-REFINE] field arrays: {s}"

private def require (s : String) (ok : Bool) : IO Unit :=
  unless ok do throw (failure s)

private def ctx : V1.ImplCtx := {align := 0, outs := [], code := fun _ => []}

private def typeId (i : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson i)])]

private def rejected (p : V1.Sierra) (d : V1.Decl) (why : String) : IO Unit :=
  require ("accepted " ++ why) ((resolve p d).isNone &&
    (HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val != some version)

private def malformed (p : V1.Sierra) (d : V1.Decl) (k : Signature) : IO Unit := do
  let replace := fun i x => {p with types := p.types.map fun (n,t) => (n,if i == n then x else t)}
  for args in [[],[typeId k.array],[typeId k.field,typeId k.array],[typeId (2^64)]] do
    rejected p {d with args} "argument"
  rejected p {d with generic := "array_pop_front"} "operation"
  rejected (replace k.field ⟨"u128",[]⟩) d "non-field element"
  rejected (replace k.array ⟨"Struct",[typeId k.field]⟩) d "incorrect descriptor"
  rejected (replace k.array ⟨"Array",[typeId k.array]⟩) d "incorrect element"
  for id in [k.field,k.array] do
    let some t := p.types.lookup id | throw (failure "type")
    let some l := p.sizes.lookup id | throw (failure "size")
    let some f := p.declared.lookup id | throw (failure "flags")
    rejected {p with types := (id,t) :: p.types} d "duplicate type id"
    rejected {p with types := (2^64-1,t) :: p.types} d "alias"
    rejected {p with sizes := (id,l) :: p.sizes} d "duplicate size"
    rejected {p with declared := (id,f) :: p.declared} d "duplicate flags"
    let flags := p.declared.filter (·.1 != id)
    rejected {p with declared := flags} d "missing properties"
    for j in [:4] do
      rejected {p with declared := (id,f.modify j (!·)) :: flags} d "false properties"
    for wrong in [{l with size := l.size+1}, {l with storable := false}] do
      rejected {p with sizes := (id,wrong) :: p.sizes.filter (·.1 != id)} d "wrong size"
  require "ordinary array" (V1.Automatic.domain p k.array).isNone
  for (name,i) in [("drop",Impl.drop),("dup",.dup),("snapshot_take",.dup)] do
    let wrong := V1.Decl.mk name [typeId k.array]
    require "unauthorized reuse" ((V1.Automatic.ruleFor p wrong i).isNone &&
      (HairyCairoChecker.Math.Structural.resolve p wrong ctx).isNone)

private def probe (p : V1.Sierra) (d : V1.Decl) (k : Signature) (q : Case) : IO Unit := do
  let e := q.answer
  let xs := arguments k q
  let accept := check version p d q.choice xs k.array
  require "prediction" (accept e && p.implFor d ctx == some (impl q.op))
  require "evaluator" (Executable.run ⟨fun _ => none,0⟩ q.choice (impl q.op)
    (xs.map Prod.snd) == some (0,e.outputs))
  require "version and return type" (!check "wrong" p d q.choice xs k.array e &&
    !check version p d q.choice xs k.field e)
  for bad in [{e with branch := 1},{e with words := 0},{e with advance := e.advance+1},
      {e with steps := 0},{e with outputs := []},{e with outputs := e.outputs ++ e.outputs}] do
    require "altered effect" (!accept bad)
  for j in [:2] do
    require "changed endpoint" (!accept {e with outputs := e.outputs.map (·.modify j (·+1))})
  match q with
  | .allocate a =>
    require "missing pointer choice or extra operand" (!check version p d (a+1) [] k.array e &&
      (predict p d a [(k.field,[a])]).isNone)
  | .append a b x =>
    require "append should ignore hint" (check version p d 42 xs k.array e)
    for wrong in [[],xs.reverse,xs ++ xs,[(k.array,[a]),(k.field,[x])],
        [(k.field,[a,b]),(k.array,[x])],[(k.array,[a,b]),(k.field,[])],
        [(k.array,[a,b]),(k.field,[x,x])]] do
      require "malformed append" (predict p d 0 wrong).isNone

private def profile (folder : String) : IO Unit := do
  let mut programs := 0
  let mut alloc := (0,0,0,0)
  let mut push := (0,0,0,0)
  let max := Felt.ofNat' (PRIME-1)
  for f in ← System.FilePath.readDir folder do
    let path := f.path / "program.sierra.json"
    if !(← path.pathExists) then continue
    let p ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path) >>= V1.Sierra.parse)
    programs := programs + 1
    for (id,d) in p.libfuncs do
      if !["array_new","array_append"].contains d.generic then continue
      let count := p.stmts.foldl (fun n st => match st with
        | .invoke lf _ _ => if lf == id then n+1 else n
        | _ => n) 0
      let spec := resolve p d
      let rule := (HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val
      -- The exact felt252 rule keeps its rows. Every other element is covered by
      -- the width-generic family alone, under that family's own version.
      require "coverage drift" (rule == some (if spec.isSome then version else HairyCairoChecker.Math.ArrayBuild.version))
      require "family drift" ((HairyCairoChecker.Math.Coverage.classifyWith {rules := ["arrayBuild"]} p d ctx).map
        Subtype.val == spec.map (fun _ => version))
      if spec.isNone then
        let some id := (d.args.mapM V1.typeArg).bind List.head? | throw (failure "element type")
        let wide := {p with sizes := p.sizes.map fun (n,s) => (n,if n == id then {s with size := 0} else s)}
        let lie := {p with declared := p.declared.map fun (n,f) => (n,if n == id then f.map (!·) else f)}
        for q in [wide,lie,{p with sizes := []},{p with types := p.types ++ p.types}] do
          require "forged element accepted" (HairyCairoChecker.Math.Layout.resolve HairyCairoChecker.Math.ArrayBuild.family q d ctx).isNone
      let field := (d.args.mapM V1.typeArg).any fun args => args.any fun n => V1.plainType p n "felt252"
      require "wrong domain" (spec.isSome == field)
      let add := fun (t,u,v,w) => (t+1,u+count,v+(if field then 1 else 0),w+(if field then count else 0))
      if d.generic == "array_new" then alloc := add alloc else push := add push
      let some k := spec | continue
      if f.fileName == "panic_path" then malformed p d k
      let cases : List Case := match k.op with
        | .allocate => [.allocate 0,.allocate 16,.allocate max]
        | .append => [.append 0 0 0,.append 19 21 17,.append max max 0,.append 92 0 max]
      for q in cases do probe p d k q
  require "profile" (programs == 100 && alloc == (106,155,78,116) && push == (105,379,78,213))
  IO.println s!"{version} in {folder}: 116/155 allocations, 213/379 appends"

private def oneStep (m : Memory) (s t : Registers) : Bool :=
  (V1.Automatic.hop m s).any (·.val == t)

private def raw : IO Unit := do
  let max := Felt.ofNat' (PRIME-1)
  for p in ([0,2,14,15,16,17,32,max] : List Felt) do
    let high := decide (p.val < 15)
    let mem := image high p p 42 (write (fun _ => none) p.val 42)
    require "raw frame" (oneStep mem (start high) (middle high) &&
      oneStep mem (middle high) (finish high) && unwrapped (refs true) mem (middle high))
    let wrong := write mem p.val 43
    require "wrong physical value" (V1.Automatic.hop wrong (middle high)).isNone
  -- The operand computes zero in the field, but the instruction uses the
  -- actual natural address PRIME. The owned proof must refuse this case.
  let rs : List RefExpr :=
    [[.deref ⟨.fp,-4⟩,.binOp .add ⟨.ap,-1⟩ (.imm 1)],[.deref ⟨.fp,-3⟩]]
  let some c := arrayAppendImpl rs | throw (failure "buffered append")
  let mem := image false 16 max 42 (write (fun _ => none) PRIME 42)
  let mem := write (write mem 0 42) 2 (Felt.ofInt ((wordsOf c.code).headD 0))
  require "wrapped physical address" (evalRefs mem (middle false) rs == some [[16,0],[42]] &&
    destination rs mem (middle false) == some PRIME && !unwrapped rs mem (middle false) &&
    oneStep mem (middle false) (finish false) &&
    (V1.Automatic.hop (write mem PRIME 43) (middle false)).isNone)
  require "natural domains" ((run modulus .allocate []).isNone && (run 0 .append [[0,modulus],[1]]).isNone &&
    (run 0 .append [[0,0],[modulus]]).isNone && (run 0 .append [[modulus,0],[1]]).isNone)

private def ownership : IO Unit := do
  let a : Felt := 32
  let noneTaken := fun _ : Nat => false
  for n in [0,1,2,8,257] do
    let xs := (List.range n).map (fun j => Felt.ofNat' (j+10))
    let e := a.val+n
    let cap := n+3
    let old := write (initial a xs) 23 91
    let now := write old e 42
    let mem := image false a (Felt.ofNat' e) 42 now
    require "ownership and linearity" (owned cap old noneTaken a.val cap xs &&
      owned cap now noneTaken a.val cap (xs ++ [42]) && !owned cap now noneTaken a.val cap xs &&
      mem 23 == some 91 && mem e == some 42 && oneStep mem (middle false) (finish false))
    for i in [:n] do require "lost existing cell" (mem (a.val+i) == xs[i]?)
    require "reservation conflict or invalid bound" (!owned cap old (· == e+1) a.val cap xs &&
      !owned cap (write old (e+2) 99) noneTaken a.val cap xs &&
      !owned (cap-1) old noneTaken a.val cap xs && !owned cap old noneTaken a.val 0 xs)
  let empty : Memory := fun _ => none
  require "end wrap" (!owned 1 empty noneTaken (PRIME-1) 1 [] &&
    owned 1 empty noneTaken (PRIME-2) 1 [])

  let ok := MathArray.Trace.permit 3 empty noneTaken 16 3
  require "composed reservation exhausted" (ok [] && ok [0,1,2] && !ok [0,1,2,3])
  require "composed reservation budget" (!MathArray.Trace.permit 2 empty noneTaken 16 3 [0])
  require "aliased tail of reservation" (!MathArray.Trace.permit 3 empty (· == 18) 16 3 [0])
  require "assigned tail of reservation"
    (!MathArray.Trace.permit 3 (write empty 18 0) noneTaken 16 3 [0])
  require "one-past-end wrap"
    (!MathArray.Trace.permit 1 empty noneTaken (Felt.ofNat' (PRIME-1)) 1 [0])

run_cmd do
  for decl in [``certified,``permissions,``evaluator,``check_casm,``allocation,``all_exits,
      ``MathArray.model,``allocation_iff,``MathArray.append_iff,``realized,``owned_iff,``fresh_iff,
      ``new_owned,``append_owned,``one_owned,``Exact.owned,``Appended.contents,``reserve,
      ``MathArray.Trace.establish,``MathArray.Trace.one,``MathArray.Trace.Settled.contents,
      ``MathArray.Trace.Settled.no_reuse] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

/-- Check both pinned releases whenever available or required. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (failure "invalid options")
  raw
  ownership
  profile "../conformance/corpus"
  let latest := "../build/targets/2.22.0/corpus"
  if !args.isEmpty || (← System.FilePath.pathExists latest) then profile latest
