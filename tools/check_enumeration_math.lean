import HairyCairoChecker.Math.Coverage

/-! Concrete enum declarations in both releases, including noncanonical claims. -/

open HairyCairoSpec HairyCairoSpec.Math.Enumeration HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.Math.Enumeration

private def fail (s : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] enum operation: {s}"

private def require (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (fail label)

private def ctx : V1.ImplCtx := {align := 0, outs := [], code := fun _ => [17,44,21]}

private def arg (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def value (sign : Int) (limbs : List Nat) : Lean.Json :=
  Lean.Json.mkObj [("Value", .arr #[Lean.toJson sign, Lean.toJson limbs])]

private def load (folder fixture : String) : IO V1.Sierra := do
  let raw ← IO.FS.readFile (folder ++ "/" ++ fixture ++ "/program.sierra.json")
  IO.ofExcept (V1.Sierra.parse (← IO.ofExcept (Lean.Json.parse raw)))

private def typeOf (p : V1.Sierra) (ty : String) (widths : List Nat) : IO Nat := do
  let [id] := p.types.filterMap (fun (n,t) => do
    guard (p.enumVariants n == some widths)
    let a ← t.args[1]? >>= V1.typeArg
    guard ((← p.types.lookup a).generic == ty)
    return n) | throw (fail s!"expected one enum of {ty} with widths {widths}")
  return id

private def find (p : V1.Sierra) (id : Nat) (name : String) (sel : Option Int := none) :
    IO V1.Decl := do
  let [(_,d)] := p.libfuncs.filter (fun (_,d) => d.generic == name &&
    d.args.head?.bind V1.typeArg == some id && d.args[1]?.bind V1.valueArg == sel)
    | throw (fail s!"expected one {name}<{id},{sel}>")
  return d

private def reported (p : V1.Sierra) (d : V1.Decl) : Option String :=
  (HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val

/-- The typed resolver refuses, and neither the typed nor the raw dispatch
version is reported. -/
private def rejected (why : String) (p : V1.Sierra) (d : V1.Decl) : IO Unit :=
  require s!"accepted {d.generic}: {why}" ((resolve p d ctx).isNone && reported p d != some version &&
    reported p d != some HairyCairoChecker.Math.Dispatch.version)

/-- Outside the typed domain, but admitted by the receipt-free dispatch
family. The row must have that family's version, never the typed one. -/
private def raw (why : String) (p : V1.Sierra) (d : V1.Decl) : IO Unit :=
  require s!"raw dispatch {d.generic}: {why}" ((resolve p d ctx).isNone &&
    (HairyCairoChecker.Math.Layout.resolve HairyCairoChecker.Math.Dispatch.family p d ctx).isSome &&
    reported p d == some HairyCairoChecker.Math.Dispatch.version && HairyCairoChecker.Math.Dispatch.version != version)

private def trial (p : V1.Sierra) (d : V1.Decl) (x : Packet Felt)
    (branch : Nat) (out : Packet Felt) (steps : Nat) (bad : List Sierra.Value) : IO Unit := do
  let some s := resolve p d ctx | throw (fail s!"unresolved {d.generic} on {x.1}")
  let some r := V1.Automatic.ruleFor p d (impl ctx s) | throw (fail "missing interpreter")
  let e : Effect Felt := ⟨branch,out,steps⟩
  let ok := check version p d ctx
  let label := s!"{d.generic}<{s.layout.id}> branch {branch}"
  require label (ok [x] e && s.inputId == x.1 && p.implFor d ctx == some (impl ctx s) &&
    r.eval [x.2] == (branch,[out.2]) &&
    Executable.run ⟨fun _ => none,0⟩ 0 (impl ctx s) [x.2] == some (branch,[out.2]) &&
    (HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val == some version)
  -- Evaluate the actual output expressions at the independently expected
  -- final PC for a constructor, a fallthrough or the taken jump.
  let body := if steps == 0 then x.2 else x.2.tail
  let mem := MathEnumeration.image (branch == 1) body
  let start := MathEnumeration.start body.length
  let refs := MathEnumeration.refs s.op body.length
  let some c := (impl ctx s).build 1000 refs | throw (fail label)
  let some br := c.branches[branch]? | throw (fail label)
  let pc := if steps == 0 then 0 else if branch == 0 then 2 else 1000
  require s!"{label} CASM" (c.size == 2 * steps && c.code.length == steps &&
    c.branches.length == 1 + steps && c.rcUses == 0 && br.apChange == 0 &&
    br.steps.eval mem start == steps && br.exit.pc start.pc c.size == pc &&
    evalRefs mem start refs == some [x.2] &&
    evalRefs mem {start with pc} br.outs == some [out.2])
  require s!"{label} stale version" (!check "hc-math/enum/v0" p d ctx [x] e)
  for xs in [[],[x,x],[(x.1+1,x.2)],[(x.1,x.2 ++ [0])]] do
    require s!"{label} wrong input id or arity" (expected version p d ctx xs).isNone
  for v in bad do
    require s!"{label} invalid cells {repr v}" (expected version p d ctx [(x.1,v)]).isNone
  for wrong in [{e with branch := 1 - branch}, {e with steps := steps+1},
      {e with output := (out.1+1,out.2)}, {e with output := (out.1,0 :: out.2)}] do
    require s!"{label} wrong claim" (!ok [x] wrong)
  for i in List.range out.2.length do
    let wrong := out.2.set i (out.2.getD i 0 + 1)
    require s!"{label} changed selector, padding or payload" (!ok [x] {e with output := (out.1,wrong)})

private def ordinary (p : V1.Sierra) (ty : String) (matchId : String)
    (v : Sierra.Value) (invalid : List Sierra.Value) : IO Unit := do
  let n ← typeOf p ty [v.length,0]
  let some d := p.types.lookup n | throw (fail "missing enum")
  let some [a,b] := (d.args.drop 1).mapM V1.typeArg | throw (fail "variants")
  let data ← find p n "enum_init" (some 0)
  let unit ← find p n "enum_init" (some 1)
  let choose ← find p n matchId
  trial p data (a,v) 0 (n,0 :: v) 0 invalid
  trial p unit (b,[]) 0 (n,1 :: List.replicate v.length 0) 0 [[1]]
  let bad := [[],2 :: v, Felt.ofInt (-1) :: v] ++
    invalid.map (0 :: ·) ++ invalid.map (1 :: ·)
  trial p choose (n,0 :: v) 0 (a,v) 1 bad
  -- Do not silently shrink the input domain to zero inactive padding.
  trial p choose (n,1 :: v) 1 (b,[]) 1 bad
  for short in [V1.Decl.mk "enum_init" [arg n], ⟨matchId,[arg n,value 0 []]⟩,
      ⟨"enum_snapshot_match",[arg n]⟩, ⟨"enum_boxed_match",[arg n]⟩] do
    rejected "wrong arity or operation" p short
  for index in [value 1 [2], value (-1) [1], value 0 [1], value 1 [0],
      value 1 [1,0], value 1 [2^32],
      Lean.Json.mkObj [("Value",.arr #[.num 0,.arr #[]]),("Type",.null)]] do
    rejected "invalid selector" p ⟨"enum_init",[arg n,index]⟩
  for q in [{p with declared := [(a,[true,false,false,false])]}, {p with sizes := []},
      {p with types := (n,d) :: p.types}, {p with types := (17000000,d) :: p.types},
      {p with types := p.types.map fun (i,t) =>
        (i,if i == n then {d with args := d.args.set 0 .null} else t)}] do
    rejected "wrong nominal shape" q choose
    rejected "wrong nominal shape" q data

private def special (p : V1.Sierra) (v : Sierra.Value) (out : Sierra.Value) (modern : Bool) : IO Unit := do
  let n ← typeOf p "Struct" [v.length,2]
  let some d := p.types.lookup n | throw (fail "missing enum")
  let some [a,err] := (d.args.drop 1).mapM V1.typeArg | throw (fail "missing data arm")
  let init ← find p n "enum_init" (some 0)
  trial p init (a,v) 0 (n,out) 0 [v ++ [0]]
  rejected "result cannot be an input" p ⟨"enum_match",[arg n]⟩
  -- Raw dispatch needs the program's own unique declaration of this key.
  let declared := p.libfuncs.any fun (_,d) =>
    d.generic == "enum_match_v2" && d.args.head?.bind V1.typeArg == some n
  (if modern && declared then raw else rejected) "result cannot be a v2 input" p ⟨"enum_match_v2",[arg n]⟩
  rejected "error construction" p ⟨"enum_init",[arg n,value 1 [1]]⟩
  let some q := p.types.lookup err | throw (fail "missing error ABI")
  let some [marker,array] := (q.args.drop 1).mapM V1.typeArg | throw (fail "missing markers")
  for id in [n,err,marker,array] do
    rejected "forged flags in result tree" {p with declared := [(id,[false,true,true,false])]} init
  let broken := p.types.map fun (i,t) =>
    (i,if i == marker then {t with args := [.null]} else t)
  rejected "invalid error marker" {p with types := broken} init

private def profile (folder matchId : String) : IO Unit := do
  let p ← load folder "sint_ops"
  ordinary p "Struct" matchId [] []
  ordinary p "i8" matchId [Felt.ofInt (-128)] [[128],[Felt.ofInt (-129)]]
  let modern := matchId == "enum_match_v2"
  special (← load folder "sn_events") [] [0,0,0] modern
  special (← load folder "felt_arith") [17] [0,0,17] modern
  special (← load folder "u256_math") [13,27] [0,13,27] modern
  let multi ← load folder "enum_payloads"
  let n ← typeOf multi "u64" [1,0,0,1]
  rejected "long match" multi (← find multi n matchId)
  rejected "long constructor" multi (← find multi n "enum_init" (some 0))
  IO.println s!"{version} passed {matchId}, ordinary tags, result-only padding and refusals in {folder}."

/-- Run against both pinned releases when built. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (fail "expected --require-latest or no option")
  profile "../conformance/corpus" "enum_match"
  let latest := "../build/targets/2.22.0/corpus"
  if args == ["--require-latest"] || (← System.FilePath.pathExists latest) then profile latest "enum_match_v2"
