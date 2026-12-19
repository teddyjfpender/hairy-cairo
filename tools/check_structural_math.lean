import HairyCairoChecker.Math.Coverage

/-! Pinned declarations, exact type ids and negative controls for structural operations. -/

open HairyCairoSpec HairyCairoSpec.Math.Structural HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.Math.Structural

private def fail (s : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] structural operation: {s}"

private def require (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (fail label)

private def ctx : V1.ImplCtx := { align := 0, outs := [], code := fun _ => [] }

private def arg (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def table : List (String × Op × Nat) :=
  [("drop", .drop, 0), ("dup", .dup, 2), ("rename", .rename, 1)]

private def rejected (reason : String) (p : V1.Sierra) (d : V1.Decl) : IO Unit := do
  require s!"accepted {d.generic} for {reason}" ((resolve p d ctx).isNone &&
    ((HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val != some version))

-- Counts and values here are supplied independently of the semantics.
private def trial (p : V1.Sierra) (d : V1.Decl) (id : Nat) (v : Sierra.Value)
    (bad : List Sierra.Value) : IO Unit := do
  let some (_,k,count) := table.find? (fun row => row.1 == d.generic) | throw (fail d.generic)
  let some s := resolve p d ctx | throw (fail s!"unresolved {d.generic}<{id}>")
  let some r := V1.Automatic.ruleFor p d (impl k) | throw (fail "missing interpreter")
  let label := s!"{d.generic}<{id}> {repr v}"
  let input := [(id,v)]
  let out := List.replicate count (id,v)
  let values := List.replicate count v
  let claim : Effect Felt := ⟨0,out⟩
  let here := check version p d ctx
  require label (s.id == id && s.op == k && s.ty.cells.length == v.length && here input claim &&
    p.implFor d ctx == some (impl k) && r.eval [v] == (0,values) &&
    Executable.run ⟨fun _ => none, 0⟩ 0 (impl k) [v] == some (0,values) &&
    (HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val == some version)
  let u := MathStructural.start v.length
  let mem := MathStructural.image v
  let some c := (impl k).build 1000 [MathStructural.slots v.length] | throw (fail label)
  let [branch] := c.branches | throw (fail "wrong exit count")
  require s!"{label} machine" (c.code.isEmpty && c.size == 0 && branch.apChange == 0 &&
    branch.steps == 0 && branch.exit == .fallthrough && c.rcUses == 0 &&
    evalRefs mem u branch.outs == some values)
  require s!"{label} stale rule" (!check "hc-math/structural/v0" p d ctx input claim)
  for wrong in [[], input ++ input, [(id+1,v)], [(id,v ++ [0])]] do
    require s!"{label} arity or input id" (expected version p d ctx wrong).isNone
  for x in bad do
    require s!"{label} illegal cells {repr x}" (expected version p d ctx [(id,x)]).isNone
  for wrong in [Effect.mk 1 out, ⟨0,out ++ input⟩, ⟨0,[(id+1,v)] ++ out.drop 1⟩,
      ⟨0,[(id,v ++ [0])] ++ out.drop 1⟩] do
    require s!"{label} wrong result" (!here input wrong)
  if count > 0 then
    require s!"{label} missing entire result" (!here input ⟨0,out.drop 1⟩)
    if v != v.reverse then
      require s!"{label} changed cell order" (!here input ⟨0,[(id,v.reverse)] ++ out.drop 1⟩)

private def load (folder fixture : String) : IO V1.Sierra := do
  let raw ← IO.FS.readFile (folder ++ "/" ++ fixture ++ "/program.sierra.json")
  IO.ofExcept (V1.Sierra.parse (← IO.ofExcept (Lean.Json.parse raw)))

private def find (p : V1.Sierra) (name ty : String) (size : Nat) : IO (V1.Decl × Nat) := do
  let [(d,n)] := p.libfuncs.filterMap (fun (_,d) => do
    guard (d.generic == name)
    let [n] ← d.args.mapM V1.typeArg | none
    guard ((← p.types.lookup n).generic == ty && p.typeSize n == some size)
    return (d,n)) | throw (fail s!"expected unique {name}<{ty}> with width {size}")
  return (d,n)

private def fixture (p : V1.Sierra) (name ty : String) (v : Sierra.Value)
    (bad : List Sierra.Value := []) : IO Unit := do
  let (d,n) ← find p name ty v.length
  trial p d n v bad


private def tag (n : Nat) : Lean.Json :=
  Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson [n])])]

private def make (types : List (Nat × V1.Decl)) : V1.Sierra :=
  { types := types, libfuncs := [], funcs := [], stmts := #[],
    sizes := Sierra.typeSizes (types.map fun (i,d) => ⟨i,d.generic,d.args.map V1.typeArgOf⟩) }

private def generated : IO Unit := do
  let pair := fun n => V1.Decl.mk "Struct" [tag n,arg 1,arg 1]
  let p := make [(1, ⟨"u8",[]⟩), (2, ⟨"Struct",[tag 87]⟩), (3, pair 88), (4, pair 89),
    (5, ⟨"RangeCheck",[]⟩), (6, ⟨"GasBuiltin",[]⟩), (7, ⟨"U128MulGuarantee",[]⟩),
    (8, ⟨"Struct",[tag 90,arg 5]⟩), (9, ⟨"Struct",[tag 91,arg 6]⟩),
    (10, ⟨"Struct",[tag 92,arg 9]⟩), (11, ⟨"Struct",[tag 93,arg 7]⟩),
    (12, ⟨"Struct",[tag 94,arg 3]⟩), (13, ⟨"Snapshot",[arg 1]⟩)]
  let typed := fun n => Lean.Json.mkObj [("id", Lean.toJson n)]
  let ambiguous := Lean.Json.mkObj [("Type",typed 1),("Value",.null)]
  let disguised := Lean.Json.mkObj [("Type",Lean.Json.mkObj [
    ("id", Lean.toJson 1),("debug_name",Lean.toJson "another name")])]
  let badFlags := fun id => {p with declared := [(id, [true,true,false,false])]}
  let malformed := fun a => make [(1,⟨"u8",[]⟩), (3, ⟨"Struct",[a,arg 1,arg 1]⟩)]
  for (op,_,count) in table do
    let dec := fun n => V1.Decl.mk op [arg n]
    trial p (dec 2) 2 [] [[0]]
    trial p (dec 3) 3 [255,1] [[256,1],[1,256],[],[0]]
    trial p (dec 12) 12 [9,7] [[9,256]]
    let xs := [(3,[1,2])]
    let ys := List.replicate count (3,[1,2])
    require "same-layout input of wrong type" (!check version p (dec 4) ctx xs ⟨0,ys⟩)
    if count > 0 then
      require "same-layout result of wrong type"
        (!check version p (dec 3) ctx xs ⟨0,ys.set 0 (4,[1,2])⟩)
    for n in [5,6,8,9,10] do
      if op == "rename" then
        trial p (dec n) n [19] [[],[19,19]]
        rejected "forged token permission" (badFlags (if n == 5 || n == 8 then 5 else 6)) (dec n)
      else rejected "cannot drop or copy a linear value" p (dec n)
    for n in [7,11,13,99,2^64] do
      rejected "unverified, snapshot or unknown" p (dec n)
    for args in [[], [arg 3,arg 4], [ambiguous], [.null]] do
      rejected "wrong generic arguments" p ⟨op,args⟩
    for q in [badFlags 3, badFlags 1, {p with sizes := []},
        {p with declared := [(1,[true,true,true,false]), (1,[true,true,true,false])]},
        {p with sizes := p.sizes.map fun (i,l) => (i, if i == 1 then ⟨1,false⟩ else l)},
        {p with sizes := (3,⟨2,true⟩) :: p.sizes},
        {p with types := (3, pair 89) :: p.types},
        {p with types := (15,⟨"Struct",[tag 88,disguised,arg 1]⟩) :: p.types},
        malformed .null, malformed (tag 0), malformed (tag (2^32))] do
      rejected "ambiguous declaration or invalid permissions" q (dec 3)
    rejected "non-immediate member with false flags" (badFlags 1) (dec 12)
  for alias in ["store_temp", "snapshot_take", "get_available_gas", "unknown"] do
    rejected "different operation" p ⟨alias,[arg 1]⟩

private def profile (folder : String) : IO Unit := do
  let tuples ← load folder "tuple_struct"
  fixture tuples "drop" "Struct" []
  let lo := Felt.ofInt (-(2^63))
  let hi := Felt.ofNat' (2^63 - 1)
  fixture tuples "dup" "Struct" [lo,hi] [[hi,hi+1],[lo-1,lo]]
  fixture tuples "drop" "Struct" [hi,lo]
  fixture tuples "rename" "i64" [lo] [[lo-1]]
  let wide ← load folder "u256_math"
  let top := Felt.ofNat' (2^128 - 1)
  fixture wide "dup" "NonZero" [0,top] [[0,0],[0,top+1],[top+1,1]]
  fixture wide "dup" "Struct" [0,0] [[0,top+1]]
  fixture wide "rename" "Enum" [1] [[2]]
  fixture (← load folder "u512_divmod") "drop" "Struct" [0,top,1,2] [[0,0,0,top+1]]
  let serde ← load folder "serde_roundtrip"
  fixture serde "rename" "Struct" []
  fixture serde "rename" "RangeCheck" [29]
  fixture serde "rename" "GasBuiltin" [31]
  for (name,ty,width) in [("drop","Array",2), ("dup","Snapshot",2)] do
    rejected ty serde (← find serde name ty width).1
  IO.println s!"{version} passed concrete zero-cell, aggregate, signed, NonZero and refusal controls in {folder}."

/-- Check the pinned corpus and the second release when built. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (fail "expected --require-latest or no option")
  generated
  profile "../conformance/corpus"
  let latest := "../build/targets/2.22.0/corpus"
  if args == ["--require-latest"] || (← System.FilePath.pathExists latest) then profile latest
