import HairyCairoChecker.Math.Coverage

/-! Declaration, nominal field order and physical reference controls for product operations. -/

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Math.Struct HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.Math.Struct
open HairyCairoSpec.Refine.TypedFlow

private def failure (message : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] product: {message}"

private def require (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (failure label)

private def ctx : V1.ImplCtx := { align := 17, outs := [], code := fun _ => [100] }

private def typeId (i : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson i)])]

private def decl (op : Op) (id : Nat) : V1.Decl := ⟨name op, [typeId id]⟩

private def sample : Cell → Felt
  | .positive lo _ _ _ | .nonpositive lo _ _ _ => Felt.ofInt lo
  | .bit | .zero => 0
  | _ => 1

private def program (ts : List (Nat × V1.Decl)) : V1.Sierra :=
  { types := ts, libfuncs := [], stmts := #[], funcs := []
    sizes := Sierra.typeSizes (ts.map fun (i,t) => ⟨i, t.generic, t.args.map V1.typeArgOf⟩) }

private def tag (id : Nat) := Lean.Json.mkObj [
  ("UserType", Lean.Json.mkObj [("id", Lean.toJson [id])])]

private def exercise (p : V1.Sierra) (d : V1.Decl) (k : Signature) (ms : List (Packet Felt)) : IO Unit := do
  let args := input k.op k.layout ms
  let result := answer k.op k.layout ms
  let xs := args.map Prod.snd
  let ys := result.outputs.map Prod.snd
  let expected := (0,ys)
  require "nominal tags" (args.map Prod.fst == k.inputIds && result.outputs.map Prod.fst == k.outputIds)
  require "wrong selected builder" (p.implFor d ctx == some k.impl)
  require "typed product" (check version p d args result)
  let some rule := V1.Automatic.ruleFor p d k.impl | throw (failure "missing automatic rule")
  require "automatic rule" (rule.eval xs == expected)
  require "executable selection" (Executable.run ⟨fun _ => none, 10⟩ 8 k.impl xs == some expected)
  let rs := MathStruct.operands k.op k.widths
  let state := MathStruct.state k.widths.sum
  let mem := MathStruct.image (ms.map Prod.snd).flatten
  let some c := k.impl.build 19 rs | throw (failure "builder refused reference partition")
  let [br] := c.branches | throw (failure "wrong number of branches")
  require "physical operand cells" (evalRefs mem state rs == some xs)
  require "physical result cells" (evalRefs mem state br.outs == some ys)
  require "changed reference sequence" (br.outs.flatten == rs.flatten)
  require "builder effects" (c == MathStruct.fragment k.op k.widths && c.code.isEmpty &&
    br.apChange == 0 && br.steps.eval mem state == 0 && c.rcUses == 0 && c.rcBase.isNone)
  require "changed nominal result" (!check version p d args {result with outputs := result.outputs ++ [(k.id,[])]})
  require "extra operand" ((predict p d (args ++ [(k.id,[])])).isNone)

private def layout : List (Nat × V1.Decl) :=
  [(2, ⟨"u8",[]⟩), (3, ⟨"NonZero",[typeId 2]⟩), (4, ⟨"RangeCheck",[]⟩),
   (5, ⟨"GasBuiltin",[]⟩), (6, ⟨"U128MulGuarantee",[]⟩),
   (10, ⟨"Struct",[tag 8]⟩), (11, ⟨"Struct",[tag 9]⟩),
   (12, ⟨"Struct",[tag 10,typeId 2,typeId 3]⟩),
   (13, ⟨"Struct",[tag 11,typeId 2,typeId 3]⟩),
   (14, ⟨"Struct",[tag 20,typeId 10,typeId 11,typeId 10]⟩),
   (15, ⟨"Struct",[tag 21,typeId 10,typeId 12,typeId 11,typeId 2,typeId 2,typeId 10]⟩),
   (16, ⟨"Struct",[tag 22,typeId 4,typeId 5,typeId 11]⟩),
   (17, ⟨"Struct",[tag 23,typeId 16,typeId 2]⟩),
   (18, ⟨"Struct",[tag 24,typeId 6]⟩),
   (19, ⟨"Struct",[tag 25,typeId 99]⟩),
   (20, ⟨"Struct",[tag 26,typeId 20]⟩),
   (21, ⟨"Struct",[tag 27,typeId 2,typeId 2]⟩)]

private def positive (p : V1.Sierra) (id : Nat) (ms : List (Packet Felt))
    (cells : List Felt) (copy : Bool) : IO Unit := do
  let block := [(id,cells)]
  for op in [Op.pack,.unpack,.snapshot] do
    let d := decl op id
    if op == .snapshot && !copy then
      require "wrapped snapshot cannot reuse linear values" (resolve p d).isNone
      continue
    let some k := resolve p d | throw (failure s!"missing {name op} {id}")
    require "incorrect nominal specialization" (k.id == id && k.layout.copy == copy &&
      k.layout.fields == ms.map stamp)
    exercise p d k ms
    let args := if op == .pack then ms else block
    let outs := if op == .pack then block else ms
    let e : Effect Felt := ⟨0, outs, [], 0, 0⟩
    require "independent expected effect" (check version p d args e)
    require "rule alias" (!check "hc-math/struct/v0" p d args e)
    for bad in [{e with branch := 1}, {e with writes := [0]}, {e with advance := 1},
        {e with steps := 1}, {e with outputs := outs ++ [(id,[])]}] do
      require "changed product effect" (!check version p d args bad)
    for i in List.range args.length do
      let (n,xs) := args[i]!
      for bad in [args.eraseIdx i, args.set i (n+1,xs), args.set i (n,xs ++ [0])] do
        require "changed packet shape" (predict p d bad).isNone
    for i in List.range outs.length do
      let (n,xs) := outs[i]!
      for bad in [outs.eraseIdx i, outs.set i (n+1,xs), outs.set i (n,xs ++ [0])] do
        require "changed result packet" (!check version p d args {e with outputs := bad})

private def controls : IO Unit := do
  let p := program layout
  positive p 10 [] [] true
  positive p 12 [(2,[37]),(3,[255])] [37,255] true
  positive p 14 [(10,[]),(11,[]),(10,[])] [] true
  let nested := [(10,[]),(12,[11,12]),(11,[]),(2,[13]),(2,[14]),(10,[])]
  positive p 15 nested [11,12,13,14] true
  positive p 16 [(4,[300]),(5,[2^64-1]),(11,[])] [300,2^64-1] false
  positive p 17 [(16,[29,1]),(2,[19])] [29,1,19] false
  positive p 21 [(2,[7]),(2,[8])] [7,8] true
  let construct := decl .pack 15
  let destruct := decl .unpack 15
  for bad in [nested.set 1 (13,[11,12]),nested.set 1 (12,[11,0]),nested.set 4 (2,[256]),
      nested.set 0 (11,[]),nested.set 1 (12,[11]) |>.set 3 (2,[12,13])] do
    require "invalid nominal field, width or value" (predict p construct bad).isNone
  for bad in [[11,0,13,14],[11,12,256,14],[11,12,13],[11,12,13,14,0]] do
    require "invalid product length or value" (predict p destruct [(15,bad)]).isNone
  require "changed field ordering" (!check version p destruct [(15,[11,12,13,14])]
    ⟨0,nested.set 3 (2,[14]) |>.set 4 (2,[13]),[],0,0⟩)
  let copy := [true,true,true,false]
  let linear := [true,false,false,false]
  for op in [Op.pack,.unpack,.snapshot] do
    for id in [2,6,18,19,20,99,2^64] do
      require "opaque, cyclic, absent or non-struct declaration" (resolve p (decl op id)).isNone
    for d in [V1.Decl.mk (name op) [], ⟨name op,[typeId 15,typeId 15]⟩,
        ⟨name op,[.null]⟩, ⟨name op,[(typeId 15).setObjVal! "Value" .null]⟩,
        ⟨"struct_boxed_deconstruct",[typeId 15]⟩] do
      require "alias or ambiguous generic parameter" (resolve p d).isNone
    for bad in [{p with types := (15,⟨"u8",[]⟩) :: layout},
        {p with declared := [(15,linear)]}, {p with declared := [(10,copy)]},
        {p with declared := [(3,linear)]}, {p with declared := [(15,copy),(15,linear)]},
        {p with sizes := (15,⟨4,true⟩) :: p.sizes},
        {p with sizes := p.sizes.map fun (i,s) => (i,if i == 12 then ⟨1,true⟩ else s)},
        {p with sizes := p.sizes.map fun (i,s) => (i,if i == 10 then ⟨0,false⟩ else s)},
        program (layout ++ [(83, ⟨"Struct",[tag 10,typeId 2,typeId 3]⟩)])] do
      require "bad identity, layout or permissions" (resolve bad (decl op 15)).isNone
    for bad in [(16,copy),(17,copy),(4,copy),(5,copy)] do
      require "forged linear metadata" (resolve {p with declared := [bad]} (decl op 17)).isNone
    for malformed in [[typeId 2], [tag 0], [tag 8,tag 2],
                        [tag 8,(typeId 2).setObjVal! "Value" .null]] do
      let q := program (layout ++ [(90, ⟨"Struct",malformed⟩)])
      require "invalid member or user tag" (resolve q (decl op 90)).isNone
  let s : Layout := ⟨16,[(4,1),(5,1),(11,0)],false⟩
  require "independent snapshot permission" (run .snapshot s [(16,[5,6])]).isNone
  let rs : List RefExpr := [[],[.imm 7,.deref ⟨.ap,-1⟩],[],[.imm 8],[.imm 9],[]]
  let some build := Impl.structConstruct.build 40 rs | throw (failure "deferred pack")
  require "deferred reference order" (build == MathStruct.empty [rs.flatten])
  let split := Impl.structDeconstruct [0,2,0,1,1,0]
  require "deferred split order" (split.build 40 [rs.flatten] == some (MathStruct.empty rs))
  require "extra split cell" (split.build 40 [rs.flatten ++ [.imm 0]]).isNone
  require "missing split cell" (split.build 40 [rs.flatten.drop 1]).isNone

private def profile (folder : String) (op : Op) (expected : List Nat) : IO Unit := do
  let mut programs := 0
  let mut decls := 0
  let mut covered := 0
  let mut calls := 0
  let mut ok := 0
  let mut empty := 0
  let mut emptyMembers := 0
  for f in ← System.FilePath.readDir folder do
    let path := f.path / "program.sierra.json"
    if !(← path.pathExists) then continue
    programs := programs + 1
    let p ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path) >>= V1.Sierra.parse)
    for (id,d) in p.libfuncs do
      if d.generic != name op then continue
      let sites := p.stmts.foldl (fun a st => match st with
        | .invoke lf _ _ => if lf == id then a + 1 else a
        | _ => a) 0
      decls := decls + 1
      calls := calls + sites
      let rule := (HairyCairoChecker.Math.Coverage.classify p d ctx).map Subtype.val
      let some k := resolve p d | do
        require "no fallback rule for missing specialization" rule.isNone
        continue
      require "wrong rule selected" (rule == some version && k.op == op)
      covered := covered + 1
      ok := ok + sites
      if k.widths.isEmpty then empty := empty + 1
      if k.widths.contains 0 then emptyMembers := emptyMembers + 1
      let ms := k.fields.map fun m => (m.id, m.ty.cells.map sample)
      exercise p d k ms
  require "program count" (programs == 100)
  require "exact specialization counts" ([covered, decls, ok, calls, empty, emptyMembers] == expected)
  IO.println s!"{version} {name op} in {folder}: {covered}/{decls} declarations, {ok}/{calls} invocations, {empty} units, {emptyMembers} with zero-width members"

/-- Replay both profiles, and require the current corpus when requested. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (failure "invalid arguments")
  controls
  let latest := "../build/targets/2.22.0/corpus"
  let fixtures := [(Op.pack,[354,553,853,1405,137,14],[353,552,850,1402,137,14]),
                   (Op.unpack,[121,239,276,471,0,12],[120,238,268,463,0,12]),
                   (Op.snapshot,[0,4,0,6,0,0],[0,4,0,6,0,0])]
  for (op, older, current) in fixtures do
    profile "../conformance/corpus" op older
    if args == ["--require-latest"] || (← System.FilePath.pathExists latest) then profile latest op current
