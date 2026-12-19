import HairyCairoChecker.Math.PairConstant

/-! Raw nominal, limb and result checks for the two-cell immediate rule.
Only the Sierra declarations and usage counts are read from each profile. -/

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.MathUnsigned
open HairyCairoChecker HairyCairoChecker.Math.PairConstant
open HairyCairoSpec.Math.PairConstant (version)

private def failure (message : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] pair Const: {message}"

private def require (message : String) (ok : Bool) : IO Unit :=
  unless ok do throw (failure message)

private def ctx : V1.ImplCtx := { align := 0, outs := [], code := fun _ => [] }

private def arg (i : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson i)])]

private def value (n : Int) : Lean.Json :=
  let chunks := (List.range 9).map fun j => (n.natAbs >>> (32*j)) % 2^32
  let digits := (chunks.reverse.dropWhile (· == 0)).reverse
  Lean.Json.mkObj [("Value", .arr #[Lean.toJson n.sign, Lean.toJson digits])]

-- Independent copy of the nominal tag expected in both profiles.
private def key : List Nat :=
  [1436093362, 3199161217, 137809529, 1090733744, 1992983881, 3635953396, 3091818690, 39726244]

private def user (limbs : List Nat) (debugName := "core::integer::u256") : Lean.Json :=
  Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson limbs),
    ("debug_name", .str debugName)])]

private def make (ts : List (Nat × V1.Decl)) : V1.Sierra :=
  { types := ts, libfuncs := [], funcs := [], stmts := #[],
    sizes := Sierra.typeSizes (ts.map fun (i, t) => ⟨i, t.generic, t.args.map V1.typeArgOf⟩) }

private def fixture (lo hi : Int) (wrapped : Bool) : V1.Sierra × V1.Decl × Signature :=
  let high := if lo == hi then 11 else 17
  let ts := [(3, V1.Decl.mk "u128" []), (7, ⟨"Struct", [user key, arg 3, arg 3]⟩),
    (11, ⟨"Const", [arg 3, value lo]⟩)]
  let ts := if high == 11 then ts else ts ++ [(17, ⟨"Const", [arg 3, value hi]⟩)]
  let ts := ts ++ [(22, V1.Decl.mk "Const" [arg 7, arg 11, arg high])]
  let extra := [(24, V1.Decl.mk "NonZero" [arg 7]), (27, ⟨"Const", [arg 24, arg 22]⟩)]
  let (outer, result, inner) := if wrapped then (27, 24, some 22) else (22, 7, none)
  (make (if wrapped then ts ++ extra else ts), ⟨"const_as_immediate", [arg outer]⟩,
    ⟨outer, result, inner, 7, 3, 11, high, lo, hi⟩)

private def exercise (p : V1.Sierra) (d : V1.Decl) (s : Signature) : IO Bool := do
  let x := Felt.ofNat' s.lo.toNat
  let y := Felt.ofNat' s.hi.toNat
  let a : Answer := ⟨0, [[x, y]]⟩
  let tag := s!"{s.lo} {s.hi} wrapped={s.inner.isSome}"
  require s!"{tag} declaration" (decide (resolve p d ctx = some s))
  require s!"{tag} scalar overlap" (Math.ScalarConstant.resolve p d ctx).isNone
  require s!"{tag} answer" (check version p d ctx [] a &&
    p.implFor d ctx == some (.constCells [s.lo, s.hi]) &&
    Executable.run ⟨fun _ => none, 0⟩ 0 (.constCells [s.lo, s.hi]) [] == some (0, a.outputs))
  require s!"{tag} branch" (!check version p d ctx [] ⟨1, a.outputs⟩)
  for ys in [[[x]], [[x], [y]], [[x, y, 0]], [[x+1, y]], [[x, y+1]]] do
    require s!"{tag} incorrect cells" (!check version p d ctx [] ⟨0, ys⟩)
  if x != y then require s!"{tag} reversed" (!check version p d ctx [] ⟨0, [[y, x]]⟩)
  require s!"{tag} argument supplied" (expected version p d ctx [[0]]).isNone
  for stale in ["hc-math/scalar-constant/v1", familyVersion] do
    require s!"{tag} wrong subrule" (expected stale p d ctx []).isNone
  if let some r := V1.Automatic.ruleFor p d (.constCells [s.lo, s.hi]) then
    require s!"{tag} typed mismatch" (automatic p d s && r.eval [] == (0, a.outputs))
    return true
  return false

private def boundaries : IO Unit := do
  let prime := (PRIME : Int)
  let values := [-prime-1, -1, 0, 1, 2^64-1, 2^64, 2^127, 2^128-1, 2^128, prime, prime+1]
  for lo in values do
    for hi in values do
      for wrapped in [false, true] do
        let (p, d, s) := fixture lo hi wrapped
        if 0 ≤ lo && lo < 2^128 && 0 ≤ hi && hi < 2^128 && (!wrapped || lo != 0 || hi != 0) then
          require "automatic boundary rule" (← exercise p d s)
        else
          require s!"out of range {lo} {hi} wrapped={wrapped}" (resolve p d ctx).isNone

private def replaceType (p : V1.Sierra) (id : Nat) (t : V1.Decl) : V1.Sierra :=
  {p with types := p.types.map fun (j, current) => (j, if j == id then t else current)}

private def malformed : IO Unit := do
  let (p, d, s) := fixture 0 3 true
  let cp := [true, true, true, false]
  let frozen := [false, false, false, false]
  let runtime (id : Nat) := [3, 7, 24].contains id
  let props := p.types.map fun (id, _) => (id, if runtime id then cp else frozen)
  require "explicit type properties" (resolve {p with declared := props} d ctx).isSome
  for (id, t) in p.types do
    for bad in [{p with types := p.types.filter (·.1 != id)},
        {p with types := (id, t) :: p.types}, {p with types := (400, t) :: p.types},
        {p with declared := [(id, if runtime id then frozen else cp)]},
        {p with declared := props ++ props},
        {p with sizes := (id, ⟨if runtime id then 0 else 1, true⟩) :: p.sizes}] do
      require s!"missing, ambiguous or incorrectly typed ID {id}" (resolve bad d ctx).isNone
  let renamed := replaceType p 7 ⟨"Struct", [user key "renamed", arg 3, arg 3]⟩
  require "debug name influenced classification" (decide (resolve renamed d ctx = some s))
  let wrong := replaceType p 7 ⟨"Struct", [user [1], arg 3, arg 3]⟩
  require "fixture did not reach the independent nominal guard"
    (wrong.implFor d ctx == some (.constCells [0, 3]))
  require "shape-only alias" (resolve wrong d ctx).isNone
  let clash := Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson 3)]),
    ("Value", .arr #[Lean.toJson 1, Lean.toJson [3]])]
  let mixed := Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson key)]),
    ("Type", Lean.Json.mkObj [("id", Lean.toJson 3)])]
  let invalid := Lean.Json.mkObj [("Value", .arr #[Lean.toJson 0, Lean.toJson [3]])]
  let p' := {p with
    types := (44, V1.Decl.mk "i128" []) :: p.types,
    sizes := (44, ⟨1, true⟩) :: p.sizes}
  for (id, t) in [(3, V1.Decl.mk "u128" [value 128]), (3, ⟨"i128", []⟩), (3, ⟨"felt252", []⟩),
      (7, ⟨"Struct", [user key, arg 3]⟩), (7, ⟨"Struct", [user key, arg 3, arg 3, arg 3]⟩),
      (7, ⟨"Struct", [user key, arg 3, arg 44]⟩), (7, ⟨"Struct", [user key, arg 44, arg 3]⟩),
      (7, ⟨"Struct", [mixed, arg 3, arg 3]⟩), (7, ⟨"Struct", [arg 3, arg 3, arg 3]⟩),
      (7, ⟨"Struct", [user (key ++ [0]), arg 3, arg 3]⟩),
      (7, ⟨"Enum", [user key, arg 3, arg 3]⟩), (7, ⟨"u256", []⟩),
      (11, ⟨"Const", [arg 44, value 0]⟩), (17, ⟨"Const", [arg 44, value 3]⟩),
      (17, ⟨"Const", [arg 3, invalid]⟩), (17, ⟨"Const", [arg 3, clash]⟩),
      (22, ⟨"Const", [arg 7, arg 11, arg 22]⟩), (22, ⟨"Const", [arg 7, arg 11]⟩),
      (22, ⟨"Const", [arg 7, arg 11, arg 17, arg 17]⟩), (22, ⟨"Const", [arg 7, arg 11, clash]⟩),
      (22, ⟨"Const", [arg 7, arg 11, arg 11]⟩), (24, ⟨"NonZero", [arg 7, arg 7]⟩),
      (24, ⟨"NonZero", [arg 3]⟩), (27, ⟨"Const", [arg 24, arg 27]⟩),
      (27, ⟨"Const", [arg 7, arg 22]⟩), (27, ⟨"Const", [arg 24, arg 11]⟩)] do
    require s!"invalid nested type {id}" (resolve (replaceType p' id t) d ctx).isNone
  let swapped := replaceType p 22 ⟨"Const", [arg 7, arg 17, arg 11]⟩
  require "swapped raw order" (check version swapped d ctx [] ⟨0, [[3, 0]]⟩ &&
    !check version swapped d ctx [] ⟨0, [[0, 3]]⟩)
  for args in [[], [arg 7], [arg 24], [arg 11], [value 27], [arg 27, arg 22], [clash]] do
    require "malformed argument" (resolve p ⟨d.generic, args⟩ ctx).isNone
  for tag in ["const_as_box", "u256_const", "Const", "const_as_immediate_impl"] do
    require "wrong generic name" (resolve p ⟨tag, d.args⟩ ctx).isNone

private def literal (p : V1.Sierra) (id : Nat) : IO Int := do
  let some t := p.types.lookup id | throw (failure "missing limb")
  let some n := t.args[1]? >>= V1.valueArg | throw (failure "missing integer")
  return n

private def profile (folder : String) (latest : Bool) : IO Unit := do
  let mut direct := 0
  let mut nested := 0
  let mut scalars := 0
  let mut directCalls := 0
  let mut nestedCalls := 0
  let mut typed := 0
  for entry in ← System.FilePath.readDir folder do
    let path := entry.path / "program.sierra.json"
    unless ← path.pathExists do continue
    let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
    let p ← IO.ofExcept (V1.Sierra.parse data)
    for (id, d) in p.libfuncs do
      unless d.generic == "const_as_immediate" do continue
      let some [outer] := d.args.mapM V1.typeArg | throw (failure "unexpected corpus arguments")
      let some cd := p.types.lookup outer | throw (failure "missing constant")
      let some target := cd.args.head? >>= V1.typeArg | throw (failure "missing target")
      let some td := p.types.lookup target | throw (failure "missing target type")
      let wrapped := td.generic == "NonZero"
      let some base := if wrapped then td.args.head? >>= V1.typeArg else some target
        | throw (failure "missing base")
      let some t := p.types.lookup base | throw (failure "missing base type")
      unless t.generic == "Struct" do
        require s!"unclassified scalar {path} {id}" ((resolve p d ctx).isNone &&
          (Math.ScalarConstant.resolve p d ctx).isSome)
        scalars := scalars + 1
        continue
      let some tag := t.args.head? | throw (failure "missing nominal tag")
      let raw ← IO.ofExcept (tag.getObjVal? "UserType")
      let keyId ← IO.ofExcept (raw.getObjValAs? (List Nat) "id")
      require "unexpected Struct name" (keyId == key)
      let some [word, other] := (t.args.drop 1).mapM V1.typeArg | throw (failure "bad members")
      require "wrong member types" (word == other && (p.types.lookup word).any (·.generic == "u128"))
      let some body := if wrapped then cd.args[1]? >>= V1.typeArg else some outer
        | throw (failure "missing aggregate")
      let some pair := p.types.lookup body | throw (failure "missing aggregate definition")
      let some [pairType, low, high] := pair.args.mapM V1.typeArg | throw (failure "bad aggregate")
      require "different struct" (pairType == base)
      let inner := if wrapped then some body else none
      let s : Signature := ⟨outer, target, inner, base, word, low, high, ← literal p low, ← literal p high⟩
      if ← exercise p d s then typed := typed + 1
      if wrapped then nested := nested + 1 else direct := direct + 1
      for stmt in p.stmts do
        if let .invoke lf _ _ := stmt then
          if lf == id then
            if wrapped then nestedCalls := nestedCalls + 1 else directCalls := directCalls + 1
  require "changed direct pairs" (direct == (if latest then 55 else 61))
  require "changed wrapped pairs" (nested == 8)
  require "changed scalar controls" (scalars == (if latest then 990 else 981))
  require "missing automatic rules" (typed == direct + nested)
  require "changed direct invocations" (directCalls == (if latest then 61 else 68))
  require "changed wrapped invocations" (nestedCalls == 8)
  IO.println (s!"{version} {folder} direct {direct}, wrapped {nested}, invocations {directCalls+nestedCalls}, " ++
    s!"typed {typed}, scalar exclusions {scalars}.")

/-- Check both corpus profiles when present or required. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (failure "invalid arguments")
  boundaries
  malformed
  profile "../conformance/corpus" false
  let latest := "../build/targets/2.22.0/corpus"
  if args == ["--require-latest"] || (← System.FilePath.pathExists latest) then profile latest true
