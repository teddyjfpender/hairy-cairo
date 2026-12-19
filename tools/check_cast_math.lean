import HairyCairoChecker.Math.Cast

/-! Test independently computed raw ranges, canonical residues, nominal
IDs and exact effects on both release inputs. No expected CASM is read. -/

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Math.Cast
open HairyCairoChecker HairyCairoChecker.Math.Cast
open HairyCairoSpec.Math.Structural (Effect)

private def fail (message : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] cast: {message}"

private def require (message : String) (ok : Bool) : IO Unit :=
  unless ok do throw (fail message)

private def ctx : V1.ImplCtx := { align := 0, outs := [], code := fun _ => [] }

private def arg (i : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson i)])]

private def value (n : Int) : Lean.Json :=
  let chunks := (List.range 9).map fun j => (n.natAbs >>> (32*j)) % 2^32
  let digits := (chunks.reverse.dropWhile (· == 0)).reverse
  Lean.Json.mkObj [("Value", .arr #[Lean.toJson n.sign, Lean.toJson digits])]

private def make (ts : List (Nat × V1.Decl)) : V1.Sierra :=
  { types := ts, libfuncs := [], funcs := [], stmts := #[],
    sizes := Sierra.typeSizes (ts.map fun (i, t) => ⟨i, t.generic, t.args.map V1.typeArgOf⟩) }

private def prime := (PRIME : Int)

private def bounded (lo hi : Int) : V1.Decl := ⟨"BoundedInt", [value lo, value hi]⟩

private def pairKey : List Nat :=
  [1436093362, 3199161217, 137809529, 1090733744, 1992983881, 3635953396, 3091818690, 39726244]

private def pair (key : List Nat) (a b : Nat) : V1.Decl :=
  let tag := Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson key)])]
  ⟨"Struct", [tag, arg a, arg b]⟩

private def op (tag : String) (ids : List Nat) : V1.Decl := ⟨tag, ids.map arg⟩

private def exercise (p : V1.Sierra) (d : V1.Decl) (s : Signature)
    (v : Sierra.Value) (z : Int) : IO Unit := do
  let xs := [(s.source, v)]
  let a : Effect Felt := ⟨0, [(s.target, v)]⟩
  require "unchanged typed result" (check version p d ctx xs a)
  require "out-of-domain automatic claim" (!automatic p d s (z + 2^257))
  require "source reading" (MathCast.argument s.rule v == some z)
  let out := if s.rule.target == Kind.scalar .field then z % prime else z
  require "target reading" (MathCast.number s.rule.target v == out)
  require "actual dispatch" (p.implFor d ctx == some .passthrough &&
    Executable.run ⟨fun _ => none, 0⟩ 0 .passthrough [v] == some (0,[v]))
  require "wrong version" (!check "hc-math/cast/v0" p d ctx xs a)
  require "branch" (!check version p d ctx xs {a with branch := 1})
  for bad in [[], xs ++ xs, [(s.source+1, v)], [(s.source, v ++ [0])]] do
    require "wrong typed operand" (expected version p d ctx bad).isNone
  for ys in [[], a.outputs ++ a.outputs, [(s.target+1, v)], [(s.target, v ++ [0])],
      [(s.target, v.map (· + 1))]] do
    require "changed result" (!check version p d ctx xs ⟨0, ys⟩)
  if let some r := V1.Automatic.ruleFor p d .passthrough then
    require "automatic evaluation mismatch" (r.eval [v] == (0, [v]))
    if (V1.Automatic.domain p s.source).isSome then
      require "automatic endpoint mismatch" (automatic p d s z)
    else
      require "unexpected partial automatic endpoint"
        (s.rule.op == .unwrap && s.rule.source == .scalar .bytes31 && !automatic p d s z)

private def scalar (p : V1.Sierra) (d : V1.Decl) (s : Signature) (lo hi : Int)
    (field wrapped : Bool) : IO Unit := do
  for raw in [lo-1, lo, lo+1, -1, 0, 1, hi-1, hi, hi+1, -prime, prime] do
    let n := raw % prime
    let z := if field || (lo ≤ n && n ≤ hi) then n else n-prime
    let v := [Felt.ofNat' n.toNat]
    if lo ≤ z && z ≤ hi && (!wrapped || z != 0) then exercise p d s v z
    else require "out-of-range input" (expected version p d ctx [(s.source,v)]).isNone

private def limbs (p : V1.Sierra) (d : V1.Decl) (s : Signature) : IO Unit := do
  let top := (2 : Nat)^128
  for x in [0,1,top-1,top] do
    for y in [0,1,top-1,top] do
      let v := [Felt.ofNat' x, Felt.ofNat' y]
      if x < top && y < top && (x != 0 || y != 0) then
        exercise p d s v (x + top*y : Nat)
        if x != y then
          require "reversed limbs" (!check version p d ctx [(s.source,v)] ⟨0,[(s.target,v.reverse)]⟩)
      else require "zero or overflowing limb" (expected version p d ctx [(s.source,v)]).isNone

private def endpoints : List (V1.Decl × Kind × Int × Int) :=
  let words := [8, 16, 32, 64, 128].flatMap fun width : Nat =>
    let m := (2 : Int)^(width-1)
    [(V1.Decl.mk s!"u{width}" [], Kind.scalar (.word false width), 0, 2*m-1),
     (V1.Decl.mk s!"i{width}" [], Kind.scalar (.word true width), -m, m-1)]
  let ranges := [(1-prime, 0), (0, prime-1), (-128, 127), (0, 255), (-5, 5),
    (-1,-1), (0,0), (0,1), (1,42), (1,65535)]
  words ++ [(⟨"felt252", []⟩, .scalar .field, 1-prime, prime-1),
    (⟨"bytes31", []⟩, .scalar .bytes31, 0, 2^248-1)] ++
    ranges.map fun (lo,hi) => (bounded lo hi, .scalar (.bounded lo hi), lo, hi)

private def boundaries : IO Unit := do
  for (a, x, lo, hi) in endpoints do
    for (b, y, l, h) in endpoints do
      let dest := if x == y then 3 else 11
      let p := make (if dest == 3 then [(3, a)] else [(3, a), (11, b)])
      let d := op "upcast" [3, dest]
      if l ≤ lo && hi ≤ h then
        let s : Signature := ⟨3, dest, ⟨.upcast, x, y⟩⟩
        require "exact upcast endpoints" (decide (resolve p d ctx = some s))
        scalar p d s lo hi (x == .scalar .field) false
      else require "partial overlap or narrowing" (resolve p d ctx).isNone
    let p := make [(3, a), (11, op "NonZero" [3])]
    let d := op "unwrap_non_zero" [3]
    if lo < 0 || 0 < hi then
      let s : Signature := ⟨11, 3, ⟨.unwrap, x, x⟩⟩
      require "exact wrapper" (decide (resolve p d ctx = some s))
      scalar p d s lo hi (x == .scalar .field) true
    else require "empty nonzero input domain" (resolve p d ctx).isNone
  let p := make [(2, ⟨"u128", []⟩), (3, pair pairKey 2 2), (11, op "NonZero" [3])]
  let d := op "unwrap_non_zero" [3]
  let s : Signature := ⟨11, 3, ⟨.unwrap, .pair, .pair⟩⟩
  require "nominal pair" (decide (resolve p d ctx = some s))
  limbs p d s

private def malformed : IO Unit := do
  let ts := [(3, bounded (-5) 5), (7, op "NonZero" [3]), (9, V1.Decl.mk "felt252" [])]
  let p := make ts
  let up := op "upcast" [3, 9]
  let unwrap := op "unwrap_non_zero" [3]
  let flags := [true,true,true,false]
  let props := ts.map fun row => (row.1, flags)
  for (d, ids) in [(up,[3,9]), (unwrap,[3,7])] do
    require "explicit properties" (resolve {p with declared := props} d ctx).isSome
    for id in ids do
      let some t := p.types.lookup id | throw (fail "missing fixture")
      for bad in [{p with types := ts.filter (·.1 != id)}, {p with types := (id,t) :: ts},
          {p with types := (20,t) :: ts}, {p with declared := props ++ props},
          {p with declared := [(id,[true,true,false,false])]},
          {p with sizes := (id,⟨2,true⟩) :: p.sizes}] do
        require "missing or conflicting endpoint" (resolve bad d ctx).isNone
    for alias in ["bounded_int_wrap_non_zero", "rename", "felt252_to_felt252", "unwrap_nonzero"] do
      require "wrong operation" (resolve p ⟨alias,d.args⟩ ctx).isNone
    for args in [[], [value 3], [arg 21], [arg 7], [arg 3, arg 9, arg 7],
        (arg 3).setObjVal! "Value" .null :: d.args.tail] do
      require "malformed generic arguments" (resolve p ⟨d.generic,args⟩ ctx).isNone
  let wrong := make [(3, ⟨"u8", []⟩), (5, bounded 0 255), (7, op "NonZero" [5])]
  require "wrapper with a numerically equal base" (resolve wrong unwrap ctx).isNone
  require "identity implementation too permissive"
    (wrong.implFor unwrap ctx == some .passthrough && wrong.implFor (op "upcast" [3]) ctx == some .passthrough)
  require "narrowing signed interval" (resolve p (op "upcast" [9,3]) ctx).isNone
  for t in [bounded (-prime) 0, bounded 0 prime, bounded (-1) (prime-1), bounded 1 0,
      ⟨"BoundedInt", [value 0]⟩, ⟨"BoundedInt", [value 0, value 5, value 7]⟩,
      ⟨"BoundedInt", [(value 0).setObjVal! "Type" .null, value 5]⟩, ⟨"u08", []⟩, ⟨"i256", []⟩,
      ⟨"RangeCheck", []⟩, ⟨"ClassHash", []⟩, ⟨"ContractAddress", []⟩, ⟨"u8",[arg 3]⟩] do
    let bad := make ((3,t) :: ts.tail)
    require "invalid scalar or alias" ((resolve bad up ctx).isNone && (resolve bad unwrap ctx).isNone)
  for t in [pair [1] 2 2, pair pairKey 2 4, pair pairKey 4 2, pair pairKey 2 5,
      ⟨"Struct", [arg 2,arg 2]⟩, ⟨"u256", []⟩] do
    let bad := make [(2, ⟨"u128", []⟩), (4, ⟨"i128", []⟩), (3, t), (7, op "NonZero" [3])]
    require "invalid pair layout or user ID" (resolve bad unwrap ctx).isNone
  let wide := make [(2, ⟨"u128", []⟩), (3, pair pairKey 2 2)]
  require "upcast is scalar only" (resolve wide (op "upcast" [3, 3]) ctx).isNone
  let alias := [(3,bounded 0 255), (7, op "NonZero" [3]), (11,V1.Decl.mk "u8" [])]
  let q := make alias
  require "ignored result identity"
    (!check version q (op "upcast" [3,11]) ctx [(3,[17])] ⟨0,[(3,[17])]⟩)
  require "ignored wrapper type"
    (!check version q unwrap ctx [(3,[17])] ⟨0,[(3,[17])]⟩)

private def rangeOf (base : V1.Decl) : IO (Kind × Int × Int) := do
  if base.generic == "BoundedInt" then
    let some [l,h] := base.args.mapM V1.valueArg | throw (fail "malformed bounded type")
    return (.scalar (.bounded l h), l, h)
  if base.generic == "Struct" then
    let some tag := base.args.head? | throw (fail "missing struct tag")
    let key ← IO.ofExcept (tag.getObjVal? "UserType" >>= (·.getObjValAs? (List Nat) "id"))
    require "unexpected aggregate" (key == pairKey)
    return (.pair, 0, 2^256-1)
  let some (_, k, l, h) := endpoints.find? fun (t,_) => t.generic == base.generic
    | throw (fail s!"unexpected type {base.generic}")
  return (k,l,h)

private def profile (folder : String) : IO Unit := do
  let mut paired := []
  let mut decls := 0
  let mut calls := 0
  let mut typed := 0
  let mut typedCalls := 0
  let mut upcasts := 0
  let mut upcastCalls := 0
  let mut excluded := 0
  let mut excludedCalls := 0
  for file in ← System.FilePath.readDir folder do
    let path := file.path / "program.sierra.json"
    unless ← path.pathExists do continue
    let p ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path) >>= V1.Sierra.parse)
    let mut localOps := []
    for (id,d) in p.libfuncs do
      unless ["upcast", "unwrap_non_zero"].contains d.generic do continue
      let sites := p.stmts.foldl (fun a st => match st with
        | .invoke lf _ _ => if lf == id then a + 1 else a
        | _ => a) 0
      let some (base :: rest) := d.args.mapM V1.typeArg | throw (fail "missing source type")
      let some t := p.types.lookup base | throw (fail "missing type")
      if t.generic == "EcPoint" then
        require "point operation counted" (d.generic == "unwrap_non_zero" && (resolve p d ctx).isNone)
        excluded := excluded + 1
        excludedCalls := excludedCalls + sites
        continue
      let some s := resolve p d ctx | throw (fail s!"missing {path} {id} {d.generic} {t.generic}")
      let (k,l,h) ← rangeOf t
      if d.generic == "upcast" then
        let [dest] := rest | throw (fail "wrong upcast arity")
        let some target := p.types.lookup dest | throw (fail "missing destination")
        let (u,lo,hi) ← rangeOf target
        require "endpoint identity" (s.source == base && s.target == dest && lo ≤ l && h ≤ hi &&
          s.rule == Rule.mk .upcast k u)
        upcasts := upcasts + 1
        upcastCalls := upcastCalls + sites
      else
        let some src := p.types.lookup s.source | throw (fail "missing wrapper")
        require "wrapper identity" (rest.isEmpty && s.target == base && src.generic == "NonZero" &&
          src.args.mapM V1.typeArg == some [base] && s.rule == Rule.mk .unwrap k k)
      if k == .pair then limbs p d s
      else scalar p d s l h (k == .scalar .field) (d.generic == "unwrap_non_zero")
      let auto := (V1.Automatic.ruleFor p d .passthrough).isSome &&
        (V1.Automatic.domain p s.source).isSome && (V1.Automatic.domain p s.target).isSome
      if auto then
        typed := typed + 1
        typedCalls := typedCalls + sites
      if ["bounded_nonzero", "bounded_guarantees"].contains file.fileName then
        let range : Int × Int := if file.fileName == "bounded_nonzero" then (1,42) else (-5,5)
        require "bounded endpoint not typed" (auto && sites == 1 && (l,h) == range &&
          s.rule.source == .scalar (.bounded l h) &&
          (s.rule.op == .unwrap || s.rule.target == .scalar .field))
      localOps := d.generic :: localOps
      decls := decls + 1
      calls := calls + sites
    if ["bounded_nonzero", "bounded_guarantees"].contains file.fileName then
      paired := file.fileName :: paired
      require "bounded pair of casts missing" (localOps.mergeSort == ["unwrap_non_zero","upcast"])
  require "absent bounded cases" (paired.mergeSort == ["bounded_guarantees","bounded_nonzero"])
  require "unexpected upcast coverage" (upcasts == 89 && upcastCalls == 128)
  require "unexpected cast coverage" (decls == 93 && calls == 133)
  require "unknown point cases" (excluded == 1 && excludedCalls == 3)
  require "lost automatic support" (typed ≥ 39 && typedCalls ≥ 55)
  IO.println (s!"{version} {folder} {decls} declarations, {calls} invocations, " ++
    s!"{typed} automatic declarations, {typedCalls} automatic invocations, {excludedCalls} excluded point calls.")

/-- Check the two pinned Sierra profiles with independent numeric controls. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (fail "arguments")
  boundaries
  malformed
  profile "../conformance/corpus"
  let latest := "../build/targets/2.22.0/corpus"
  if args == ["--require-latest"] || (← System.FilePath.pathExists latest) then profile latest
