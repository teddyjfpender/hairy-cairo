import HairyCairoChecker.Math.ScalarConstant

/-! Independent scalar Const controls over raw signed payloads, nested
type IDs and actual declarations. No compiler outputs are read. -/

open HairyCairoSpec HairyCairoSpec.Math.ScalarConstant HairyCairoSpec.Refine
open HairyCairoSpec.Refine.MathUnsigned HairyCairoChecker HairyCairoChecker.Math.ScalarConstant

private def failure (message : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] scalar Const: {message}"

private def require (message : String) (ok : Bool) : IO Unit :=
  unless ok do throw (failure message)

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

private def bounded (lo hi : Int) : V1.Decl := ⟨"BoundedInt", [value lo, value hi]⟩

private def fixture (t : V1.Decl) (n : Int) (wrapped : Bool) : V1.Sierra × V1.Decl :=
  let ts := [(7, t), (13, V1.Decl.mk "Const" [arg 7, value n])]
  let extra := [(23, V1.Decl.mk "NonZero" [arg 7]), (31, V1.Decl.mk "Const" [arg 23, arg 13])]
  (make (if wrapped then ts ++ extra else ts),
    ⟨"const_as_immediate", [arg (if wrapped then 31 else 13)]⟩)

-- Infer the expected cell directly from the raw mathematical integer.
private def exercise (p : V1.Sierra) (d : V1.Decl) (sig : Signature) (n : Int) : IO Unit := do
  let v := Felt.ofNat' (if n < 0 then ((PRIME : Int) + n).toNat else n.toNat)
  let a : Answer := ⟨0, [[v]]⟩
  let tag := s!"{name sig.kind} {n}"
  require tag (sig.raw == n && check version p d ctx [] a &&
    p.implFor d ctx == some (.const n) && Executable.run ⟨fun _ => none, 0⟩ 0 (.const n) [] ==
      some (0, a.outputs))
  require s!"{tag} wrong raw" (p.implFor d ctx != some (.const (n + PRIME)))
  require s!"{tag} wrong branch" (!check version p d ctx [] ⟨1, a.outputs⟩)
  require s!"{tag} wrong value" (!check version p d ctx [] ⟨0, [[v+1]]⟩)
  require s!"{tag} extra cells" (!check version p d ctx [] ⟨0, [[v], [v]]⟩)
  require s!"{tag} argument supplied" (expected version p d ctx [[0]]).isNone
  require s!"{tag} wrong rules" (expected "hc-math/literal/v1" p d ctx []).isNone
  if let some r := V1.Automatic.ruleFor p d (.const n) then
    require s!"{tag} typed mismatch" (automatic p d sig && r.eval [] == (0, a.outputs))

private def boundaries (t : V1.Decl) (lo hi : Int) (nonzero : Bool) : IO Unit := do
  let prime := (PRIME : Int)
  for n in [lo-1, lo, lo+1, -1, 0, 1, hi-1, hi, hi+1, -prime, prime, lo+prime, hi-prime] do
    for wrapped in [false, true] do
      let (p, d) := fixture t n wrapped
      if lo ≤ n && n ≤ hi && (!wrapped || (nonzero && n != 0)) then
        let some sig := resolve p d ctx | throw (failure s!"missing {t.generic} {n}, wrapped={wrapped}")
        let expectedSig := if wrapped then (31, 23, some 13, 7) else (13, 7, none, 7)
        require "wrong type chain" ((sig.outer, sig.result, sig.inner, sig.base) == expectedSig &&
          name sig.kind == t.generic)
        exercise p d sig n
      else
        require s!"out of domain {t.generic} {n}, wrapped={wrapped}" (resolve p d ctx).isNone

private def edges : IO Unit := do
  let prime := (PRIME : Int)
  boundaries ⟨"felt252", []⟩ (1-prime) (prime-1) true
  boundaries ⟨"bytes31", []⟩ 0 (2^248 - 1) true
  for t in ["ContractAddress", "ClassHash"] do boundaries ⟨t, []⟩ 0 (2^251 - 1) false
  for b in [8, 16, 32, 64, 128] do
    let half := (2 : Int)^(b-1)
    boundaries ⟨s!"u{b}", []⟩ 0 (2*half - 1) true
    boundaries ⟨s!"i{b}", []⟩ (-half) (half - 1) true
  for (l, h) in [(1-prime, 0), (0, prime-1), (1-prime, -1), (-2, 3), (0, 0), (7, 7), (1, 42)] do
    boundaries (bounded l h) l h true
  for (l, h) in [(-prime, 0), (0, prime), (-1, prime-1), (4, 3), (1-prime, 1)] do
    for wrapped in [false, true] do
      let (p, d) := fixture (bounded l h) h wrapped
      require "invalid declared interval" (resolve p d ctx).isNone
  -- A residue match against a different source number is insufficient.
  for (ty, raw) in [(bounded 1 3, prime+1), (bounded (-7) 7, 8),
      (V1.Decl.mk "felt252" [], prime)] do
    let (p, d) := fixture ty raw false
    require "test must exercise the independent gate" (p.implFor d ctx == some (.const raw))
    require "raw scalar alias accepted" (resolve p d ctx).isNone

-- A signed literal and its field residue have different domains. Test both
-- directly, including representatives far outside signed machine widths.
private def intervalData (lo hi : Int) (wrapped : Bool) : IO Unit := do
  let prime := (PRIME : Int)
  let id := if wrapped then 23 else 7
  let some c := V1.Automatic.dataInterval lo hi wrapped
    | throw (failure s!"unrecognized data interval {lo} {hi} {wrapped}")
  let nominal := match c with
    | .nonpositive l h nz _ => lo == l && hi == h && wrapped == nz
    | .nonzeroCarry h _ => lo == 0 && hi == h && wrapped
    | _ => false
  require "wrong bounded domain" nominal
  let ty := TypedFlow.scalar c
  let inside := fun n => lo ≤ n && n ≤ hi && (!wrapped || n != 0)
  for n in [lo-1, lo, lo+1, hi-1, hi, hi+1, 0, -1, 1, lo+prime, hi-prime, -prime, prime] do
    let (p, d) := fixture (bounded lo hi) n wrapped
    let x := Felt.ofInt n
    let r := n % prime
    require "incorrect scalar type" (V1.Automatic.domain p id == some ty)
    require "incorrect residue set" (decide (ty.Valid [x]) == (inside r || inside (r-prime)))
    let rule := V1.Automatic.ruleFor p d (.const n)
    require "incorrect raw interval" (rule.isSome == inside n)
    require "different signed payload" (V1.Automatic.ruleFor p d (.const (n+prime))).isNone
    if let some a := rule then
      require "typed constant did not preserve the declaration"
        (a.inputs.isEmpty && a.outputs == [[ty]] && a.eval [] == (0, [[x]]))
      for move in [("rename", Impl.rename), ("dup", .dup), ("drop", .drop), ("store_temp", .storeTemp)] do
        let some step := V1.Automatic.ruleFor p ⟨move.1, [arg id]⟩ move.2
          | throw (failure s!"lost {move.1} for {lo} {hi}")
        require "wrong movement input" (step.inputs == [ty])
        let count := if move.1 == "dup" then 2 else if move.1 == "drop" then 0 else 1
        require "wrong movement output" (step.outputs == [List.replicate count ty] &&
          step.eval [[x]] == (0, List.replicate count [x]))

private def intervalControls : IO Unit := do
  let prime := (PRIME : Int)
  for (lo, hi) in [(1-prime, 0), (1-prime, 1-prime), (-2^128, -4), (-1, -1), (-1, 0), (0, 0)] do
    intervalData lo hi false
    if lo < 0 then intervalData lo hi true
    let ts := [(7, bounded lo hi), (23, V1.Decl.mk "NonZero" [arg 7]),
      (29, V1.Decl.mk "felt252" []), (30, V1.Decl.mk "u128" [])]
    let p := make ts
    for d in [V1.Decl.mk "bounded_int_wrap_non_zero" [arg 7],
        ⟨"unwrap_non_zero", [arg 7]⟩, ⟨"upcast", [arg 7, arg 29]⟩, ⟨"upcast", [arg 7, arg 30]⟩] do
      require "new scalar silently admitted as an arithmetic cast"
        (V1.Automatic.ruleFor p d .passthrough).isNone
    require "unproved zero test" (V1.Automatic.ruleFor p
      ⟨"bounded_int_is_zero", [arg 7]⟩ .feltIsZero).isNone
    -- The sum needs its own declared interval. Only 0 + 0 stays inside [lo, hi].
    require "addition without its result interval" ((V1.Automatic.ruleFor p
      ⟨"bounded_int_add", [arg 7, arg 7]⟩ (.feltBinOp .add)).isSome == (lo == 0 && hi == 0))
  for hi in [1, 127, 2^31-2, 2^128-1] do
    intervalData 0 hi true
    let p := make [(7, bounded 0 hi), (23, ⟨"NonZero", [arg 7]⟩),
      (31, bounded 1 hi), (32, ⟨"NonZero", [arg 31]⟩)]
    let some t := V1.Automatic.domain p 23 | throw (failure "missing wrapped carry")
    for other in [7, 31, 32] do
      let some u := V1.Automatic.domain p other | throw (failure "missing separate interval")
      require "aliased bounded declaration" (t != u)
    for tag in ["bounded_int_wrap_non_zero", "unwrap_non_zero"] do
      require "unproved wrapping rule" (V1.Automatic.ruleFor p ⟨tag, [arg 7]⟩ .passthrough).isNone
  for (lo, hi, nz) in [(-prime, 0, false), (-prime, -1, true), (-1, -2, false),
      (0, 0, true), (0, 2^128, true), (0, 2^128, false), (-1, 2^127, true)] do
    let (p, d) := fixture (bounded lo hi) lo nz
    require "uninhabited or unsupported interval" ((V1.Automatic.dataInterval lo hi nz).isNone &&
      (V1.Automatic.domain p (if nz then 23 else 7)).isNone &&
      (V1.Automatic.ruleFor p d (.const lo)).isNone)
  for (lo, hi, nz) in [(0, 0, false), (-1, -1, false), (-1, 0, true), (0, 127, true)] do
    let (p, d) := fixture (bounded lo hi) hi nz
    let dup := fun id => make ((50, (p.types.lookup id).getD ⟨"", []⟩) :: p.types)
    for id in if nz then [7, 23] else [7] do
      require "duplicate nominal type" (V1.Automatic.domain (dup id) (if nz then 23 else 7)).isNone
    require "different raw implementation" (V1.Automatic.ruleFor p d (.const (hi+prime))).isNone

private def malformed : IO Unit := do
  let (p, d) := fixture ⟨"u8", []⟩ 3 true
  let cp := [true, true, true, false]
  let frozen := [false, false, false, false]
  let props := [(7, cp), (13, frozen), (23, cp), (31, frozen)]
  require "explicit type properties" (resolve {p with declared := props} d ctx).isSome
  for (id, t) in p.types do
    let ty := id == 7 || id == 23
    for bad in [{p with types := p.types.filter (·.1 != id)},
        {p with types := (id, t) :: p.types}, {p with types := (400, t) :: p.types},
        {p with declared := [(id, if ty then frozen else cp)]},
        {p with declared := props ++ props},
        {p with sizes := (id, ⟨if ty then 0 else 1, true⟩) :: p.sizes}] do
      require "duplicate, missing or incorrectly typed ID" (resolve bad d ctx).isNone
  let mixed := Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson 13)]),
    ("Value", .arr #[Lean.toJson 1, Lean.toJson [3]])]
  let invalid := Lean.Json.mkObj [("Value", .arr #[Lean.toJson 0, Lean.toJson [3]])]
  for (id, t) in [(7, V1.Decl.mk "u8" [value 8]), (7, ⟨"u08", []⟩), (7, ⟨"i7", []⟩),
      (7, ⟨"u256", []⟩), (7, ⟨"RangeCheck", []⟩), (7, ⟨"contract_address", []⟩),
      (13, ⟨"Const", [arg 7, invalid]⟩), (13, ⟨"Const", [arg 7, mixed]⟩),
      (13, ⟨"Const", [arg 7, arg 31]⟩), (13, ⟨"Const", [arg 7, value 0]⟩),
      (13, ⟨"Const", [arg 7, value 3, value 0]⟩), (13, ⟨"Const", [arg 7]⟩),
      (23, ⟨"NonZero", [arg 7, arg 7]⟩), (23, ⟨"NonZero", [arg 13]⟩),
      (31, ⟨"Const", [arg 23, arg 31]⟩), (31, ⟨"Const", [arg 23, arg 7]⟩),
      (31, ⟨"Const", [arg 23, mixed]⟩), (31, ⟨"Const", [arg 23, value 3]⟩),
      (31, ⟨"Const", [arg 7, arg 13]⟩), (31, ⟨"NonZero", [arg 23, arg 13]⟩)] do
    let bad := {p with types := p.types.map fun (j, current) => (j, if j == id then t else current)}
    require s!"invalid nested type {id}" (resolve bad d ctx).isNone
  let remap := p.types.map fun (id, t) =>
    (id, if id == 23 then V1.Decl.mk "NonZero" [arg 41] else t)
  require "nonzero matched by range" (resolve (make ((41, bounded 0 255) :: remap)) d ctx).isNone
  for args in [[], [arg 7], [arg 23], [value 31], [arg 31, arg 13], [mixed]] do
    require "malformed argument" (resolve p ⟨d.generic, args⟩ ctx).isNone
  for tag in ["const_as_box", "u8_const", "Const", "const_as_immediate_impl"] do
    require "wrong generic name" (resolve p ⟨tag, d.args⟩ ctx).isNone

-- The fixtures use single-cell constants, pairs of u128 words and the
-- NonZero wrappers around them. Classify by raw type shape before checking.
private def profile (folder : String) (latest : Bool) : IO Unit := do
  let mut direct := 0
  let mut nested := 0
  let mut aggregates := 0
  let mut calls := 0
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
      if t.generic == "Struct" then
        require "aggregate in scalar coverage" (resolve p d ctx).isNone
        aggregates := aggregates + 1
        continue
      let some atom := if wrapped then cd.args[1]? >>= V1.typeArg else some outer
        | throw (failure "missing inner const")
      let some leaf := p.types.lookup atom | throw (failure "missing literal")
      let some n := leaf.args[1]? >>= V1.valueArg | throw (failure "missing integer")
      let some s := resolve p d ctx | throw (failure s!"unresolved scalar {path} {id}")
      require "wrong nested type" (s.base == base && s.result == target && s.outer == outer &&
        s.inner == (if wrapped then some atom else none) && name s.kind == t.generic)
      exercise p d s n
      if wrapped then nested := nested + 1 else direct := direct + 1
      if automatic p d s then typed := typed + 1
      else throw (failure s!"untyped scalar {path} {id} {t.generic}")
      for stmt in p.stmts do
        if let .invoke lf _ _ := stmt then
          if lf == id then calls := calls + 1
  require "changed direct declarations" (direct == (if latest then 900 else 891))
  require "changed wrapped declarations" (nested == 90)
  require "changed aggregate controls" (aggregates == (if latest then 63 else 69))
  require "changed scalar invocations" (calls == (if latest then 1261 else 1248))
  require "lost automatic rows" (typed == direct + nested)
  IO.println (s!"{version} {folder} direct {direct}, wrapped {nested}, invocations {calls}, " ++
    s!"typed {typed}, aggregate exclusions {aggregates}.")

/-- Check both corpus profiles when present or required. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (failure "invalid arguments")
  edges
  intervalControls
  malformed
  profile "../conformance/corpus" false
  let latest := "../build/targets/2.22.0/corpus"
  if args == ["--require-latest"] || (← System.FilePath.pathExists latest) then profile latest true
