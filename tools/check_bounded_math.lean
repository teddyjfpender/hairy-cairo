import HairyCairoChecker.Math.Bounded

/-! Exact bounded integer controls at the pinned declarations and interval boundaries. -/

open HairyCairoSpec HairyCairoSpec.Math.Bounded HairyCairoSpec.Refine
open HairyCairoSpec.Refine.MathUnsigned HairyCairoChecker HairyCairoChecker.Math.Bounded

private def failure (message : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] bounded integer specialization: {message}"

private def require (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (failure label)

private def ctx : V1.ImplCtx := { align := 0, outs := [], code := fun _ => [] }

private def typeId (i : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson i)])]

private def literal (n : Int) : Lean.Json :=
  let chunks := (List.range 9).map fun j => (n.natAbs >>> (32*j)) % 2^32
  let digits := (chunks.reverse.dropWhile (· == 0)).reverse
  Lean.Json.mkObj [("Value", .arr #[Lean.toJson n.sign, Lean.toJson digits])]

private def make (ts : List (Nat × V1.Decl)) : V1.Sierra :=
  { types := ts, libfuncs := [], funcs := [], stmts := #[],
    sizes := Sierra.typeSizes (ts.map fun (i, t) => ⟨i, t.generic, t.args.map V1.typeArgOf⟩) }

private def interval (lo hi : Int) : V1.Sierra :=
  make [(13, ⟨"BoundedInt", [literal lo, literal hi]⟩), (29, ⟨"NonZero", [typeId 13]⟩)]

private def zero : V1.Decl := ⟨"bounded_int_is_zero", [typeId 13]⟩
private def wrap : V1.Decl := ⟨"bounded_int_wrap_non_zero", [typeId 13]⟩

private def exercise (p : V1.Sierra) (d : V1.Decl) (k : Op) (args : List Sierra.Value)
    (a : Answer) (typed : Bool) : IO Unit := do
  let desc := s!"{d.generic} {repr args}"
  require desc (resolve p d ctx == some k && check version p d ctx args a &&
    p.implFor d ctx == some (impl k) && Executable.run ⟨fun _ => none, 0⟩ 0 (impl k) args ==
      some (a.branch, a.outputs))
  require s!"{desc} automatic rule" (automatic p d k == typed)
  if typed then
    let some r := V1.Automatic.ruleFor p d (impl k) | throw (failure desc)
    require desc (r.eval args == (a.branch, a.outputs))
  let bad := [Answer.mk (1-a.branch) a.outputs, ⟨a.branch, a.outputs ++ [[0]]⟩,
    ⟨a.branch, [[42], [42]]⟩]
  for b in bad do require s!"{desc} wrong result" (!check version p d ctx args b)
  require s!"{desc} stale version" (!check "hc-math/bounded/v0" p d ctx args a)
  for malformed in [[], [[]], args ++ [[0]], [[0,1]]] do
    require s!"{desc} malformed arguments" (expected version p d ctx malformed).isNone

private def scalarCase (p : V1.Sierra) (d : V1.Decl) (k : Op) (z : Int) (typed : Bool) : IO Unit := do
  let x := Felt.ofInt z
  let a := if d.generic == "bounded_int_is_zero" then
      if z == 0 then Answer.mk 0 [] else ⟨1, [[x]]⟩
    else ⟨0, [[x]]⟩
  exercise p d k [[x]] a typed
  require "changed scalar result" (!check version p d ctx [[x]] ⟨a.branch, [[x+1]]⟩)

private def edges : IO Unit := do
  let prime := (PRIME : Int)
  -- A raw interval spanning exactly PRIME residues is legal. A difference
  -- of PRIME is not. The maximum positive value and -1 share a field cell
  -- but belong to disjoint specializations.
  for (lo, hi) in [(-prime+1, 0), (0, prime-1), (0, 0), (-1, 0), (0, 1),
      (-(2^127), 2^127-1), (-(2^127)-1, 2^127)] do
    let p := interval lo hi
    require "wrap includes zero" (resolve p wrap ctx).isNone
    for z in [lo, 0, hi] do
      scalarCase p zero (.zero lo hi) z (lo == -(2^127) && hi == 2^127 - 1)
  for (lo, hi) in [(-prime+1, -1), (-42, -1), (-1, -1), (1, 1), (prime-1, prime-1),
      (1, prime-1)] do
    let p := interval lo hi
    require "test excludes zero" (resolve p zero ctx).isNone
    require "wrapped zero" (expected version p wrap ctx [[0]]).isNone
    for z in [lo, hi] do scalarCase p wrap (.wrap lo hi) z (lo > 0)
  for (lo, hi) in [(-prime, -1), (1, prime), (-prime, 0), (0, prime), (-1, prime-1),
      (-prime+1, 1), (4, 3), (1, -1), (1, prime+1), (-prime-1, -1)] do
    for d in [zero, wrap] do require "invalid interval" (resolve (interval lo hi) d ctx).isNone
  for bad in [V1.Decl.mk "bounded_int_is_zero" [typeId 29], ⟨"bounded_int_is_zero", [literal 13]⟩,
      ⟨"bounded_int_is_zero", [typeId 13, typeId 13]⟩, ⟨"bounded_int_unknown", [typeId 13]⟩] do
    require "wrong concrete type or arity" (resolve (interval (-5) 5) bad ctx).isNone

-- Exhaust every small closed interval, including both signs, both one-sided
-- zero boundaries, and singletons. Exercise one out-of-domain cell per side.
private def smallIntervals : IO Unit := do
  for i in List.range 17 do
    for size in List.range (17-i) do
      let lo := (i : Int) - 8
      let hi := lo + size
      let p := interval lo hi
      let hasZero := lo ≤ 0 && 0 ≤ hi
      let (d, bad, k) : V1.Decl × V1.Decl × Op := if hasZero then (zero, wrap, Op.zero lo hi) else (wrap, zero, Op.wrap lo hi)
      require "wrong operation for interval" (resolve p bad ctx).isNone
      for z in [lo-1, hi+1] do
        require "one cell outside" (expected version p d ctx [[Felt.ofInt z]]).isNone
      for j in List.range (size+1) do
        scalarCase p d k (lo+j) (lo > 0 || (lo < 0 && 0 < hi))

private def mutateTypes (p : V1.Sierra) (d : V1.Decl) (k : Op) : IO Unit := do
  let some (id, other) := types p k | throw (failure d.generic)
  for i in [id, other] do
    let some t := p.types.lookup i | throw (failure d.generic)
    -- Keep the old size map even when changing the nominal type.
    for bad in [{p with types := p.types.filter (·.1 != i)},
        {p with types := (i,t) :: p.types}, {p with types := (190000001,t) :: p.types},
        {p with declared := [(i, [true, true, false, false])]},
        {p with sizes := (i, ⟨0,true⟩) :: p.sizes},
        {p with types := p.types.map fun (j,t) => (j, if j == i then ⟨"u32", []⟩ else t)}] do
      require s!"{d.generic} wrong type {i}" (resolve bad d ctx).isNone
  for bad in [V1.Decl.mk d.generic [], ⟨d.generic, d.args ++ [.null]⟩, ⟨d.generic ++ "_impl", d.args⟩] do
    require "unsupported generic shape" (resolve p bad ctx).isNone

private def find (p : V1.Sierra) (id : String) : IO V1.Decl := do
  let [(_, d)] := p.libfuncs.filter (·.2.generic == id) | throw (failure s!"expected one {id}")
  return d

private def load (path : String) : IO V1.Sierra := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  IO.ofExcept (V1.Sierra.parse j)

private def profile (folder : String) : IO Unit := do
  let p ← load (folder ++ "/bounded_nonzero/program.sierra.json")
  let w ← find p "bounded_int_wrap_non_zero"
  mutateTypes p w (.wrap 1 42)
  for i in List.range 42 do scalarCase p w (.wrap 1 42) (i+1 : Nat) true
  for z in [-1, 0, 43] do require "out-of-range wrapping" (expected version p w ctx [[Felt.ofInt z]]).isNone
  let q ← load (folder ++ "/bounded_guarantees/program.sierra.json")
  let t ← find q "bounded_int_is_zero"
  mutateTypes q t (.zero (-5) 5)
  for i in List.range 11 do scalarCase q t (.zero (-5) 5) ((i : Int)-5) true
  for z in [-6, 6] do require "out-of-range testing" (expected version q t ctx [[Felt.ofInt z]]).isNone
  let v ← find q "bounded_int_guarantee_verify"
  mutateTypes q v .verify
  let producer ← find q "u128_to_u32_guarantees"
  require "unverified producer counted" (resolve q producer ctx).isNone
  for rc in [LocalWitness.pointer, 0, Felt.ofInt (-1)] do
    for x in [0, 1, 2^31, 2^32 - 1] do
      exercise q v .verify [[rc], [x]] ⟨0, [[rc + 2]]⟩ true
      require "wrong RC advance" (!check version q v ctx [[rc], [x]] ⟨0, [[rc + 1]]⟩)
    for x in [2^32, 2^128, Felt.ofInt (-1)] do
      require "unchecked high token" (expected version q v ctx [[rc], [x]]).isNone
  for pair in [[0, 2^32], [1, 2^32 - 1], [0, 2^32 - 2], [0, -1], [0], [0, 2^32-1, 0]] do
    require "unsupported guarantee bounds" (resolve q ⟨v.generic, pair.map literal⟩ ctx).isNone
  IO.println s!"{version} passed 3 declarations, both complete fixture intervals and verifier controls in {folder}."

/-- Check both profiles if the second corpus is available or required. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (failure "invalid arguments")
  edges
  smallIntervals
  profile "../conformance/corpus"
  let latest := "../build/targets/2.22.0/corpus"
  if args == ["--require-latest"] || (← System.FilePath.pathExists latest) then profile latest
