import HairyCairoChecker.Math.BoundedArithmetic

/-! Check direct interval arithmetic on the pinned declarations and on
independently enumerated small intervals. No expected result is read from
the compiler. Only the ten named scalar machine types may serve as builtin operands. -/

open HairyCairoSpec HairyCairoSpec.Math.BoundedArithmetic HairyCairoSpec.Refine
open HairyCairoSpec.Refine.MathUnsigned HairyCairoChecker HairyCairoChecker.Math.BoundedArithmetic

private def failure (message : String) : IO.Error :=
  IO.userError s!"[OBL-LF-REFINE] direct bounded arithmetic: {message}"

private def require (message : String) (ok : Bool) : IO Unit :=
  unless ok do throw (failure message)

private def ctx : V1.ImplCtx := { align := 0, outs := [], code := fun _ => [] }

private def arg (i : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson i)])]

private def literal (n : Int) : Lean.Json :=
  let chunks := (List.range 9).map fun j => (n.natAbs >>> (32*j)) % 2^32
  let digits := (chunks.reverse.dropWhile (· == 0)).reverse
  Lean.Json.mkObj [("Value", .arr #[Lean.toJson n.sign, Lean.toJson digits])]

private def make (ts : List (Nat × V1.Decl)) : V1.Sierra :=
  { types := ts, libfuncs := [], funcs := [], stmts := #[],
    sizes := Sierra.typeSizes (ts.map fun (i, t) => ⟨i, t.generic, t.args.map V1.typeArgOf⟩) }

private def bounded (i : Interval) : V1.Decl :=
  ⟨"BoundedInt", [literal i.lo, literal i.hi]⟩

private def fixture (tag : String) (l r out : Interval) : V1.Sierra × V1.Decl × Nat :=
  let id := if r == l then 3 else 11
  let dest := if out == l then 3 else if out == r then id else 83
  let types := [(3, bounded l)] ++ (if id != 3 then [(id, bounded r)] else []) ++
    (if dest == 83 then [(83, bounded out)] else [])
  (make types, ⟨tag, [arg 3, arg id]⟩, dest)

private def operations := ["bounded_int_add", "bounded_int_sub", "bounded_int_mul"]

private def calculate (tag : String) (x y : Int) : Int :=
  match tag with
  | "bounded_int_add" => x + y
  | "bounded_int_sub" => x - y
  | _ => x * y

private def exercise (p : V1.Sierra) (d : V1.Decl) (s : Signature) (x y : Int) : IO Unit := do
  let z := calculate d.generic x y
  let xs := [[Felt.ofInt x], [Felt.ofInt y]]
  let a : Answer := ⟨0, [[Felt.ofInt z]]⟩
  let tag := s!"{d.generic} {x}, {y}"
  let i := impl s.rule.op
  require tag (check version p d ctx xs a && p.implFor d ctx == some i &&
    Executable.run ⟨fun _ => none, 0⟩ 0 i xs == some (0, a.outputs))
  if let some r := V1.Automatic.ruleFor p d i then
    require s!"{tag} wrong typed evaluation" (r.eval xs == (0, a.outputs))
  require s!"{tag} wrong branch" (!check version p d ctx xs ⟨1, a.outputs⟩)
  require s!"{tag} wrong integer" (!check version p d ctx xs ⟨0, [[Felt.ofInt (z+1)]]⟩)

/-- Integer intervals with a one-cell domain, stated independently of the registry. -/
private def typable (i : Interval) : Bool :=
  (i.lo == 0 && 0 ≤ i.hi && i.hi < 2^128) || (0 < i.lo && i.lo ≤ i.hi && i.hi < PRIME) ||
    (-(PRIME : Int) < i.lo && i.lo ≤ i.hi && i.hi ≤ 0) || (-(2^127) ≤ i.lo && i.lo < 0 && 0 < i.hi && i.hi < 2^127)

private def resolved (p : V1.Sierra) (d : V1.Decl) : IO Signature := do
  let some s := resolve p d ctx | throw (failure s!"missing direct declaration {d.generic}")
  require "wrong generic ID" (d.generic == name s.rule.op)
  let l := s.rule.left
  let r := s.rule.right
  let direct := [s.left, s.right].all fun id =>
    (p.types.lookup id).any fun t => t.generic == "BoundedInt"
  -- An operation is typed exactly when all three intervals have a cell domain.
  let some out := p.types.lookup s.result | throw (failure "missing result type")
  let some [a, b] := out.args.mapM V1.valueArg | throw (failure "malformed result type")
  let supported := [l, r, ⟨a, b⟩].all typable
  let sums := direct && d.generic == "bounded_int_add" && supported
  let decrement := direct && d.generic == "bounded_int_sub" && l.lo == 1 && l.hi == 65535 &&
    r.lo == 1 && r.hi == 1
  let negation := direct && d.generic == "bounded_int_mul" && r.lo == -1 && r.hi == -1 &&
    ([(1-2^7,2^7-1),(-2^7,-1),(0,2^7),(0,2^7-2),(1-2^63,2^63-1),(-2^127,-1),(0,2^127)] :
      List (Int × Int)).contains (l.lo,l.hi)
  let typed := (V1.Automatic.ruleFor p d (impl s.rule.op)).isSome
  require s!"interval rule for {d.generic} {l.lo}, {l.hi}, {r.lo}, {r.hi}" (typed == supported)
  require "addition, decrement and exact signed negation subset"
    (automatic p d s.rule == (sums || decrement || negation))
  return s

private def points (i : Interval) : List Int :=
  (List.range ((i.hi - i.lo).toNat + 1)).map (fun (j : Nat) => i.lo + j)

-- Compute exact extrema by enumerating all integer results, independently
-- of the min/max formula and its four corner choices.
private def exhaustive : IO Unit := do
  let small := points ⟨-2, 2⟩
  let intervals := small.flatMap fun lo => (small.filter (lo ≤ ·)).map fun hi => Interval.mk lo hi
  for tag in operations do
    for l in intervals do
      for r in intervals do
        let values := (points l).flatMap fun x => (points r).map (calculate tag x)
        let some lo := values.min? | throw (failure "empty minimum")
        let some hi := values.max? | throw (failure "empty maximum")
        let (p, d, id) := fixture tag l r ⟨lo, hi⟩
        let s ← resolved p d
        require "wrong interval or output ID" (s.rule.left == l && s.rule.right == r && s.result == id)
        for x in points l do
          for y in points r do exercise p d s x y
        for (x, y) in [(l.lo-1, r.lo), (l.hi+1, r.hi), (l.lo, r.lo-1), (l.hi, r.hi+1)] do
          require "adjacent invalid operand"
            (expected version p d ctx [[Felt.ofInt x], [Felt.ofInt y]]).isNone

private def invalid : IO Unit := do
  let (p, d, out) := fixture "bounded_int_sub" ⟨-4, 7⟩ ⟨-2, 6⟩ ⟨-10, 9⟩
  let s ← resolved p d
  require "wrong result ID" (s.result == out)
  for i in [s.left, s.right, s.result] do
    let some t := p.types.lookup i | throw (failure "missing test type")
    for bad in [{p with types := p.types.filter (·.1 != i)},
        {p with types := (i, t) :: p.types}, {p with types := (500, t) :: p.types},
        {p with declared := [(i, [true, true, false, false])]},
        {p with sizes := (i, ⟨0, true⟩) :: p.sizes},
        {p with types := p.types.map fun (j, t) => (j, if j == i then ⟨"u32", []⟩ else t)}] do
      require "malformed input/result declaration" (resolve bad d ctx).isNone
  for args in [[], [arg 3], [arg 3, arg 11, arg 83], [arg 11, arg 3], [arg 3, literal 11],
      [arg 3, arg 77]] do
    require "swapped, missing or malformed arguments" (resolve p ⟨d.generic, args⟩ ctx).isNone
  let both := Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson 3)]),
    ("Value", .arr #[Lean.toJson (-1 : Int), Lean.toJson [4]])]
  require "two argument tags" (resolve p ⟨d.generic, [both, arg 11]⟩ ctx).isNone
  let ambiguous := p.types.map fun (j, t) =>
    (j, if j == 3 then V1.Decl.mk "BoundedInt" [both, literal 7] else t)
  require "two type tags" (resolve {p with types := ambiguous} d ctx).isNone
  let flags := [true, true, true, false]
  require "explicit copyable declarations" ((resolve {p with declared :=
    [(s.left, flags), (s.right, flags), (s.result, flags)]} d ctx).isSome)
  require "ambiguous properties" (resolve {p with declared :=
    [(s.left, flags), (s.left, flags)]} d ctx).isNone
  for tag in ["bounded_int_div_rem", "felt252_sub", "bounded_int_sub_const"] do
    require "wrong generic" (resolve p ⟨tag, d.args⟩ ctx).isNone
  for xs in [[], [[]], [[0]], [[0, 0]], [[0], [1, 2]], [[0], [0], [0]]] do
    require "malformed operands" (expected version p d ctx xs).isNone
  require "stale version" (expected "hc-math/bounded-arithmetic/v0" p d ctx [[0], [0]]).isNone
  for result in [[], [[0, 0]], [[0], [0]]] do
    require "wrong result shape" (!check version p d ctx [[0], [0]] ⟨0, result⟩)
  require "stale direct version on interval arguments"
    (expected "hc-math/bounded-arithmetic/v1" p d ctx [[0], [0]]).isNone
  let prime := (PRIME : Int)
  -- A one-cell change to either result endpoint must be detected even when
  -- the tested integer itself still fits the new interval.
  for range in [Interval.mk (-11) 9, ⟨-9, 9⟩, ⟨-10, 8⟩, ⟨-10, 10⟩, ⟨prime-10, prime+9⟩] do
    let (bad, sub, _) := fixture d.generic ⟨-4, 7⟩ ⟨-2, 6⟩ range
    require "incorrect output interval" (resolve bad sub ctx).isNone
  for (tag, l, r, z) in [
      ("bounded_int_add", Interval.mk 0 (prime-1), Interval.mk 1 1, Interval.mk 1 prime),
      ("bounded_int_sub", ⟨1-prime, 0⟩, ⟨1, 1⟩, ⟨-prime, -1⟩),
      ("bounded_int_add", ⟨-1, 0⟩, ⟨0, prime-1⟩, ⟨-1, prime-1⟩),
      ("bounded_int_mul", ⟨prime-1, prime-1⟩, ⟨2, 2⟩, ⟨2*prime-2, 2*prime-2⟩),
      ("bounded_int_mul", ⟨0, prime⟩, ⟨0, 0⟩, ⟨0, 0⟩),
      ("bounded_int_mul", ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩)] do
    let (bad, decl, _) := fixture tag l r z
    require "interval outside legal representation" (resolve bad decl ctx).isNone
  for (tag, l, r, z) in [
      ("bounded_int_add", Interval.mk (-1) (-1), Interval.mk 0 (prime-1), Interval.mk (-1) (prime-2)),
      ("bounded_int_sub", ⟨1-prime, 0⟩, ⟨-1, -1⟩, ⟨2-prime, 1⟩),
      ("bounded_int_mul", ⟨1-prime, -1⟩, ⟨-1, -1⟩, ⟨1, prime-1⟩),
      ("bounded_int_sub", ⟨1, 65535⟩, ⟨1, 1⟩, ⟨0, 65534⟩),
      ("bounded_int_sub", ⟨1, 65534⟩, ⟨1, 1⟩, ⟨0, 65533⟩),
      ("bounded_int_sub", ⟨1, 65536⟩, ⟨1, 1⟩, ⟨0, 65535⟩),
      ("bounded_int_sub", ⟨1, 65535⟩, ⟨1, 2⟩, ⟨-1, 65534⟩),
      ("bounded_int_sub", ⟨1, 1⟩, ⟨1, 65535⟩, ⟨-65534, 0⟩),
      ("bounded_int_add", ⟨0, 2^128-2⟩, ⟨0, 1⟩, ⟨0, 2^128-1⟩),
      ("bounded_int_add", ⟨0, 2^128-2⟩, ⟨1, 1⟩, ⟨1, 2^128-1⟩),
      ("bounded_int_add", ⟨0, 2^128-1⟩, ⟨0, 1⟩, ⟨0, 2^128⟩),
      ("bounded_int_add", ⟨0, 2^128-1⟩, ⟨1, 1⟩, ⟨1, 2^128⟩)] do
    let (q, decl, _) := fixture tag l r z
    let sig ← resolved q decl
    for x in [l.lo, l.hi] do
      for y in [r.lo, r.hi] do exercise q decl sig x y

private def builtins : List (String × Interval) :=
  [8, 16, 32, 64, 128].flatMap fun (bits : Nat) =>
    let h := (2 : Int)^(bits - 1)
    [(s!"u{bits}", ⟨0, 2*h-1⟩), (s!"i{bits}", ⟨-h, h-1⟩)]

-- Compute the expected endpoints independently from the four evaluated
-- argument pairs. Include both machine operands and both mixed orders.
private def machinePair (tag : String) (left right : String × Interval) : IO Unit := do
  let (a, l) := left
  let (b, r) := right
  let corners := [l.lo, l.hi].flatMap fun x => [r.lo, r.hi].map (calculate tag x)
  let some lo := corners.min? | throw (failure "machine minimum")
  let some hi := corners.max? | throw (failure "machine maximum")
  let ty := fun label range => if label == "BoundedInt" then bounded range else V1.Decl.mk label []
  let rhs := if a == b then 3 else 11
  let ts := [(3, ty a l)] ++ (if rhs != 3 then [(rhs, ty b r)] else []) ++ [(83, bounded ⟨lo, hi⟩)]
  let p := make ts
  let d : V1.Decl := ⟨tag, [arg 3, arg rhs]⟩
  let prime := (PRIME : Int)
  if lo ≤ -prime || prime ≤ hi || prime ≤ hi-lo then
    require "illegal machine output" (resolve p d ctx).isNone
    return
  let s ← resolved p d
  require "wrong machine operand range" (s.rule.left == l && s.rule.right == r && s.result == 83)
  for (x, y) in [(l.lo, r.lo), (l.lo, r.hi), (l.hi, r.lo), (l.hi, r.hi), (0, 0), (1, 1)] do
    exercise p d s x y
  for (x, y) in [(l.lo-1, r.lo), (l.hi+1, r.hi), (l.lo, r.lo-1), (l.hi, r.hi+1)] do
    require "machine bound bypass"
      (expected version p d ctx [[Felt.ofInt x], [Felt.ofInt y]]).isNone

private def machineCases : IO Unit := do
  for tag in operations do
    for left in builtins do
      machinePair tag left ("BoundedInt", ⟨-1, 2⟩)
      machinePair tag ("BoundedInt", ⟨-1, 2⟩) left
      for right in builtins do machinePair tag left right
  let d : V1.Decl := ⟨"bounded_int_add", [arg 3, arg 11]⟩
  let operand : V1.Decl := ⟨"u8", []⟩
  let args := [(11, bounded ⟨0, 0⟩)]
  let types := args ++ [(83, bounded ⟨0, 255⟩)]
  let p := make ((3, operand) :: types)
  let s ← resolved p d
  require "machine result must be BoundedInt" (s.left == 3 && s.result == 83)
  require "stale direct version on machine arguments"
    (expected "hc-math/bounded-arithmetic/v1" p d ctx [[0], [0]]).isNone
  for t in [V1.Decl.mk "i8" [], ⟨"u16", []⟩, ⟨"felt252", []⟩, ⟨"bytes31", []⟩, ⟨"u256", []⟩,
      ⟨"u08", []⟩, ⟨"U8", []⟩, ⟨"u8", [literal 8]⟩, ⟨"NonZero", [arg 11]⟩] do
    require "wrong machine kind or nonempty arguments" (resolve (make ((3, t) :: types)) d ctx).isNone
  for bad in [make ((3, operand) :: args), make ((3, operand) :: (8, operand) :: types),
      {p with declared := [(3, [true, false, false, false])]},
      {p with sizes := (3, ⟨2, true⟩) :: p.sizes}] do
    require "machine type alias or wrong properties" (resolve bad d ctx).isNone
  -- A zero product has legal output even with bytes31 or felt252 in
  -- upstream. Those names intentionally stay outside this specialization.
  for tag in ["bytes31", "felt252"] do
    let q := make ((3, ⟨tag, []⟩) :: args)
    require "unsupported scalar in zero product"
      (resolve q ⟨"bounded_int_mul", d.args⟩ ctx).isNone
  let nz := make [(3, operand), (4, ⟨"NonZero", [arg 3]⟩), (5, bounded ⟨0, 65025⟩),
    (6, ⟨"NonZero", [arg 5]⟩)]
  require "paired NonZero multiplication"
    (resolve nz ⟨"bounded_int_mul", [arg 4, arg 4]⟩ ctx).isNone

private def profile (folder : String) : IO Unit := do
  let mut direct := #[0, 0, 0]
  let mut mixed := #[0, 0, 0]
  for entry in ← System.FilePath.readDir folder do
    let file := entry.path / "program.sierra.json"
    unless ← file.pathExists do continue
    let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
    let p ← IO.ofExcept (V1.Sierra.parse j)
    for (_, d) in p.libfuncs do
      unless operations.contains d.generic do continue
      let some [i, j] := d.args.mapM V1.typeArg | throw (failure "wrong corpus signature")
      let some l := p.types.lookup i | throw (failure "missing corpus input")
      let some r := p.types.lookup j | throw (failure "missing corpus input")
      let s ← resolved p d
      require "wrong input IDs" (s.left == i && s.right == j)
      for x in [s.rule.left.lo, s.rule.left.hi] do
        for y in [s.rule.right.lo, s.rule.right.hi] do exercise p d s x y
      if l.generic == "BoundedInt" && r.generic == "BoundedInt" then
        direct := direct.modify (operations.idxOf d.generic) (· + 1)
      else
        mixed := mixed.modify (operations.idxOf d.generic) (· + 1)
  require "missing direct corpus declarations" (direct[0]! ≥ 45 && direct[1]! ≥ 11 && direct[2]! ≥ 15)
  require "missing machine declarations" (mixed[0]! ≥ 7 && mixed[2]! ≥ 5)
  IO.println s!"{version} checked {direct} direct declarations and {mixed} machine declarations in {folder}."

/-- Exhaust direct arithmetic and verify all pinned declarations for each profile. -/
def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--require-latest"] do throw (failure "invalid arguments")
  exhaustive
  invalid
  machineCases
  profile "../conformance/corpus"
  let latest := "../build/targets/2.22.0/corpus"
  if args == ["--require-latest"] || (← System.FilePath.pathExists latest) then profile latest
