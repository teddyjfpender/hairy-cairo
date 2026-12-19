import HairyCairoChecker.SierraCasm.Automatic

/-! Exercise the typed registry on both sides of each signed boundary, then
compare complete Sierra evaluations against the supplied corpus observations. -/

open HairyCairoSpec HairyCairoSpec.Sierra HairyCairoSpec.Refine.TypedFlow
open HairyCairoChecker.V1

private def probe (p : Sierra) (name : String) (op : HairyCairoChecker.Impl)
    (args : List Value) (expected : Option (Nat × List Value)) : IO Unit := do
  let ctx : ImplCtx := { align := 0, outs := [], code := fun _ => [] }
  unless p.implFor ⟨name, []⟩ ctx == some op do
    throw (IO.userError s!"registry mismatch for {name}")
  let some rule := Automatic.ruleFor p ⟨name, []⟩ op
    | throw (IO.userError s!"missing rule for {name}")
  if (Automatic.ruleFor p ⟨name, [.null]⟩ op).isSome then
    throw (IO.userError s!"{name} accepted an extra argument")
  if Typed rule.inputs args then
    let result := rule.eval args
    unless some result == expected do
      throw (IO.userError s!"{name} {repr args} returned {repr result}, expected {repr expected}")
    let some ts := rule.outputs[result.1]? | throw (IO.userError s!"{name} invalid branch")
    unless decide (Typed ts result.2) do throw (IO.userError s!"{name} mistyped result")
  else if expected.isSome then throw (IO.userError s!"{name} refused {repr args}")

private def boundaries (p : Sierra) : IO Unit := do
  let refuse := fun name op => do
    if (Automatic.ruleFor p ⟨name, []⟩ op).isSome then
      throw (IO.userError s!"unexpected rule for {name}")
  refuse "i128_wide_mul" .intWideMul
  refuse "i4_diff" (.intDiff 16)
  refuse "u8_diff" (.intDiff 256)
  refuse "i8_diff" (.intDiff 128)
  refuse "i8_try_from_felt252" (.narrowInterval 0 256)
  refuse "i8_try_from_felt252" (.narrowInterval 127 256)
  refuse "i8_try_from_felt252" (.narrowInterval 128 255)
  refuse "i8_overflowing_add_impl" (.signedOverflow true 128 0)
  refuse "i8_overflowing_sub_impl" (.signedOverflow true 127 0)
  for b in [8, 16, 32, 64, 128] do
    let half : Nat := 2^(b-1)
    let h : Int := half
    let lo := Felt.ofInt (-h)
    let hi := Felt.ofInt (h-1)
    let good : Felt := if b == 128 then 11 else 12
    let delta := probe p s!"i{b}_diff" (.intDiff (2^b))
    let eq := probe p s!"i{b}_eq" .eq
    let cast := probe p s!"i{b}_try_from_felt252" (.narrowInterval half (2^b))
    eq [[lo], [lo]] (some (1, []))
    eq [[lo], [hi]] (some (0, []))
    delta [[10], [lo], [hi]] (some (1, [[11], [1]]))
    delta [[10], [hi], [lo]] (some (0, [[11], [Felt.ofInt (2*h-1)]]))
    delta [[10], [lo], [lo]] (some (0, [[11], [0]]))
    for x in [lo, hi, 0, Felt.ofInt (-1)] do cast [[10], [x]] (some (0, [[good], [x]]))
    for x in [lo-1, hi+1, Felt.ofNat' (PRIME / 2)] do
      cast [[10], [x]] (some (1, [[13]]))
      eq [[x], [lo]] none
      delta [[10], [lo], [x]] none
    for minus in [false, true] do
      let op := if minus then "sub" else "add"
      let arith := probe p s!"i{b}_overflowing_{op}_impl" (.signedOverflow minus h 13)
      let plus := if minus then Felt.ofInt (-1) else 1
      let neg := if minus then 1 else Felt.ofInt (-1)
      arith [[10], [lo], [0]] (some (0, [[good], [lo]]))
      arith [[10], [lo], [neg]] (some (1, [[11], [hi]]))
      arith [[10], [hi], [plus]] (some (2, [[11], [lo]]))
      if minus then
        arith [[10], [lo], [hi]] (some (1, [[11], [1]]))
        arith [[10], [hi], [lo]] (some (2, [[11], [Felt.ofInt (-1)]]))
      else
        arith [[10], [lo], [lo]] (some (1, [[11], [0]]))
        arith [[10], [hi], [hi]] (some (2, [[11], [Felt.ofInt (-2)]]))
      arith [[10], [lo-1], [hi]] none
      arith [[10], [hi], [hi+1]] none
      arith [[10], [lo, hi]] none
    if b < 128 then
      let mul := probe p s!"i{b}_wide_mul" .intWideMul
      mul [[lo], [lo]] (some (0, [[Felt.ofInt (h*h)]]))
      mul [[hi], [lo]] (some (0, [[Felt.ofInt ((h-1) * (-h))]]))
      mul [[lo], [hi+1]] none

private def fixture (root name : String) : IO Sierra := do
  let dir := s!"{root}/{name}"
  let .ok p := Lean.Json.parse (← IO.FS.readFile s!"{dir}/program.sierra.json") >>= Sierra.parse
    | throw (IO.userError s!"cannot parse {dir}")
  let .ok run := Lean.Json.parse (← IO.FS.readFile s!"{dir}/run.json")
    | throw (IO.userError s!"cannot parse observation in {dir}")
  let .ok "success" := run.getObjValAs? String "status"
    | throw (IO.userError s!"expected a successful reference run in {dir}")
  let .ok values := run.getObjValAs? (List String) "values"
    | throw (IO.userError s!"missing return values in {dir}")
  let .ok checks := run.getObjVal? "resources" >>= (·.getObjVal? "builtins") >>=
      (·.getObjValAs? Nat "range_check_builtin")
    | throw (IO.userError s!"missing range-check count in {dir}")
  let some main := p.funcs.getLast? | throw (IO.userError s!"missing main in {dir}")
  match Automatic.evaluate p {} main [[10]] with
  | .ok [[rc], actual] =>
    unless rc.val == 10 + checks && actual.map (fun x => toString x.val) == values do
      throw (IO.userError s!"incorrect signed return cells or pointer advance in {dir}")
  | .ok _ => throw (IO.userError s!"incorrect return shape in {dir}")
  | .error e => throw (IO.userError s!"{dir} {e}")
  -- The first function in each fixture compares two signed operands.
  let some cmp := p.funcs.head? | throw (IO.userError s!"missing comparison in {dir}")
  let bits := if name == "i128_ops" then 128 else 8
  let .error domain := Automatic.evaluate p {} cmp [[10], [Felt.ofNat' (2^(bits-1))], [0]]
    | throw (IO.userError s!"accepted a positive signed overflow in {dir}")
  unless domain.endsWith "arguments outside semantic domain" do throw (IO.userError domain)
  -- Equal machine words can be valid in both ranges. The signed declaration
  -- must still prohibit consuming them with the unsigned equality libfunc.
  let forged := { p with libfuncs := p.libfuncs.map fun (i, d) =>
    (i, if d.generic == s!"i{bits}_eq" then {d with generic := s!"u{bits}_eq"} else d) }
  let .error mismatch := Automatic.evaluate forged {} cmp [[10], [1], [1]]
    | throw (IO.userError s!"accepted an unsigned substitution in {dir}")
  unless mismatch.endsWith s!"incorrect inputs for u{bits}_eq" do throw (IO.userError mismatch)
  return p

/-- Run the signed probes on each supplied corpus directory. -/
def main (roots : List String) : IO Unit := do
  if roots.isEmpty then throw (IO.userError "supply at least one corpus directory")
  for root in roots do
    boundaries (← fixture root "i128_ops")
    let _ ← fixture root "sint_ops"
    IO.println s!"Signed automatic typing, branch boundaries and fixture observations passed in {root}."
