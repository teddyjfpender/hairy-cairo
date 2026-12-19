import HairyCairoChecker.Math.Coverage

/-! The classifier is tested independently of the backend. These small
programs exercise declaration identity and report positions only. -/

open HairyCairoChecker HairyCairoSpec
open HairyCairoChecker.Math.Coverage

private def value (n : Int) : Lean.Json :=
  let limbs := (List.range 9).map fun j => (n.natAbs >>> (32*j)) % 2^32
  let digits := (limbs.reverse.dropWhile (· == 0)).reverse
  Lean.Json.mkObj [("Value", .arr #[Lean.toJson n.sign, Lean.toJson digits])]

private def typeId (id : Nat) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson id)])]

private def program (ts : List (Nat × V1.Decl)) (d : V1.Decl) : V1.Sierra :=
  { types := ts, libfuncs := [(14, d), (73, ⟨"u8_eq", []⟩)], funcs := []
    stmts := #[.invoke 73 [] [], .ret [], .invoke 14 [] [], .ret []]
    sizes := Sierra.typeSizes (ts.map fun (i,t) => ⟨i, t.generic, t.args.map V1.typeArgOf⟩) }

private def inspect (p : V1.Sierra) : List Row :=
  rows p ⟨none, #[], []⟩ ⟨.cairo222, true, 0, [], [], #[]⟩ {}

private def require (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError s!"[OBL-LF-REFINE] operation coverage: {label}")

private def check (d : V1.Decl) (v : Option String := none) (ts : List (Nat × V1.Decl) := []) :
    IO Unit := do
  let results := inspect (program ts d)
  let [.invoked 73 "u8_eq" (some "hc-math/uint/v1"), .returned, .invoked 14 name ver, .returned] :=
    results | throw (IO.userError "coverage lost a statement or an identifier")
  require (name == d.generic && v == ver && (results.all Row.covered == v.isSome))
    s!"{d.generic} expected {v}, found {ver}"

def main : IO Unit := do
  check ⟨"u8_const", [value 255]⟩ (some "hc-math/literal/v1")
  for x in [(-1 : Int), 256, PRIME + 1] do check ⟨"u8_const", [value x]⟩
  check ⟨"u8_eq", [value 1]⟩
  check ⟨"felt252_add_const", [value 0]⟩ (some "hc-math/felt252/v1")
  check ⟨"felt252_div_const", [value (-7)]⟩ (some "hc-math/felt252/v1")
  for n in [(0 : Int), PRIME, -PRIME, 2*PRIME, -2*PRIME] do
    check ⟨"felt252_div_const", [value n]⟩
  let token := [value 0, value (2^32 - 1)]
  let types : List (Nat × V1.Decl) :=
    [(4, ⟨"BoundedIntGuarantee", token⟩), (5, ⟨"RangeCheck", []⟩)]
  check ⟨"bounded_int_guarantee_verify", token⟩ (some "hc-math/bounded/v1") types
  check ⟨"bounded_int_guarantee_verify", token⟩
  for bound in [2^16 - 1, 2^32] do
    let args := [value 0, value bound]
    let altered := types.set 0 (4, ⟨"BoundedIntGuarantee", args⟩)
    check ⟨"bounded_int_guarantee_verify", args⟩ none altered
    check ⟨"bounded_int_guarantee_verify", token⟩ none altered
  let interval : List (Nat × V1.Decl) :=
    [(7, ⟨"BoundedInt", [value 1, value 42]⟩), (9, ⟨"NonZero", [typeId 7]⟩)]
  check ⟨"bounded_int_wrap_non_zero", [typeId 7]⟩ (some "hc-math/bounded/v1") interval
  check ⟨"bounded_int_wrap_non_zero", [typeId 9]⟩ none interval
  check ⟨"bounded_int_is_zero", [typeId 7]⟩ none interval
  check ⟨"u128_to_u32_guarantees", []⟩
  check ⟨"bool_and_impl", []⟩
  check ⟨"unknown", []⟩
  let p := program [] ⟨"u8_eq", []⟩
  require (!(inspect {p with libfuncs := p.libfuncs.drop 1}).all Row.covered) "missing declaration"
  IO.println "Operation coverage checked actual statement indices, range bounds, residues and missing declarations."
