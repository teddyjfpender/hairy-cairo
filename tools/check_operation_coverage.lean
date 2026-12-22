import HairyCairoChecker.Math.Coverage
import HairyCairoChecker.Source.Metered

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

private def arithmetic : IO Unit := do
  let result := some "hc-math/bounded-arithmetic/v2"
  let interval := fun lo hi => V1.Decl.mk "BoundedInt" [value lo, value hi]
  let args := [typeId 4, typeId 9]
  for (tag, lo, hi) in [("bounded_int_add", -6, 10), ("bounded_int_sub", -9, 7),
      ("bounded_int_mul", -20, 25)] do
    let d : V1.Decl := ⟨tag, args⟩
    let ts := [(4, interval (-4) 5), (9, interval (-2) 5)]
    check d result ((11, interval lo hi) :: ts)
    check d none ts
    check d none ((11, interval (lo-1) hi) :: ts)
    check d none ((11, interval lo (hi+1)) :: ts)
    check d none ((11, interval lo hi) :: (17, interval lo hi) :: ts)
  let add : V1.Decl := ⟨"bounded_int_add", args⟩
  let integers : List (Nat × V1.Decl) := [(4, ⟨"i8", []⟩), (9, ⟨"u8", []⟩)]
  check add result ((11, interval (-128) 382) :: integers)
  check add none ((11, interval 0 510) :: integers)
  let times : V1.Decl := ⟨"bounded_int_mul", args⟩
  let mixed := [(4, interval (-1) 1), (9, V1.Decl.mk "u32" [])]
  check times result ((11, interval (1-2^32) (2^32-1)) :: mixed)
  check times none ((11, interval (1-2^32) (2^32-1)) :: mixed.set 1 (9, ⟨"i32", []⟩))
  check times none [(4, ⟨"u128", []⟩), (9, ⟨"i128", []⟩), (11, interval (-2^255) (2^255))]
  check times none [(4, ⟨"bytes31", []⟩), (9, interval 0 0)]

private def scalarConstants : IO Unit := do
  let scalar := some "hc-math/const-immediate/v2"
  let direct := V1.Decl.mk "const_as_immediate" [typeId 15]
  let wrapped := V1.Decl.mk "const_as_immediate" [typeId 27]
  let nonzero := [(21, V1.Decl.mk "NonZero" [typeId 8]),
    (27, V1.Decl.mk "Const" [typeId 21, typeId 15])]
  let prime := (PRIME : Int)
  for (tag, args, lo, hi) in [("i8", [], -128, 127), ("u16", [], 0, 65535),
      ("BoundedInt", [value (-2), value 2], -2, 2), ("felt252", [], 1-prime, prime-1)] do
    for n in [lo-1, lo, 0, 1, hi, hi+1, prime+1] do
      let ts := [(8, V1.Decl.mk tag args), (15, V1.Decl.mk "Const" [typeId 8, value n])]
      let valid := lo ≤ n && n ≤ hi
      check direct (if valid then scalar else none) ts
      check wrapped (if valid && n != 0 then scalar else none) (ts ++ nonzero)
      check wrapped none ts
      check ⟨"const_as_immediate", [typeId 15, typeId 27]⟩ none (ts ++ nonzero)
  let mismatch := [(8, V1.Decl.mk "u16" []), (10, V1.Decl.mk "u8" []),
    (15, V1.Decl.mk "Const" [typeId 10, value 1])]
  check wrapped none (mismatch ++ nonzero)
  check direct scalar mismatch
  check ⟨"const_as_box", direct.args⟩ none mismatch

private def pairConstants : IO Unit := do
  let family := some "hc-math/const-immediate/v2"
  let direct := V1.Decl.mk "const_as_immediate" [typeId 15]
  let wrapped := V1.Decl.mk "const_as_immediate" [typeId 27]
  let key := [1436093362, 3199161217, 137809529, 1090733744, 1992983881, 3635953396, 3091818690, 39726244]
  let pair := fun (id : List Nat) => V1.Decl.mk "Struct" [
    Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson id)])], typeId 8, typeId 8]
  let leaves := [(8, V1.Decl.mk "u128" []), (10, V1.Decl.mk "Const" [typeId 8, value 0])]
  let outer := [(21, V1.Decl.mk "NonZero" [typeId 9]), (27, V1.Decl.mk "Const" [typeId 21, typeId 15])]
  let body := fun j => V1.Decl.mk "Const" [typeId 9, typeId 10, typeId j]
  let zero := leaves ++ [(9, pair key), (15, body 10)]
  check direct family zero
  check wrapped none (zero ++ outer)
  for n in [-1, 1, 2^128-1, 2^128, (PRIME : Int)+1] do
    let ts := fun id => leaves ++ [(9, pair id), (12, V1.Decl.mk "Const" [typeId 8, value n]), (15, body 12)]
    let expected := if 0 < n && n < 2^128 then family else none
    check direct expected (ts key)
    check wrapped expected (ts key ++ outer)
    check direct none (ts [1])
    check wrapped none (ts [1] ++ outer)

private def conversions : IO Unit := do
  let version := some "hc-math/cast/v1"
  let up := V1.Decl.mk "upcast" [typeId 3, typeId 7]
  let unwrap := V1.Decl.mk "unwrap_non_zero" [typeId 3]
  let wrapper := V1.Decl.mk "NonZero" [typeId 3]
  let bounded := fun lo hi => V1.Decl.mk "BoundedInt" [value lo, value hi]
  for source in [bounded (-5) 5, bounded 1 42] do
    let ts := [(3, source), (7, V1.Decl.mk "felt252" [])]
    check up version ts
    check unwrap version (ts ++ [(11, wrapper)])
    check unwrap none ts
    check up none ((19, source) :: ts)
    check ⟨"upcast", [typeId 7,typeId 3]⟩ none ts
  check unwrap none [(3, bounded 0 0), (11, wrapper)]
  -- A curve point is no cast. It has its own version and a nominal check.
  let point : List (Nat × V1.Decl) := [(3, ⟨"EcPoint", []⟩), (11, wrapper)]
  check unwrap (some "hc-math/unwrap/v1") point
  check unwrap none (point.take 1)
  check unwrap none (point ++ point)
  check unwrap none [(3, ⟨"EcPoint", [typeId 3]⟩), (11, wrapper)]
  check unwrap none [(3, ⟨"EcState", []⟩), (11, wrapper)]
  check ⟨"unwrap_non_zero", [typeId 3, typeId 3]⟩ none point
  check up none [(3, bounded (-1) 255), (7, ⟨"u8", []⟩)]
  check up none [(3, bounded 0 256), (7, ⟨"u8", []⟩)]
  check up version [(3, bounded 0 255), (7, ⟨"u8", []⟩)]

private def alignment : IO Unit := do
  let d : V1.Decl := ⟨"branch_align", []⟩
  let p := program [] d
  let test := fun decl (k : Nat) outs words =>
    (classify p decl {align := k, outs := outs, code := fun _ => words}).map Subtype.val
  let rule := some "hc-math/align/v1"
  let encode := HairyCairoChecker.Math.Align.encoding
  require (test d 0 [[]] [] == rule) "zero padding"
  for k in [1, 3, 2^32 - 1] do
    require (test d k [[]] (encode k ++ [7]) == rule) "positive padding"
    require (test d k [[]] (encode (k + 1)) == none) "changed immediate"
    require (test d k [[]] ([0, k]) == none) "changed instruction"
    require (test d k [[]] (encode k |>.take 1) == none) "truncated code"
  require (test d (2^32) [[]] (encode (2^32)) == none) "oversized padding"
  require (test d 0 [] [] == none && test d 0 [[], []] [] == none) "wrong branches"
  require (test ⟨"branch_align", [typeId 7]⟩ 0 [[]] [] == none) "generic arguments"
  require (test ⟨"branch_align_extra", []⟩ 0 [[]] [] == none) "unknown alias"

private def scopeControls : IO Unit := do
  let empty : V1.Report := {certified := 0, glue := 0, uncertified := [], hints := 0}
  let uses := (((empty.record 7 .runtime_return).record 7 .gas_metadata).record 7 .range_check).record 9 .range_check
  require (uses.uses.forStatement 7 == [.runtime_return, .gas_metadata, .range_check] &&
    uses.uses.forStatement 8 == [] && uses.uses.forStatement 9 == [.range_check]) "collapsed simultaneous premises"
  require (uses.scopes == [("runtime_return", 1), ("gas_metadata", 1), ("range_check", 2)]) "scope totals"
  -- A closed file's list does not depend on the program.
  let approved := Source.Metered.Kind.guarantees.required (program [] ⟨"felt252_add", []⟩) .reference
  let atSite := fun i => approved.forStatement i
  require (V1.ScopeUses.collect 15 atSite == approved) "lost producer or last consumer"
  for (j,k) in [(9,14), (11,13), (13,14)] do
    let moved : V1.ScopeUses := approved.map fun (i,s) => (if i == k then j else i, s)
    require (moved.summary == approved.summary && moved != approved) "same totals at different statements"
  require (V1.ProofScope.classify .wordWitness == some .deferred &&
    V1.ProofScope.classify .arrayNew == some .allocation &&
    V1.ProofScope.classify .arrayAppend == none) "incorrect static requirements"

def main : IO Unit := do
  scopeControls
  conversions
  alignment
  scalarConstants
  pairConstants
  arithmetic
  let scalar : List (Nat × V1.Decl) := [(7, ⟨"felt252", []⟩)]
  for name in ["store_temp", "drop", "dup", "rename"] do
    let d : V1.Decl := ⟨name, [typeId 7]⟩
    check d (some (if name == "store_temp" then "hc-math/store/v1" else "hc-math/structural/v1")) scalar
    check d
    check d none (scalar ++ scalar)
    check d none [(7, ⟨"Array", [typeId 9]⟩), (9, ⟨"felt252", []⟩)]
    check ⟨name, []⟩ none scalar
    check ⟨name, [typeId 7, typeId 7]⟩ none scalar
    check ⟨name, [typeId 8]⟩ none scalar
    let mixed := Lean.Json.mkObj [("Type", Lean.Json.mkObj [("id", Lean.toJson 7)]), ("Value", .null)]
    check ⟨name, [mixed]⟩ none scalar
  for name in ["dup", "drop"] do
    check ⟨name, [typeId 7]⟩ none [(7, ⟨"RangeCheck", []⟩)]
  check ⟨"snapshot_take", [typeId 7]⟩ none scalar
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
