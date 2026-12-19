import HairyCairoChecker.LirSierra.Signature

/-! # Interval and range-check obligations for post-placement arithmetic

All numerical bounds here are closed. A transfer computes the exact
result layout rather than accepting a proposed interval from the
certificate. A narrowing operation must consume and return RangeCheck
on the correct branches. Inputs and outputs of every occurrence, even
on failure edges, have to match. -/

namespace HairyCairoChecker.LirSierra

open HairyCairoSpec.Core

private def prime : Int := HairyCairoSpec.PRIME

private def width128 : Int := 2^128

private def numeric (t : Table) (id : Nat) : Except String Lir.Interval := do
  let decl ← fetch t.types id
  match decl.repr with
  | .bounded r => return r
  | .felt => return ⟨1-prime,prime-1⟩
  | _ =>
    if decl.op == ⟨"bytes31",[]⟩ then return ⟨0,2^248-1⟩
    throw s!"LIR: type {id} is not scalar"

private def unpackNZ (t : Table) (id : Nat) : Except String (Bool × Lir.Interval) := do
  let op := (← fetch t.types id).op
  if let ⟨"NonZero",[.ty a]⟩ := op then return (true,← numeric t a)
  return (false,← numeric t id)

private def bounded (t : Table) (lo hi : Int) (nonzero : Bool := false) : Except String Nat := do
  unless (Lir.Interval.mk lo hi).valid do
    throw "LIR: ambiguous or empty bounded interval"
  let id ← t.require "BoundedInt" [.val lo,.val hi]
  if nonzero then t.require "NonZero" [.ty id] else pure id

private def u32Bounds : List Arg := [.val 0,.val 4294967295]

private def fits (t : Table) (id : Nat) (value : Int) : Except String Unit := do
  let range ← numeric t id
  unless range.lo ≤ value && value ≤ range.hi do throw "LIR: out-of-range constant"

-- Equal-sized members can still have incompatible numerical domains.
-- Validate each child by concrete type, independently of the registry's
-- eventual cell count and evaluation of the complete literal.
private def payloadOf (t : Table) (expected : Nat) (arg : Arg) : Except String (List Arg) := do
  let .ty id := arg | throw "LIR: missing nested constant type"
  let ⟨"Const", .ty actual :: xs⟩ := (← fetch t.types id).op | throw "LIR: expected nested constant"
  unless expected == actual do throw "LIR: nested literal has wrong member type"
  return xs

-- A nonzero constant may wrap a scalar, a nonidentity point or a
-- concrete u256/u512. A nonzero cell in an unrelated product is not
-- sufficient to specialize NonZero in either pinned compiler.
private def nonzeroLiteral (t : Table) (ty : Nat) (x : Arg) : Except String Unit := do
  let xs ← payloadOf t ty x
  let d ← fetch t.types ty
  let bad := "LIR: invalid nonzero constant"
  match d.op.name,d.op.args with
  | "EcPoint", [] =>
    let [.val _,.val y] := xs | throw bad
    unless y != 0 do throw bad
  | "Struct", .user name :: fields =>
    let is256 := name == 1071017438933873571052977544980627024045949220019505706267713774331285277618
    let is512 := name == 1159897769424095660224076697209220737089719684708254832646669860957835732262
    unless (is256 && xs.length == 2) || (is512 && xs.length == 4) do throw bad
    let limb ← t.require "u128"
    unless fields == List.replicate xs.length (.ty limb) do throw bad
    let mut nz := false
    for part in xs do
      let [.val n] ← payloadOf t limb part | throw bad
      if n != 0 then nz := true
    unless nz do throw bad
  | _, _ =>
    let [.val n] := xs | throw bad
    unless n % prime != 0 do throw bad
    fits t ty n

private def literal (t : Table) (inner : Nat) (payload : List Arg) : Except String Unit := do
  let d ← fetch t.types inner
  match d.op.name,payload with
  | "Struct", xs =>
    let fields ← t.members "Struct" inner
    unless fields.length == xs.length do throw "LIR: constant product arity"
    for field in fields, x in xs do
      let _ ← payloadOf t field x
      pure ()
  | "Enum", [.val tag,x] =>
    unless 0 ≤ tag do throw "LIR: negative constant variant"
    let some ty := (← t.members "Enum" inner)[tag.toNat]? | throw "LIR: unknown constant variant"
    let _ ← payloadOf t ty x
    pure ()
  | "NonZero", [x] =>
    let [.ty ty] := d.op.args | throw "LIR: missing nonzero type"
    nonzeroLiteral t ty x
  | "EcPoint", [.val x,.val y] =>
    unless 0 ≤ x && x < prime && 0 ≤ y && y < prime &&
        ((x == 0 && y == 0) || (y*y - x*x*x - x - HairyCairoSpec.Sierra.Curve.beta) % prime == 0) do
      throw "LIR: invalid point literal"
  | "ClassHash", [.val x] | "ContractAddress", [.val x] =>
    unless 0 ≤ x && x < 2^251 do throw "LIR: invalid address literal"
  | _, [.val x] => fits t inner x
  | _, _ => throw "LIR: malformed literal"

/-- Validate concrete range declarations and their literal producers, even
when the program only passes or drops the resulting values. -/
def verifyIntervals (t : Table) : Except String Unit := do
  for d in t.types do
    match d.op.name,d.op.args with
    | "BoundedInt", [.val lo,.val hi] =>
      let _ ← bounded t lo hi
      unless d.copy && d.drop && !d.zero do throw "LIR: incorrect bounded properties"
    | "BoundedIntGuarantee", args =>
      unless args == u32Bounds && !d.copy && !d.drop && !d.zero do
        throw "LIR: invalid bounded guarantee"
    | "Const", .ty inner :: payload => literal t inner payload
    | _, _ => pure ()

private def rangeOp (t : Table) (name : String) (a b : Nat) :
    Except String Nat := do
  if name == "bounded_int_mul" then
    let (nz,l) ← unpackNZ t a
    let (nz',r) ← unpackNZ t b
    unless nz == nz' do throw "LIR: mixed nonzero operands"
    let range := Lir.BoundedOp.mul.image l r
    return ← bounded t range.lo range.hi nz
  let l ← numeric t a
  let r ← numeric t b
  let arith := if name == "bounded_int_add" then Lir.BoundedOp.add else Lir.BoundedOp.sub
  let range := arith.image l r
  bounded t range.lo range.hi

private def divRem (t : Table) (a b : Nat) : Except String (Nat × Nat) := do
  let x ← numeric t a
  let y ← numeric t b
  unless x.lo ≥ 0 && y.lo ≥ 0 && y.hi ≥ 1 do throw "LIR: invalid division domain"
  let q := x.quotient y
  let r := y.remainder
  -- A valid strategy bounds either the divisor, the quotient, or the
  -- ceiling of sqrt(x.hi+1). Compare the third bound by squaring.
  let root := min (width128-1) ((prime-1)/width128)
  unless q.hi < width128 && y.hi ≤ width128 &&
      ((y.hi+1)*width128 < prime || (q.hi+1)*width128 < prime || x.hi+1 ≤ root*root) do
    throw "LIR: no bounded division range-check strategy"
  return (← bounded t q.lo q.hi, ← bounded t r.lo r.hi)

private def downcast (t : Table) (a b : Nat) : Except String Unit := do
  let x ← numeric t a
  let y ← numeric t b
  let width := min x.hi y.hi - max x.lo y.lo + 1
  let source := x.hi - x.lo + 1
  unless 0 < width && width ≤ width128 &&
      (source ≤ width128 || (source ≥ prime && width < prime % (width128 - 1))) do
    throw "LIR: unsupported downcast bounds"

private def wordWidths : List (String × Nat) :=
  [("u8",8),("u16",16),("u32",32),("u64",64),("u128",128),
   ("i8",8),("i16",16),("i32",32),("i64",64),("i128",128)]

private def integerOp (t : Table) (op : Op) (args : List Nat) (branches : List (List Nat))
    (key : String) (width : Nat) (suffix : String) : Except String Unit := do
  let i ← t.require key
  let exactSig := exactTypes op.name args branches
  let single := fun xs ys => exactSig xs [ys]
  let unsigned := key.startsWith "u"
  if suffix == "const" then
    let [.val n] := op.args | throw "LIR: expected one constant"
    fits t i n
    return ← single [] [i]
  unless op.args.isEmpty do throw "LIR: unexpected integer generics"
  match suffix with
  | "eq" => exactSig [i,i] [[],[]]
  | "is_zero" => exactSig [i] [[],[← t.require "NonZero" [.ty i]]]
  | "wide_mul" =>
    let larger := (if unsigned then "u" else "i") ++ toString (width * 2)
    single [i,i] [← t.require larger]
  | "overflowing_add" | "overflowing_sub" | "overflowing_add_impl" | "overflowing_sub_impl" =>
    let rc ← t.require "RangeCheck"
    exactSig [rc,i,i] (List.replicate (if unsigned then 2 else 3) [rc,i])
  | "diff" =>
    let rc ← t.require "RangeCheck"
    let u ← t.require ("u" ++ toString width)
    exactSig [rc,i,i] [[rc,u],[rc,u]]
  | "safe_divmod" =>
    let rc ← t.require "RangeCheck"
    single [rc,i,← t.require "NonZero" [.ty i]] [rc,i,i]
  | "to_felt252" => single [i] [← t.require "felt252"]
  | "try_from_felt252" =>
    let rc ← t.require "RangeCheck"
    exactSig [rc,← t.require "felt252"] [[rc,i],[rc]]
  | "sqrt" =>
    let rc ← t.require "RangeCheck"
    let root ← t.require ("u" ++ toString (max 8 (width/2)))
    single [rc,i] [rc,root]
  | "bitwise" =>
    let bw ← t.require "Bitwise"
    single [bw,i,i] [bw,i,i,i]
  | _ => throw s!"LIR: unsupported integer operation {op.name}"

/-- Check all inferred and explicitly range-checked integer boundaries,
including both branches of casts and all verifier tokens. -/
def checkNumeric (t : Table) (op : Op) (args : List Nat) (branches : List (List Nat)) :
    Except String Unit := do
  let exactSig := exactTypes op.name args branches
  let single := fun xs ys => exactSig xs [ys]
  match op.name,op.args with
  | "felt252_is_zero", [] =>
    let f ← t.require "felt252"
    exactSig [f] [[],[← t.require "NonZero" [.ty f]]]
  | "felt252_const", [.val x] =>
    let f ← t.require "felt252"
    fits t f x
    single [] [f]
  | "felt252_add_const", [.val x] | "felt252_sub_const", [.val x]
  | "felt252_mul_const", [.val x] | "felt252_div_const", [.val x] =>
    let f ← t.require "felt252"
    if op.name == "felt252_div_const" && x % prime == 0 then throw "LIR: zero constant divisor"
    fits t f x
    single [f] [f]
  | "upcast", [.ty a,.ty b] =>
    let x ← numeric t a
    let y ← numeric t b
    unless y.lo ≤ x.lo && x.hi ≤ y.hi do throw "LIR: upcast narrows range"
    single [a] [b]
  | "downcast", [.ty a,.ty b] =>
    downcast t a b
    let rc ← t.require "RangeCheck"
    exactSig [rc,a] [[rc,b],[rc]]
  | "bounded_int_add", [.ty a,.ty b] | "bounded_int_sub", [.ty a,.ty b]
  | "bounded_int_mul", [.ty a,.ty b] => single [a,b] [← rangeOp t op.name a b]
  | "bounded_int_div_rem", [.ty a,.ty b] =>
    let (q,r) ← divRem t a b
    let rc ← t.require "RangeCheck"
    single [rc,a,← t.require "NonZero" [.ty b]] [rc,q,r]
  | "bounded_int_constrain", [.ty a,.val k] =>
    let (nz,x) ← unpackNZ t a
    unless x.lo < k && k ≤ x.hi do throw "LIR: invalid range split"
    let rc ← t.require "RangeCheck"
    let (l,r) := x.splitAt k
    exactSig [rc,a] [[rc,← bounded t l.lo l.hi nz],[rc,← bounded t r.lo r.hi nz]]
  | "bounded_int_trim_min", [.ty a] | "bounded_int_trim_max", [.ty a] =>
    let x ← numeric t a
    let result := x.trim (op.name == "bounded_int_trim_max")
    let dst ← bounded t result.lo result.hi
    exactSig [a] [[],[dst]]
  | "bounded_int_is_zero", [.ty a] =>
    let x ← numeric t a
    unless x.lo ≤ 0 && x.hi ≥ 0 do throw "LIR: zero outside type"
    exactSig [a] [[],[← t.require "NonZero" [.ty a]]]
  | "bounded_int_wrap_non_zero", [.ty a] =>
    let x ← numeric t a
    unless x.lo > 0 || x.hi < 0 do throw "LIR: nonzero proof includes zero"
    single [a] [← t.require "NonZero" [.ty a]]
  | "enum_from_bounded_int", [.ty a] =>
    let variants ← t.members "Enum" a
    single [← bounded t 0 (Int.ofNat variants.length - 1)] [a]
  | "u128_to_u32_guarantees", [] =>
    single [← t.require "u128"] (List.replicate 4 (← t.require "BoundedIntGuarantee" u32Bounds))
  | "bounded_int_guarantee_verify", bounds =>
    unless bounds == u32Bounds do throw "LIR: only u32 guarantees are supported"
    let rc ← t.require "RangeCheck"
    single [rc,← t.require "BoundedIntGuarantee" bounds] [rc]
  | _, _ =>
    let key :: suffix := op.name.splitOn "_" | throw "LIR: empty operation"
    if let some width := wordWidths.lookup key then
      integerOp t op args branches key width (String.intercalate "_" suffix)
    else checkTypes t op args branches

end HairyCairoChecker.LirSierra
