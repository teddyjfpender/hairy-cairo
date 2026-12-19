import HairyCairoChecker.SierraCasm.Charged
import HairyCairoSpec.Refine.ChargedNetworkCalls
import HairyCairoSpec.Refine.ChargedLocalSteps
import HairyCairoSpec.Refine.ChargedWidths

/-! # Nominal signatures and solved reservations for charged call graphs

The graph may contain arbitrary recursive groups. All user functions
explicitly receive and return both resources. The only permitted effect
outside this family is the separately checked terminal panic allocation.
-/

namespace HairyCairoChecker.V1.Charged.Network

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Sierra
open HairyCairoSpec.Refine.TypedFlow HairyCairoSpec.Refine.Charged

variable {p : Sierra} {md : Meta}

private def interval (p : Sierra) (lo hi : Int) (cell : TypedFlow.Cell) : Option Nat := do
  let n ← Automatic.uniqueType p "BoundedInt" valueArg [lo,hi]
  guard (Automatic.domain p n == some (scalar cell) && Automatic.propertiesMatch p n)
  return n

private def wordRule (p : Sierra) (d : Decl) (w : Width) (op : Impl) :
    Option (Rule op.sem) := do
  let id ← Automatic.uniqueType p s!"u{w.bits}" typeArg []
  guard (Automatic.domain p id == some (scalar (.word w.bits)) && Automatic.propertiesMatch p id)
  let top : Int := ↑(2^w.bits : Nat)-1
  let low := interval p 0 (top-1) w.low
  let high := interval p 1 top w.high
  let select : (kind : Impl) → Option (Rule kind.sem) := fun kind =>
    match kind with
    | .trim k => do
      guard (d.args.mapM typeArg == some [id])
      if d.generic == "bounded_int_trim_min" then
        discard high
        if h : k = 0 then return h.symm ▸ w.trimMin
        else none
      else
        guard (d.generic == "bounded_int_trim_max")
        discard low
        if h : k = top then return h.symm ▸ w.trimMax
        else none
    | .feltBinOp .sub => do
      guard (d.generic == "bounded_int_sub")
      let one ← interval p 1 1 (.positive 1 1 (by decide) false)
      guard (d.args.mapM typeArg == some [← high,one])
      discard low
      return w.decrement
    | .passthrough => do
      guard (d.generic == "upcast")
      let [a,b] ← d.args.mapM typeArg | none
      guard (b == id)
      if high == some a then return w.fromHigh
      guard (low == some a)
      return w.fromLow
    | _ => none
  select op

/-- Exact specializations local to the prepaid evaluator. -/
def extra (p : Sierra) (d : Decl) (op : Impl) : Option (Rule op.sem) :=
  wordRule p d ⟨32,by decide⟩ op <|> wordRule p d ⟨64,by decide⟩ op

private def tuple (p : Sierra) (id : Nat) : Option (List Nat) := do
  let d ← p.types.lookup id
  guard (Automatic.userId d == some
    [1380714691,777545161,640624565,3564344830,2506258596,2515665124,462026948,49159723])
  Automatic.members d "Struct"

private def bool (p : Sierra) (id : Nat) : Bool := Id.run do
  let some d := p.types.lookup id | return false
  let some [a,b] := Automatic.members d "Enum" | return false
  return a == b && tuple p a == some [] && Automatic.userId d == some
    [813480306,3301943960,3129481326,2959812592,2420049613,1538456759,1268401617,52989273]

-- A nominal PanicResult tag is tied to the actual success tuple fields.
private def known (p : Sierra) (id : Nat) : Option Nat := do
  let d ← p.types.lookup id
  let key ← Automatic.userId d
  let [ok,err] ← Automatic.members d "Enum" | none
  let members ← tuple p ok
  let (data,_,_) ← Automatic.successLayout p id
  guard (data.tag == some ok && data.flat)
  let u := fun n id => Automatic.uniqueType p n typeArg [] == some id
  let admitted : Bool := match members with
    | [x] =>
        (u "u64" x && key ==
          [3969743382,3544830239,2759806925,1208203740,1135699262,1974466481,3934784731,32392991]) ||
        (u "u32" x && key ==
          [3312682938,806230876,2089360932,2994379634,832942750,2503675423,3437472202,61571115]) ||
        (bool p x && key ==
          [2984214252,67861114,3303633277,2195645386,3475815924,4211544510,1714441504,11031489]) ||
        (u "felt252" x && key ==
          [3781419609,1294779531,2850182087,4225787322,3600103873,2077540448,3810641450,1056827])
    | [x,y] =>
        u "u32" x && ((bool p y && key ==
          [2171427790,2000559028,1662597721,2524286796,3314400807,2956886785,1803336452,33523189]) ||
        (x == y && key ==
          [3866562707,682093030,1967084813,1531015473,1947202071,3181399250,3434649675,20627443]))
    | [x,y,z] =>
        x == y && tuple p z == some [] && ((u "u64" x && key ==
          [2977387935,459839495,3525046969,2925115314,1265226521,3562343092,3204721687,50324902]) ||
        (u "u32" x && key ==
          [3736850763,3762150161,2035711930,3040588625,3368781930,3386350004,1421025359,18593220]))
    | _ => false
  guard admitted
  return err

/-- Every declaration is classified once and receives its precise end
boundary from the next entry. Helpers need not appear in a suffix. -/
structure Layout where
  /-- Shared nominal types and panic helpers of the original profile. -/
  common : Charged.Layout
  /-- All charged declarations in source order. -/
  book : List Signature
  /-- First statement after each declaration. -/
  ends : List (Nat × Nat)

/-- Resolve a user declaration with the exact solver wallet at its entry. -/
def signature (rates : Pricing p md) (l : Charged.Layout) (f : SFunc) : Option Signature := do
  let s ← Charged.signature p l f
  guard (known p s.id == some l.error)
  let rc :: gas :: args := f.params.map Prod.snd | none
  guard (rc == l.rc && gas == l.gas && decide s.ps.Nodup)
  guard (s.ins.drop 2 |>.all fun t => t.flat && !t.cells.contains .rc && !t.cells.contains .gas)
  guard (args.length + 2 == s.ins.length)
  let w := reserve rates f
  guard (0 ≤ w && w < 2^64)
  return {s with room := w.toNat}

/-- Require positive charged entry sites, a unique terminal maker and
fully accounted entry extents. Each user body is checked separately. -/
def layout (rates : Pricing p md) : Option Layout := do
  let first :: _ := p.funcs | none
  let main ← p.funcs.find? fun f => f.params.length == 2 && f.rets.length == 3
  let loop ← p.funcs.find? fun f => [1,3].any fun offset =>
    (sourceAt p md (f.entry+offset)).any fun (op,_,_) =>
      match op with | .withdrawGas k => k > 0 | _ => false
  let [rc,gas,res] := first.rets | none
  guard (Automatic.uniqueType p "RangeCheck" typeArg [] == some rc && Automatic.gasId p == some gas)
  let field ← Automatic.uniqueType p "felt252" typeArg []
  let error ← known p res
  let [marker,array] ← tuple p error | none
  guard (Automatic.uniqueType p "Array" typeArg [field] 2 == some array)
  let [maker] := p.funcs.filter fun f => f.params == [(0,field)] && f.rets == [error] | none
  let entries := p.funcs.map (·.entry)
  guard (first.entry == 0 && decide entries.Nodup && entries == entries.mergeSort (· ≤ ·) &&
    decide (p.funcs.map (·.id)).Nodup)
  let ends := entries.zip (entries.tail ++ [p.stmts.size])
  guard (p.types.all fun (n,_) => (p.declared.lookup n).isSome && Automatic.propertiesMatch p n)
  let mut wrappers := []
  let mut users := []
  for f in p.funcs do
    let stop ← ends.lookup f.entry
    guard (f.entry < stop)
    if f = maker then guard (stop == f.entry+6)
    else if f.params.isEmpty && f.rets == [error] then
      let (.const word,_,_) ← sourceAt p md f.entry | none
      guard (stop == f.entry+4)
      wrappers := (f,word)::wrappers
    else users := f::users
  guard (!wrappers.isEmpty && decide (wrappers.map Prod.snd).Nodup)
  let common : Charged.Layout := ⟨rc,gas,field,marker,error,first,main,loop,wrappers.reverse,
    maker,(reserve rates first).toNat⟩
  let book ← users.reverse.mapM (signature rates common)
  return ⟨common,book,ends⟩

end HairyCairoChecker.V1.Charged.Network
