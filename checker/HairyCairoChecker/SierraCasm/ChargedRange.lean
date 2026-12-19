import HairyCairoChecker.SierraCasm.Automatic
import HairyCairoSpec.Refine.ChargedRanges

/-! # Closed selection of ordered-range steps for funded call graphs

An ordered range is a relational parameter. Its pair of bounds, once
flattened in a successful loop result, may only be unpacked for immediate
disposal. Never infer ordering from that pair of cells.
-/

namespace HairyCairoChecker.V1.Charged.Network

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Refine.TypedFlow

private def unary (d : Decl) : Option Nat := do
  let [t] ← d.args.mapM typeArg | none
  return t

private def rangeAt (p : Sierra) (id : Nat) : Option (Nat × RangeKind) := do
  let r ← Automatic.uniqueType p "IntRange" typeArg [id] 2
  return (r,← Automatic.orderedRange p r)

private def discarded (p : Sierra) (md : Meta) (i id : Nat) : Bool := Id.run do
  let some (.structDeconstruct [2,1,0],_,[⟨none,[x,_,_]⟩]) := sourceAt p md i | return false
  let some (.invoke lf [v] [⟨none,[]⟩]) := p.stmts[i+1]? | return false
  let some d := p.libfuncs.lookup lf | return false
  return x == v && d.generic == "drop" && unary d == some id

private def discardedTy (r : Nat) (k : RangeKind) := Ty.mk (some r) [k.cell,k.cell]

/-- Match all declarations and exact widths. No generic automatic path
dispatches these rules. -/
def rangeRule (p : Sierra) (md : Meta) (i : Nat) (T : Refine.Env Ty) (args : List Nat)
    (d : Decl) : (op : Impl) → Option (Rule op.sem)
  | .intRangeTryNew => do
    guard (d.generic == "int_range_try_new")
    let (r,k) ← rangeAt p (← unary d)
    return k.create r
  | .intRangePop => do
    guard (d.generic == "int_range_pop_front")
    let (r,k) ← rangeAt p (← unary d)
    return k.pop r
  | .dup => do
    guard (d.generic == "dup")
    let id ← unary d
    return copy (.orderedRange id (← Automatic.orderedRange p id))
  | .drop => do
    guard (d.generic == "drop")
    let id ← unary d
    let k ← Automatic.orderedRange p id
    let pair := discardedTy id k
    if T.get args == some [pair] then return erase pair
    return erase (.orderedRange id k)
  | .storeTemp => do
    guard (d.generic == "store_temp")
    let id ← unary d
    if let some k := Automatic.orderedRange p id then return forward (.orderedRange id k)
    let (t,_,_) ← Automatic.rangeResult p id
    return forward (successTy id t)
  | .structConstruct => do
    guard (d.generic == "struct_construct")
    let id ← unary d
    let (r,k,u) ← Automatic.rangeTuple p id
    return pack id [.orderedRange r k,scalar .field,.mk (some u) []]
  | .structDeconstruct [2,1,0] => do
    guard (d.generic == "struct_deconstruct")
    let id ← unary d
    let (r,k,u) ← Automatic.rangeTuple p id
    guard (discarded p md i r)
    return unpack id [discardedTy r k,scalar .field,.mk (some u) []] rfl
  | .enumInit 0 0 => do
    let [a,b] := d.args | none
    guard (d.generic == "enum_init" && valueArg b == some 0)
    let id ← typeArg a
    let (t,_,_) ← Automatic.rangeResult p id
    if h : 2 - t.cells.length = 0 then return (by rw [← h]; exact initSuccess id t)
    else none
  | _ => none

end HairyCairoChecker.V1.Charged.Network
