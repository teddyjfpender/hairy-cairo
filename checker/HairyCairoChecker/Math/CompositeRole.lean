import HairyCairoChecker.Math.CompositeShape
import HairyCairoChecker.Math.Cast
import HairyCairoChecker.Math.BoundedArithmetic
import HairyCairoChecker.Math.Downcast
import HairyCairoChecker.Math.Integer

/-! # Nominal producing signatures for composite transport

Recover slot identities from the exact preceding declarations. Follow
transport operations through their own operands. A typed call return or
a distinct primitive's declared output is a local boundary, never a
claim of the function's semantics, payload validity or heap ownership.
-/

namespace HairyCairoChecker.Math.Composite

open HairyCairoSpec HairyCairoSpec.Math.Composite HairyCairoSpec.Refine V1

/-- Signature of one producing statement, including every positional result. -/
structure Role where
  /-- All argument type IDs in declaration order. -/
  inputs : List Nat
  /-- Complete branch and output tuple. -/
  outputs : List (List Nat)
  /-- A packet operation requires provenance for each of its inputs.
  Other recognized producers delimit the local assertion. -/
  transport : Bool
  deriving DecidableEq

/-- Exact specialized operand and result types, before erasing the tags. -/
def transport (r : Rule) : Role :=
  ⟨r.inputs.map Prod.fst,[r.outputs.map Prod.fst],true⟩

private def callee (p : V1.Sierra) (d : V1.Decl) (id : Nat) : Option Role := do
  let f ← calleeOf p d
  guard (f.id == id && (p.funcs.filter (·.id == id)).length == 1)
  guard ((p.funcs.filter (·.entry == f.entry)).length == 1 && f.entry < p.stmts.size)
  guard (f.params.map Prod.fst).Nodup
  return ⟨f.params.map Prod.snd,[f.rets],false⟩

private def array (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (id : Nat) : Option Role := do
  let elem ← shape p id
  let a ← unique p.types "Array" [.ty id]
  let descriptor ← shape p a
  let built ← p.implFor d ctx
  match d.generic with
  | "array_new" =>
    guard (built == .arrayNew)
    return ⟨[],[[a]],false⟩
  | "array_len" =>
    guard (built == .arrayLen elem.slot.2)
    let u32 ← NarrowSource.scalarId p "u32" true
    return ⟨[← view p descriptor],[[u32]],false⟩
  | "array_get" | "array_slice" =>
    let u32 ← NarrowSource.scalarId p "u32" true
    let rc ← NarrowSource.scalarId p "RangeCheck" false
    let source ← view p descriptor
    if d.generic == "array_slice" then
      guard (built == .arraySlice elem.slot.2)
      return ⟨[rc,source,u32,u32],[[rc,source],[rc]],false⟩
    let box ← unique p.types "Box" [.ty (← view p elem)]
    discard <| shape p box
    guard (built == .arrayGet elem.slot.2)
    return ⟨[rc,source,u32],[[rc,box],[rc]],false⟩
  | "array_append" =>
    guard (built == .arrayAppend)
    return ⟨[a,id],[[a]],false⟩
  | "array_pop_front" | "array_pop_front_consume" |
    "array_snapshot_pop_front" | "array_snapshot_pop_back" =>
    let snap := d.generic == "array_snapshot_pop_front" || d.generic == "array_snapshot_pop_back"
    let consume := d.generic == "array_pop_front_consume"
    let source ← if snap then view p descriptor else pure a
    let t ← if snap then view p elem else pure id
    let box ← unique p.types "Box" [.ty t]
    discard <| shape p box
    let expected := if d.generic == "array_snapshot_pop_back" then Impl.arrayPopBack elem.slot.2
      else .arrayPopFront elem.slot.2 consume
    guard (built == expected)
    return ⟨[source],[[source,box],if consume then [] else [source]],false⟩
  | _ => none

private def matchEnum (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (id : Nat) : Option Role := do
  let s ← shape p id
  guard (s.kind == "Enum")
  let widths := s.fields.map Prod.snd
  if d.generic == "enum_match_v2" then
    guard (p.implFor d ctx == some (.enumV2 false widths (ctx.code ()).toArray))
    return ⟨[id],s.fields.map (fun m => [m.1]),true⟩
  let expected ← match widths with
    | [] => none
    | [n] => some (Impl.enumMatchOne n)
    | [x,y] => some (.enumMatch (max x y) x y)
    | ws =>
      let offsets := (List.range (ws.length-1)).map fun i => (ctx.code ()).getD (2+2*i) 0
      some (.enumMatchN (ws.foldl max 0) ws offsets)
  guard (p.implFor d ctx == some expected)
  return ⟨[id],s.fields.map (fun m => [m.1]),true⟩

private def numeric (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) : Option Role := do
  let k ← Integer.resolve p d ctx
  let word := fun n => NarrowSource.scalarId p n true
  let field := word "felt252"
  let cursor := NarrowSource.scalarId p "RangeCheck" false
  match k with
  | .field _ =>
    let f ← field
    return ⟨[f,f],[[f]],false⟩
  | .mk w op =>
    let t ← word ((if k.signed then "i" else "u") ++ toString w.bits)
    match op with
    | .toField | .signedTo => return ⟨[t],[[← field]],false⟩
    | .add | .sub | .overflow _ =>
      let rc ← cursor
      return ⟨[rc,t,t],List.replicate (if k.signed then 3 else 2) [rc,t],false⟩
    | .div =>
      let rc ← cursor
      let nz ← unique p.types "NonZero" [.ty t]
      discard <| shape p nz
      return ⟨[rc,t,nz],[[rc,t,t]],false⟩
    | .sqrt =>
      let rc ← cursor
      let root ← word s!"u{max 8 (w.bits / 2)}"
      return ⟨[rc,t],[[rc,root]],false⟩
    | .mul | .signedMul =>
      let wide ← word ((if k.signed then "i" else "u") ++ toString (2 * w.bits))
      return ⟨[t,t],[[wide]],false⟩
    | _ => none
  | _ => none

/-- A closed producer inventory. Unknown operations and alternative generic
arguments fail. The caller's receipt validates the selected actual branch. -/
def role (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) : Option Role := do
  match ← key d with
  | ("function_call",[.fn fn]) => callee p d fn
  | ("enum_match",[.ty id]) | ("enum_match_v2",[.ty id]) => matchEnum p d ctx id
  | ("const_as_immediate",[.ty _]) =>
    let n ← (ScalarConstant.resolve p d ctx).map (·.result) <|>
      (PairConstant.resolve p d ctx).map (·.result)
    return ⟨[],[[n]],false⟩
  | ("upcast",[.ty _,.ty _]) | ("unwrap_non_zero",[.ty _]) =>
    let s ← Cast.resolve p d ctx
    return ⟨[s.source],[[s.target]],false⟩
  | ("unbox",[.ty id]) | ("into_box",[.ty id]) =>
    let a ← shape p id
    let box ← unique p.types "Box" [.ty id]
    discard <| shape p box
    if d.generic == "into_box" then
      guard (p.implFor d ctx == some (.intoBox a.slot.2))
      return ⟨[id],[[box]],false⟩
    guard (p.implFor d ctx == some (.unbox a.slot.2))
    return ⟨[box],[[id]],false⟩
  | ("downcast",[.ty _,.ty _]) =>
    let k ← Downcast.producers p d
    guard (p.implFor d ctx == some k.op)
    return ⟨k.inputs,k.outputs,false⟩
  | ("enum_from_bounded_int",[.ty id]) =>
    let s ← shape p id
    guard (s.kind == "Enum" && s.fields.all (·.2 == 0))
    let n := s.fields.length
    let index ← unique p.types "BoundedInt" [.value 0,.value ((n : Int)-1)]
    discard <| shape p index
    guard (p.implFor d ctx == some (.indexEnum n))
    return ⟨[index],[[id]],false⟩
  | ("bounded_int_add",[.ty _,.ty _]) | ("bounded_int_sub",[.ty _,.ty _]) |
    ("bounded_int_mul",[.ty _,.ty _]) =>
    let s ← BoundedArithmetic.resolve p d ctx
    return ⟨[s.left,s.right],[[s.result]],false⟩
  | (_,[]) => numeric p d ctx
  | (kind,[.ty _]) | (kind,[.ty _,.value _]) =>
    if kind.startsWith "array_" then
      let [.ty id] ← d.args.mapM argument | none
      return ← array p d ctx id
    let r ← specialize p d
    guard (r.Fits && p.implFor d ctx == some (impl r))
    return transport r
  | _ => none

end HairyCairoChecker.Math.Composite
