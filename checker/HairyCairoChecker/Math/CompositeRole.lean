import HairyCairoChecker.Math.InspectDispatch
import HairyCairoChecker.Math.ProducerSignature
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

/-- Producers whose types come from the exact type tree or from a rule of
their own, and every transport. -/
private def resolved (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) : Option Role := do
  match ← key d with
  | ("function_call",[.fn fn]) => callee p d fn
  | ("alloc_local",[.ty id]) | ("store_local",[.ty id]) =>
    let value ← opaqueShape p id
    let slot ← unique p.types "Uninitialized" [.ty id]
    let local_ ← opaqueShape p slot
    guard (local_.slot.2 == value.slot.2)
    if d.generic == "store_local" then
      guard (p.implFor d ctx == some .storeLocal)
      return ⟨[slot,id],[[id]],false⟩
    let some (.allocLocal _ n) := p.implFor d ctx | none
    guard (n == value.slot.2)
    return ⟨[],[[slot]],false⟩
  | ("get_builtin_costs",[]) =>
    let some (.getBuiltinCosts _) := p.implFor d ctx | none
    return ⟨[],[[← NarrowSource.scalarId p "BuiltinCosts" true]],false⟩
  | ("hades_permutation",[]) =>
    guard (p.implFor d ctx == some (.builtin .poseidon))
    let lane ← NarrowSource.scalarId p "felt252" true
    let state ← NarrowSource.scalarId p "Poseidon" false
    return ⟨[state,lane,lane,lane],[[state,lane,lane,lane]],false⟩
  | ("felt252_dict_new",[.ty v]) | ("felt252_dict_entry_finalize",[.ty v]) =>
    let dict ← unique p.types "Felt252Dict" [.ty v]
    discard <| opaqueShape p dict
    if d.generic == "felt252_dict_new" then
      guard (p.implFor d ctx == some .dictNew)
      let arena ← NarrowSource.scalarId p "SegmentArena" false
      return ⟨[arena],[[arena,dict]],false⟩
    guard (p.implFor d ctx == some .dictFinalize)
    let entry ← unique p.types "Felt252DictEntry" [.ty v]
    discard <| opaqueShape p entry
    discard <| opaqueShape p v
    return ⟨[entry,v],[[dict]],false⟩
  | ("enum_match",[.ty _]) | ("enum_snapshot_match",[.ty _]) | ("enum_match_v2",[.ty _]) =>
    let l ← Inspect.specialize p d
    guard (p.implFor d ctx == some (Inspect.impl ctx l))
    return ⟨[l.id],l.arms.map (fun m => [m.1]),true⟩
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

/-- A closed producer inventory. Unknown operations and alternative generic
arguments fail. The caller's receipt validates the selected actual branch.
An operation without an entry above can only be a boundary: `transport` is
never set from the table of declared types. -/
def role (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) : Option Role :=
  resolved p d ctx <|> (producerTypes p d ctx).map fun k => ⟨k.inputs,k.outputs,false⟩

end HairyCairoChecker.Math.Composite
