import HairyCairoChecker.Math.CompositeShape
import HairyCairoSpec.Refine.MathReinterpret

/-! # Resolve nominal conversions without inferring a type from its width -/

namespace HairyCairoChecker.Math.Reinterpret

open HairyCairoSpec HairyCairoSpec.Refine MathReinterpret V1
open Composite (Arg unique)

/-- Version of the local conversion contract. -/
def version := "hc-math/reinterpret/v1"

/-- Canonical declaration for each operation. -/
def name : Op → String
  | .bytes => "bytes31_to_felt252"
  | .storage => "storage_address_to_felt252"
  | .base => "storage_address_from_base"
  | .m31 => "qm31_from_m31"
  | .guarantee => "into_u96_guarantee"
  | .boxView => "box_forward_snapshot"
  | .nullableView => "nullable_forward_snapshot"
  | .nullableBox => "nullable_from_box"
  | .entries => "squashed_felt252_dict_entries"
  | .init256 => "sha256_state_handle_init"
  | .digest256 => "sha256_state_handle_digest"
  | .init512 => "sha512_state_handle_init"
  | .digest512 => "sha512_state_handle_digest"

private def ty (p : V1.Sierra) (kind : String) (args : List Arg := [])
    (width := 1) (copy := true) (drop := true) : Option Nat := do
  let n ← unique p.types kind args
  guard (p.sizes.lookup n == some ⟨width,true⟩ &&
    p.declared.lookup n == some [true,drop,copy,false])
  return n

private def tuple (p : V1.Sierra) (element count : Nat) :=
  ty p "Struct" (.user 1325343513152088812341467750635149026053683136611136091911357178651207272643 ::
    List.replicate count (.ty element)) count

private def state (p : V1.Sierra) (bits : Nat) (wrap : Bool) : Option (Nat × Nat) := do
  let word ← ty p s!"u{bits / 8}"
  let raw ← ty p "Box" [.ty (← tuple p word 8)]
  let handle ← ty p s!"Sha{bits}StateHandle"
  return if wrap then (raw,handle) else (handle,raw)

private def snapshot (p : V1.Sierra) (kind : String) (id : Nat) : Option (Nat × Nat) := do
  let shape ← Composite.shape p id
  guard (shape.slot.2 > 0 && !shape.copy)
  let wrapped ← ty p kind [.ty id] 1 false
  let source ← ty p "Snapshot" [.ty wrapped]
  let target ← ty p kind [.ty (← Composite.view p shape)]
  return (source,target)

/-- Resolve the full type constructors and their parameters. The U96
specialization accepts precisely the complete unsigned 96-bit interval.
The dictionary specialization requires felt252 values. -/
def endpoints (p : V1.Sierra) : Op → List Arg → Option (Nat × Nat)
  | .bytes, [] => do return (← ty p "bytes31", ← ty p "felt252")
  | .storage, [] => do return (← ty p "StorageAddress", ← ty p "felt252")
  | .base, [] => do return (← ty p "StorageBaseAddress", ← ty p "StorageAddress")
  | .m31, [] => do return (← ty p "BoundedInt" [.value 0,.value (2^31-2)], ← ty p "qm31")
  | .guarantee, [.ty id] => do
    guard (ty p "BoundedInt" [.value 0,.value (2^96-1)] == some id)
    return (id,← ty p "U96Guarantee" [] 1 false false)
  | .init256, [] => state p 256 true
  | .digest256, [] => state p 256 false
  | .init512, [] => state p 512 true
  | .digest512, [] => state p 512 false
  | .boxView, [.ty id] => snapshot p "Box" id
  | .nullableView, [.ty id] => snapshot p "Nullable" id
  | .nullableBox, [.ty id] => do
    let shape ← Composite.shape p id
    guard (shape.slot.2 > 0)
    return (← ty p "Box" [.ty id] 1 shape.copy, ← ty p "Nullable" [.ty id] 1 shape.copy)
  | .entries, [.ty id] => do
    guard (ty p "felt252" == some id)
    return (← ty p "SquashedFelt252Dict" [.ty id] 2 false,
      ← ty p "Array" [.ty (← tuple p id 3)] 2 false)
  | _, _ => none

/-- The source and target nominal ids are part of the result. -/
structure Signature where
  /-- Mathematical action. -/
  op : Op
  /-- Input id. -/
  src : Nat
  /-- Output id. -/
  dst : Nat

/-- Recover the actual declaration and reject duplicate keys or ids. -/
def resolve (p : V1.Sierra) (d : V1.Decl) : Option Signature := do
  let op ← ops.find? fun o => name o == d.generic
  let args ← d.args.mapM Composite.argument
  let (src,dst) ← endpoints p op args
  guard (src != dst && (p.types.map Prod.fst).Nodup && (p.declared.map Prod.fst).Nodup &&
    (p.sizes.map Prod.fst).Nodup && (p.libfuncs.map Prod.fst).Nodup)
  discard <| unique p.libfuncs d.generic args
  return ⟨op,src,dst⟩

/-- Verify the full typed operand and result for a proposed application. -/
def check (rules : String) (k : Signature) (arg out : Nat × Sierra.Value) : Prop :=
  rules = version ∧ arg.1 = k.src ∧ out.1 = k.dst ∧ Input k.op arg.2 ∧
    out.2 = arg.2 ∧ Output k.op out.2

/-- Local, inhabited, constructive rule. The implementation and both
nominal endpoints are fixed independently of any submitted result. -/
def Evidence (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) (k : Signature) : Prop :=
  resolve p d = some k ∧ p.implFor d ctx = some .passthrough ∧
  (∃ v, Input k.op v) ∧ ∀ v, Input k.op v →
    check version k (k.src,v) (k.dst,v) ∧
    MathUnsigned.Exact Sierra.passthrough [v] ⟨0,[v]⟩ ∧ Realized v

theorem complete {p : V1.Sierra} {d : V1.Decl} {ctx : ImplCtx} {k : Signature}
    (found : resolve p d = some k) (impl : p.implFor d ctx = some .passthrough) :
    Evidence p d ctx k :=
  ⟨found,impl,inhabited k.op,fun v h =>
    ⟨⟨rfl,rfl,rfl,h,rfl,(typed h).1⟩,exact_result v,realized h⟩⟩

end HairyCairoChecker.Math.Reinterpret
