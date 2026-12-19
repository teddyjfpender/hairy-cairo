import HairyCairoChecker.LirSierra.Format

/-! # Local type obligations at the Lowered boundary

Types are indices into the concrete layout table. In particular the
signature for a call is obtained from the named function, and a store's
result must preserve the operand's concrete interval. -/

namespace HairyCairoChecker.LirSierra

open HairyCairoChecker.V1

/-- Look up a unique concrete type, without trusting its supplied debug name. -/
def Table.require (t : Table) (name : String) (args : List Arg := []) : Except String Nat := do
  let some i := t.ids[Op.mk name args]? | throw s!"LIR: missing type {name}"
  return i

/-- Snapshot of a copyable type uses the original layout. -/
def Table.snapshot (t : Table) (id : Nat) : Except String Nat := do
  if (← fetch t.types id).copy then return id
  t.require "Snapshot" [.ty id]

/-- Fields of a concrete product or sum in declaration order. -/
def Table.members (t : Table) (tag : String) (id : Nat) : Except String (List Nat) := do
  let op := (← fetch t.types id).op
  unless op.name == tag do throw s!"LIR: expected {tag}"
  let .user _ :: fields := op.args | throw s!"LIR: unnamed {tag}"
  fields.mapM fun a => do
    let .ty i := a | throw "LIR: malformed member layout"
    return i

private def unwrap (t : Table) (tag : String) (id : Nat) : Except String (Bool × Nat) := do
  let op := (← fetch t.types id).op
  if op.name != tag then return (false,id)
  let [.ty x] := op.args | throw s!"LIR: malformed {tag}"
  return (true,x)

private def variants (t : Table) (tag : String) (id : Nat) :
    Except String (Nat × List (List Nat)) := do
  let (boxed,inner) ← if tag == "enum_match_v2" then unwrap t "Box" id else pure (false,id)
  let (snap,base) ← if tag == "enum_match_v2" || tag == "enum_boxed_match" then
      unwrap t "Snapshot" inner else pure (false,id)
  let snap := snap || tag == "enum_snapshot_match"
  let box := boxed || tag == "enum_boxed_match"
  let wrap := fun x => do
    let y ← if snap then t.snapshot x else pure x
    if box then t.require "Box" [.ty y] else pure y
  let input ← if tag == "enum_match_v2" then pure id else wrap base
  let arms ← (← t.members "Enum" base).mapM fun x => do pure [← wrap x]
  return (input,arms)

/-- Require a complete argument and branch tuple, including empty branches. -/
def exactTypes (name : String) (actual : List Nat) (results : List (List Nat))
    (inputs : List Nat) (branches : List (List Nat)) : Except String Unit := do
  unless actual == inputs && results == branches do
    throw s!"LIR: {name} signature mismatch {actual} → {results}, expected {inputs} → {branches}"

private def callTypes (t : Table) (tag : String) (id : Nat) :
    Except String (List Nat × List Nat) := do
  let fn ← fetch t.functions id
  let extra ← if tag == "coupon_call" then do pure [← t.require "Coupon" [.fn id]] else pure []
  return (fn.params.map (·.2) ++ extra,fn.rets)

private def word (t : Table) (name : String) : Except String Nat := t.require name

/-- Independently specialize memory, copy/drop, control and arithmetic operations. -/
def checkTypes (t : Table) (op : Op) (args : List Nat) (branches : List (List Nat)) :
    Except String Unit := do
  let require := exactTypes op.name args branches
  let single := fun xs ys => require xs [ys]
  match op.name, op.args with
  | "store_temp", [.ty a] =>
    unless (← fetch t.types a).storable do throw "LIR: non-storable temporary"
    single [a] [a]
  | "rename", [.ty a] => single [a] [a]
  | "dup", [.ty a] =>
    unless (← fetch t.types a).copy do throw "LIR: illegal copy"
    single [a] [a,a]
  | "drop", [.ty a] =>
    unless (← fetch t.types a).drop do throw "LIR: illegal drop"
    single [a] []
  | "snapshot_take", [.ty a] => single [a] [a,← t.snapshot a]
  | "alloc_local", [.ty a] => single [] [← t.require "Uninitialized" [.ty a]]
  | "store_local", [.ty a] => single [← t.require "Uninitialized" [.ty a],a] [a]
  | "finalize_locals", [] | "revoke_ap_tracking", [] | "disable_ap_tracking", []
  | "enable_ap_tracking", [] | "branch_align", [] | "jump", [] => single [] []
  | "function_call", [.fn f] | "coupon_call", [.fn f] =>
    let (ps,rs) ← callTypes t op.name f
    single ps rs
  | "coupon_buy", [.ty a] | "coupon_refund", [.ty a] =>
    let ⟨"Coupon",[.fn _]⟩ := (← fetch t.types a).op | throw "LIR: not a coupon"
    if op.name == "coupon_buy" then single [] [a] else single [a] []
  | "felt252_add", [] | "felt252_sub", [] | "felt252_mul", [] | "felt252_div", [] =>
    let f ← word t "felt252"
    let b ← if op.name == "felt252_div" then t.require "NonZero" [.ty f] else pure f
    single [f,b] [f]
  | "const_as_immediate", [.ty a] | "const_as_box", [.ty a,.val _] =>
    let ⟨"Const",.ty ty :: _⟩ := (← fetch t.types a).op | throw "LIR: expected const"
    let out ← if op.name == "const_as_box" then t.require "Box" [.ty ty] else pure ty
    single [] [out]
  | "struct_construct", [.ty a] => single (← t.members "Struct" a) [a]
  | "struct_deconstruct", [.ty a] => single [a] (← t.members "Struct" a)
  | "struct_snapshot_deconstruct", [.ty a] =>
    single [← t.snapshot a] (← (← t.members "Struct" a).mapM t.snapshot)
  | "enum_init", [.ty a,.val tag] =>
    unless tag ≥ 0 do throw "LIR: negative variant"
    let some field := (← t.members "Enum" a)[tag.toNat]? | throw "LIR: invalid variant"
    single [field] [a]
  | "enum_match", [.ty a] | "enum_match_v2", [.ty a]
  | "enum_snapshot_match", [.ty a] | "enum_boxed_match", [.ty a] =>
    let (src,rs) ← variants t op.name a
    require [src] rs
  | "unwrap_non_zero", [.ty a] => single [← t.require "NonZero" [.ty a]] [a]
  | "array_new", [.ty a] => single [] [← t.require "Array" [.ty a]]
  | "array_append", [.ty a] =>
    let arr ← t.require "Array" [.ty a]
    single [arr,a] [arr]
  | "withdraw_gas", [] | "withdraw_gas_all", [] =>
    let rc ← word t "RangeCheck"
    let gas ← word t "GasBuiltin"
    let extra ← if op.name == "withdraw_gas_all" then do pure [← word t "BuiltinCosts"] else pure []
    require ([rc,gas] ++ extra) [[rc,gas],[rc,gas]]
  | "redeposit_gas", [] =>
    let g ← word t "GasBuiltin"
    single [g] [g]
  | "get_builtin_costs", [] => single [] [← word t "BuiltinCosts"]
  | _, _ => throw s!"LIR: unsupported specialization {op.name}"

end HairyCairoChecker.LirSierra
