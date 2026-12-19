import HairyCairoChecker.LirSierra.Numeric

/-! # Data, dictionary, ownership and resource-token signatures -/

namespace HairyCairoChecker.LirSierra

/-- A unary type constructor on a concrete type. -/
def Table.wrap (t : Table) (tag : String) (a : Nat) : Except String Nat :=
  t.require tag [.ty a]

/-- Exact product identity, including the user type hash. -/
def Table.record (t : Table) (tag : Nat) (fields : List Nat) : Except String Nat :=
  t.require "Struct" (.user tag :: fields.map Arg.ty)

/-- The tuple user type, also used by fixed-size arrays. -/
def Table.tuple (t : Table) (fields : List Nat) : Except String Nat :=
  t.record 1325343513152088812341467750635149026053683136611136091911357178651207272643 fields

/-- Concrete two-arm core Boolean. -/
def Table.boolean (t : Table) : Except String Nat := do
  let unit ← t.tuple []
  t.require "Enum" [.user 1428587981972971377690703480718106917688158670535227238524565791273937320306,
    .ty unit,.ty unit]

/-- Exact two-limb `core::integer::u256` record. -/
def Table.uint256 (t : Table) : Except String Nat := do
  let limb ← t.require "u128"
  t.record 1071017438933873571052977544980627024045949220019505706267713774331285277618 [limb,limb]

/-- One snapshot of the original array. -/
def Table.view (t : Table) (a : Nat) : Except String Nat := do
  t.snapshot (← t.wrap "Array" a)

/-- Resolve a boxed, fixed-size tuple. -/
def Table.fixedBox (t : Table) (a count : Nat) : Except String Nat := do
  t.wrap "Box" (← t.tuple (List.replicate count a))

private def element (t : Table) (tuple : Nat) : Except String Nat := do
  let x :: xs ← t.members "Struct" tuple | throw "LIR: empty fixed array"
  unless xs.all (· == x) do throw "LIR: heterogeneous fixed array"
  return x

private def boxFields (t : Table) (x : Nat) : Except String (List Nat) := do
  let op := (← fetch t.types x).op
  if let ⟨"Snapshot",[.ty ty]⟩ := op then
    (← t.members "Struct" ty).mapM t.snapshot
  else t.members "Struct" x

private def arrayOp (t : Table) (name : String) (a : Nat)
    (args : List Nat) (branches : List (List Nat)) : Except String Unit := do
  let sig := exactTypes name args branches
  let scalar := fun xs ys => sig xs [ys]
  match name with
  | "array_pop_front" | "array_pop_front_consume" =>
    let arr ← t.wrap "Array" a
    let failure := if name == "array_pop_front" then [arr] else []
    sig [arr] [[arr,← t.wrap "Box" a],failure]
  | "array_snapshot_pop_front" | "array_snapshot_pop_back" =>
    let arr ← t.view a
    sig [arr] [[arr,← t.wrap "Box" (← t.snapshot a)],[arr]]
  | "array_snapshot_multi_pop_front" | "array_snapshot_multi_pop_back" =>
    let arr ← t.view (← element t a)
    let rc ← t.require "RangeCheck"
    let boxed ← t.snapshot (← t.wrap "Box" a)
    sig [rc,arr] [[rc,arr,boxed],[rc,arr]]
  | "array_len" => scalar [← t.view a] [← t.require "u32"]
  | "array_get" =>
    let idx ← t.require "u32"
    let rc ← t.require "RangeCheck"
    sig [rc,← t.view a,idx] [[rc,← t.wrap "Box" (← t.snapshot a)],[rc]]
  | "array_slice" =>
    let idx ← t.require "u32"
    let rc ← t.require "RangeCheck"
    let arr ← t.view a
    sig [rc,arr,idx,idx] [[rc,arr],[rc]]
  | "span_from_tuple" =>
    scalar [← t.wrap "Box" (← t.snapshot a)] [← t.view (← element t a)]
  | "tuple_from_span" =>
    sig [← t.view (← element t a)] [[← t.snapshot (← t.wrap "Box" a)],[]]
  | _ => throw s!"LIR: unknown array operation {name}"

private def dictionary (t : Table) (name : String) (a : Nat)
    (args : List Nat) (branches : List (List Nat)) : Except String Unit := do
  let scalar := fun xs ys => exactTypes name args branches xs [ys]
  match name with
  | "felt252_dict_new" =>
    let arena ← t.require "SegmentArena"
    scalar [arena] [arena,← t.wrap "Felt252Dict" a]
  | "felt252_dict_entry_get" =>
    scalar [← t.wrap "Felt252Dict" a,← t.require "felt252"] [← t.wrap "Felt252DictEntry" a,a]
  | "felt252_dict_entry_finalize" =>
    scalar [← t.wrap "Felt252DictEntry" a,a] [← t.wrap "Felt252Dict" a]
  | "felt252_dict_squash" =>
    let tokens ← ["RangeCheck","GasBuiltin","SegmentArena"].mapM (fun tag => t.require tag)
    scalar (tokens ++ [← t.wrap "Felt252Dict" a]) (tokens ++ [← t.wrap "SquashedFelt252Dict" a])
  | "squashed_felt252_dict_entries" =>
    let tuple ← t.tuple [← t.require "felt252",a,a]
    scalar [← t.wrap "SquashedFelt252Dict" a] [← t.wrap "Array" tuple]
  | _ => throw s!"LIR: unknown dictionary operation {name}"

/-- Check storage, dictionary, array, nullable and gas operations in the
native data path. Each syscall or builtin cursor occupies its real slot. -/
def checkData (t : Table) (op : Op) (args : List Nat) (branches : List (List Nat)) :
    Except String Unit := do
  let sig := exactTypes op.name args branches
  let single := fun xs ys => sig xs [ys]
  match op.name,op.args with
  | "into_box", [.ty a] | "local_into_box", [.ty a] => single [a] [← t.wrap "Box" a]
  | "unbox", [.ty a] => single [← t.wrap "Box" a] [a]
  | "struct_boxed_deconstruct", [.ty a] =>
    single [← t.wrap "Box" a] (← (← boxFields t a).mapM (t.wrap "Box"))
  | "box_forward_snapshot", [.ty a] | "nullable_forward_snapshot", [.ty a] =>
    let wrap := t.wrap (if op.name == "box_forward_snapshot" then "Box" else "Nullable")
    single [← t.snapshot (← wrap a)] [← wrap (← t.snapshot a)]
  | "null", [.ty a] => single [] [← t.wrap "Nullable" a]
  | "nullable_from_box", [.ty a] => single [← t.wrap "Box" a] [← t.wrap "Nullable" a]
  | "match_nullable", [.ty a] => sig [← t.wrap "Nullable" a] [[],[← t.wrap "Box" a]]
  | "array_get", [.ty a] | "array_len", [.ty a] | "array_slice", [.ty a]
  | "array_pop_front", [.ty a] | "array_pop_front_consume", [.ty a]
  | "array_snapshot_pop_front", [.ty a] | "array_snapshot_pop_back", [.ty a]
  | "array_snapshot_multi_pop_front", [.ty a] | "array_snapshot_multi_pop_back", [.ty a]
  | "span_from_tuple", [.ty a] | "tuple_from_span", [.ty a] =>
    arrayOp t op.name a args branches
  | "felt252_dict_new", [.ty a] | "felt252_dict_entry_get", [.ty a]
  | "felt252_dict_entry_finalize", [.ty a] | "felt252_dict_squash", [.ty a]
  | "squashed_felt252_dict_entries", [.ty a] => dictionary t op.name a args branches
  | "int_range_try_new", [.ty a] | "int_range_pop_front", [.ty a] =>
    let .bounded range := (← fetch t.types a).repr | throw "LIR: expected integer range element"
    let interval ← t.wrap "IntRange" a
    if op.name == "int_range_pop_front" then sig [interval] [[],[interval,a]]
    else
      unless range.hi-range.lo < 2^128 do throw "LIR: integer range too wide"
      let rc ← t.require "RangeCheck"
      sig [rc,a,a] [[rc,interval],[rc,interval]]
  | "bool_not_impl", [] =>
    let b ← t.boolean
    single [b] [b]
  | "bool_and_impl", [] | "bool_or_impl", [] | "bool_xor_impl", [] =>
    let b ← t.boolean
    single [b,b] [b]
  | "bool_to_felt252", [] => single [← t.boolean] [← t.require "felt252"]
  | "get_available_gas", [] | "get_unspent_gas", [] =>
    let g ← t.require "GasBuiltin"
    single [g] [g,← t.require "u128"]
  | "gas_reserve_create", [] =>
    let rc ← t.require "RangeCheck"
    let g ← t.require "GasBuiltin"
    sig [rc,g,← t.require "u128"] [[rc,g,← t.require "GasReserve"],[rc,g]]
  | "gas_reserve_utilize", [] =>
    let g ← t.require "GasBuiltin"
    single [g,← t.require "GasReserve"] [g]
  | "print", [] => single [← t.wrap "Array" (← t.require "felt252")] []
  | "trace", [.val _] => single [] []
  | "unsafe_panic", [] => sig [] []
  | _, _ => checkNumeric t op args branches

end HairyCairoChecker.LirSierra
