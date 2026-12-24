import HairyCairoSpec.Improve.GraphSound
import HairyCairoSpec.Improve.Laws
import HairyCairoSpec.Improve.Rules
import HairyCairoChecker.Gas.Solve
import HairyCairoChecker.Improve.Cover
import HairyCairoChecker.Matching.Blocks

/-! # Two Sierra programs as the improvement checker reads them

Names of libfuncs and types get their meaning here, so this file is part of what a reader of the
theorem has to trust. A declaration without a meaning in `HairyCairoSpec.Improve.Op` stays an
uninterpreted operation: the theorem holds for each meaning, as long as both programs share it.
That is sound only for an operation that leaves the gas counter alone. Each libfunc of 2.22.0 that
takes the counter is therefore modelled or refused, and `tools/check_improvement.py` compares both
lists with the signatures of the pinned compiler. -/

namespace HairyCairoChecker.Improve

open Lean (Json)
open HairyCairoChecker.V1
open HairyCairoSpec.Improve (Op Val Tariff)
open HairyCairoSpec.Simulation (Listing)

/-- A type argument of a declaration. -/
private def firstType (p : Sierra) (d : V1.Decl) : Option V1.Decl := do
  p.types.lookup (← typeArg (← d.args.head?))

/-- Members of a struct type or variants of an enum type, without the name. -/
private def members (kind : String) (d : V1.Decl) : Option (List Nat) :=
  if d.generic == kind then d.args.tail.mapM typeArg else none

private def isWord (p : Sierra) (bits : Nat) (t : Nat) : Bool :=
  match p.types.lookup t with
  | some ⟨g, []⟩ => g == s!"u{bits}"
  | _ => false

/-- The unsigned 256-bit integer: two words, whatever its name. -/
private def isWide (p : Sierra) (d : V1.Decl) : Bool :=
  match members "Struct" d with
  | some [lo, hi] => isWord p 128 lo && isWord p 128 hi
  | _ => false

/-- The value of a constant type built from unsigned words, structs and `NonZero`. -/
def constant (p : Sierra) : Nat → Nat → Option Val
  | 0, _ => none
  | fuel + 1, t => do
    let ⟨"Const", inner :: args⟩ ← p.types.lookup t | none
    let ty ← p.types.lookup (← typeArg inner)
    match ty.generic, args with
    | "u8", [v] | "u16", [v] | "u32", [v] | "u64", [v] | "u128", [v] =>
      let n ← valueArg v
      if 0 ≤ n then some (.word n.toNat) else none
    | "felt252", [v] =>
      let n ← valueArg v
      if 0 ≤ n ∧ n < HairyCairoSpec.PRIME then some (.word n.toNat) else none
    | "BoundedInt", [v] =>
      let n ← valueArg v
      let [lo, hi] := ty.args.filterMap valueArg | none
      if 0 ≤ lo ∧ lo ≤ n ∧ n ≤ hi ∧ hi < HairyCairoSpec.PRIME then some (.word n.toNat) else none
    | "NonZero", [v] => constant p fuel (← typeArg v)
    | "Struct", args => return .list (← args.mapM fun a => do constant p fuel (← typeArg a))
    | _, _ => none

/-- A type of numbers that are not negative. In a cell they are their own representatives. -/
private def isNatural (p : Sierra) (t : Nat) : Bool :=
  [8, 16, 32, 64, 128].any (isWord p · t) || match p.types.lookup t with
    | some ⟨"BoundedInt", args⟩ => match args.map valueArg with
      | [some lo, some hi] => 0 ≤ lo ∧ lo ≤ hi ∧ hi < HairyCairoSpec.PRIME
      | _ => false
    | _ => false

/-- Libfuncs whose branch and results depend on their operands alone, with the number of builtin
cursors, which come first on every branch. Their builtins leave the prover no choice.
`tools/check_improvement.py` compares the cursors with the signatures of the pinned compiler. -/
def functions : List (String × Nat) := [("pedersen", 1), ("hades_permutation", 1),
  ("storage_base_address_from_felt252", 1), ("storage_base_address_const", 0),
  ("storage_address_from_base_and_offset", 0), ("contract_address_const", 0),
  ("class_hash_const", 0),
  ("felt252_sub", 0), ("bool_to_felt252", 0), ("felt252_is_zero", 0),
  ("bool_and_impl", 0), ("bool_or_impl", 0), ("bool_xor_impl", 0),
  ("u8_eq", 0), ("u16_eq", 0), ("u32_eq", 0), ("u64_eq", 0), ("u128_eq", 0),
  ("u8_is_zero", 0), ("u16_is_zero", 0), ("u32_is_zero", 0), ("u64_is_zero", 0),
  ("u8_wide_mul", 0), ("u16_wide_mul", 0), ("u32_wide_mul", 0), ("u64_wide_mul", 0),
  ("u8_try_from_felt252", 1), ("u16_try_from_felt252", 1), ("u32_try_from_felt252", 1),
  ("u64_try_from_felt252", 1), ("contract_address_try_from_felt252", 1),
  ("class_hash_try_from_felt252", 1), ("storage_address_try_from_felt252", 1),
  ("downcast", 1), ("bounded_int_constrain", 1), ("bounded_int_sub", 0),
  ("bounded_int_is_zero", 0), ("array_len", 0), ("array_get", 1)]

/-- The width of the word that a libfunc such as `u8_overflowing_add` works on. -/
private def bitsOf (name operation : String) : Option Nat :=
  [8, 16, 32, 64].find? fun w => name == s!"u{w}_{operation}"

/-- Declarations that read the wallet or move gas out of it, and calls that the reader cannot
follow. -/
def observers : List String := ["get_unspent_gas", "get_available_gas", "gas_reserve_create",
  "gas_reserve_utilize", "coupon_buy", "coupon_refund", "coupon_call", "dummy_function_call",
  "cheatcode"]

/-- The meaning of a libfunc. `widths` are the numbers of results of its branches. -/
def meaning (p : Sierra) (d : V1.Decl) (widths : List Nat) : Option HairyCairoSpec.Improve.Decl :=
  let known (op : Op) := some (.known op)
  let other := some HairyCairoSpec.Improve.Decl.other
  if observers.contains d.generic || d.generic == "function_call" then none else
  if d.generic.endsWith "_syscall" then some (.syscall widths) else
  if let some k := functions.lookup d.generic then
    if !widths.isEmpty && widths.all (k ≤ ·) then some (.function k) else other else
  if let some w := bitsOf d.generic "overflowing_add" then known (.addWord w) else
  if let some w := bitsOf d.generic "overflowing_sub" then known (.subWord w) else
  match d.generic with
  -- A number has one representation in all unsigned types and in the field, and so do addresses
  -- and hashes.
  | "store_temp" | "rename" | "unwrap_non_zero" | "u8_to_felt252" | "u16_to_felt252"
  | "u32_to_felt252" | "u64_to_felt252" | "u128_to_felt252" | "upcast"
  | "contract_address_to_felt252" | "class_hash_to_felt252" | "storage_address_to_felt252"
  | "storage_address_from_base" => known .keep
  | "store_local" => known .store
  -- A snapshot has the contents of its original.
  | "dup" | "snapshot_take" => known .dup
  | "drop" => known .drop
  | "jump" | "branch_align" | "enable_ap_tracking" | "disable_ap_tracking" | "revoke_ap_tracking"
  | "finalize_locals" => known .nothing
  -- A slot that nothing has written has no content.
  | "alloc_local" => known (.const .token)
  | "const_as_immediate" => match d.args.head? >>= typeArg >>= constant p 8 with
    | some v => known (.const v)
    | none => other
  | "u128_const" => match d.args.map valueArg with
    | [some (.ofNat n)] => known (.const (.word n))
    | _ => other
  | "struct_construct" => match firstType p d >>= members "Struct" with
    | some ts => known (.build ts.length)
    | none => other
  | "struct_deconstruct" => match firstType p d with
    | some t => if isWide p t then known .limbs else match members "Struct" t with
      | some ts => known (.split ts.length)
      | none => other
    | none => other
  | "enum_init" => match d.args.map valueArg with
    | [_, some (.ofNat i)] => known (.init i)
    | _ => other
  | "enum_match_v2" => match firstType p d >>= members "Enum" with
    | some ts => known (.pick ts.length)
    | none => other
  | "bool_not_impl" => known .not
  | "u128_guarantee_mul" => known .mulClaim
  | "u128_mul_guarantee_verify" => known .mulCheck
  | "u128_overflowing_add" => known .addOver
  | "u128_overflowing_sub" => known .subOver
  | "u128_is_zero" => known .isZero
  | "u256_is_zero" => known .wideZero
  | "u256_safe_divmod" => known .wideDiv
  | "u8_safe_divmod" | "u16_safe_divmod" | "u32_safe_divmod" | "u64_safe_divmod"
  | "u128_safe_divmod" => known .divRem
  | "bounded_int_div_rem" => match d.args.map typeArg with
    | [some x, some y] => if isNatural p x && isNatural p y then known .divRem else other
    | _ => other
  | "bitwise" => known .bits
  -- Sums and products of numbers with known ranges are those of the field.
  | "bounded_int_add" => known .feltAdd
  | "bounded_int_mul" => known .feltMul
  | "felt252_add" => known .feltAdd
  | "felt252_mul" => known .feltMul
  | "u128s_from_felt252" => known .feltSplit
  | "withdraw_gas" | "withdraw_gas_all" => known .withdraw
  | "redeposit_gas" => known .refund
  | "felt252_dict_squash" => some .squash
  | _ => other

/-- A program with its prices. -/
structure Priced where
  /-- The parsed program. -/
  sierra : Sierra
  /-- Calls, jumps and operations. The functions are the entry points in order. -/
  listing : Listing
  /-- Solved amounts. -/
  tariff : Tariff
  /-- Gas statements. -/
  paid : Nat

/-- Both programs over one table of declarations. -/
structure Pair where
  /-- Before. -/
  old : Priced
  /-- After. -/
  new : Priced
  /-- Meanings by libfunc id. -/
  table : Std.HashMap Nat HairyCairoSpec.Improve.Decl
  /-- The ids of the entry points, for a report. -/
  roots : List Nat

/-- The meaning of a libfunc id. -/
def Pair.decl (x : Pair) (lib : Nat) : Option HairyCairoSpec.Improve.Decl := x.table[lib]?

private def sameDecl (x y : Nat × V1.Decl) : Bool :=
  x.1 == y.1 && x.2.generic == y.2.generic && x.2.args == y.2.args

/-- Results of each branch by libfunc id, from its first use. -/
private def widths (ps : List Sierra) : Std.HashMap Nat (List Nat) :=
  ps.foldl (init := {}) fun out p => p.stmts.foldl (init := out) fun out s => match s with
    | .invoke lf _ brs => out.insertIfNew lf (brs.map (·.results.length))
    | .ret _ => out

/-- Meanings by libfunc id. -/
def meanings (p : Sierra) (shapes : Std.HashMap Nat (List Nat)) :
    Std.HashMap Nat HairyCairoSpec.Improve.Decl :=
  p.libfuncs.foldl (init := {}) fun t (i, d) => match meaning p d (shapes.getD i []) with
    | some m => t.insert i m
    | none => t

/-- How each libfunc of a program is read. A function comes with its number of cursors. For
reports and tests only. -/
def kinds (p : Sierra) : List (Nat × String) :=
  let shapes := widths [p]
  p.libfuncs.map fun (i, d) => (i, match meaning p d (shapes.getD i []) with
    | some (.known _) => "defined"
    | some (.function k) => s!"function {k}"
    | some (.syscall _) => "request"
    | some _ => "unknown"
    | none => "refused")

private def price (p : Sierra) (c : Gas.Costs) (digest : String) (entries : List Nat) :
    Except String Priced := do
  let rows ← Gas.solveMeta p c digest
  let amounts := rows.foldl (fun a (i, n) => a.setIfInBounds i n) (Array.replicate p.stmts.size 0)
  let tokens := c.usages.foldl (fun a (i, u) => a.setIfInBounds i u)
    (Array.replicate p.stmts.size [])
  let all := Matching.listing p
  return {
    sierra := p
    listing := { all with funcs := ← entries.toArray.mapM fun j => match all.funcs[j]? with
      | some f => pure f
      | none => throw "OBL-IMPROVE: missing entry point" }
    tariff := { amount := fun i => amounts[i]?.getD 0, tokens := fun i => tokens[i]?.getD [] }
    paid := rows.length }

/-- The positions and prices of the entry points of a program. -/
private def entries (p : Sierra) (c : Gas.Costs) : List (Nat × Nat) :=
  p.funcs.zipIdx.filterMap fun (f, j) => (c.entries.lookup f.entry).map (j, ·)

/-- Read both programs. Declarations and functions of the old one keep their places in the new
one, and entry points keep their signatures and prices. Code that no entry point reaches does not
change. -/
def Pair.read (old new : Sierra) (c c' : Gas.Costs) (digest digest' : String) :
    Except String Pair := do
  let some types := new.types.take old.types.length |> some | throw "unreachable"
  unless types.length == old.types.length && (old.types.zip types).all fun (x, y) => sameDecl x y do
    throw "OBL-IMPROVE: a type declaration changed"
  let libs := new.libfuncs.take old.libfuncs.length
  unless libs.length == old.libfuncs.length && (old.libfuncs.zip libs).all fun (x, y) => sameDecl x y do
    throw "OBL-IMPROVE: a libfunc declaration changed"
  unless (new.libfuncs.map (·.1)).Nodup && (new.types.map (·.1)).Nodup do
    throw "OBL-IMPROVE: repeated declaration"
  for (_, d) in new.libfuncs do
    if observers.contains d.generic then
      throw s!"OBL-IMPROVE: {d.generic} can observe the remaining gas"
  let ends := entries old c
  unless !ends.isEmpty && ends.length == c.entries.length do
    throw "OBL-IMPROVE: expected the prices of all entry points"
  unless entries new c' == ends && c'.entries.length == ends.length do
    throw "OBL-IMPROVE: the entry points or their prices changed"
  for (j, _) in ends do
    let some f := old.funcs[j]? | throw "unreachable"
    let some f' := new.funcs[j]? | throw "unreachable"
    unless f.id == f'.id && f.params.map (·.2) == f'.params.map (·.2) && f.rets == f'.rets do
      throw "OBL-IMPROVE: the signature of an entry point changed"
  let starts := ends.filterMap fun (j, _) => old.funcs[j]?.map (·.entry)
  if let some f := uncovered old new starts then
    throw s!"OBL-IMPROVE: function {f} changed, and code that no entry point in the price file \
        reaches can run it"
  return {
    old := ← price old c digest (ends.map (·.1))
    new := ← price new c' digest' (ends.map (·.1))
    table := meanings new (widths [old, new])
    roots := ends.filterMap fun (j, _) => old.funcs[j]?.map (·.id) }

end HairyCairoChecker.Improve
