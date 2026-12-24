import HairyCairoSpec.Improve.Alike
import HairyCairoChecker.Matching.Blocks

/-! # What a Sierra program means, whatever its numbers are

`hc same` compares two classes that were compiled apart, so the numbers of their types and libfuncs
have nothing to do with each other. A `Term` is a declaration with everything that its numbers
stand for. A `World` gives each term a meaning, and both programs live in the same world.

This file is what a reader of `same_sound` has to trust: which declaration does what. A libfunc
that `classify` does not describe is an uninterpreted operation, and the theorem holds whatever it does. A
libfunc that reads the gas that is left, or that this file does not know how to treat, has no
meaning, and a program that uses it is not decided.

User types count by their contents. Their names are left out, so a renamed struct is the same type.
Sierra has no operation that depends on the name. -/

namespace HairyCairoChecker.Same

open Lean (Json)
open HairyCairoChecker.V1
open HairyCairoSpec.Improve
open HairyCairoSpec.EndToEnd (Answer Ending)
open HairyCairoSpec (Felt)

/-! ## Declarations without numbers -/

/-- A type or libfunc, spelled out. -/
inductive Term where
  /-- A generic name and its arguments. -/
  | decl (generic : String) (args : List Term)
  /-- A number. -/
  | value (n : Int)
  /-- The name of a user type. It carries no meaning. -/
  | user
deriving Inhabited

/-- An argument, where `types` spells out the types. References to functions and libfuncs have no
term. -/
def argument (types : Nat → Option Term) (j : Json) : Option Term :=
  match typeArg j with
  | some t => types t
  | none => match valueArg j with
    | some n => some (.value n)
    | none => if (j.getObjVal? "UserType").isOk then some .user else none

/-- A declaration spelled out. -/
def spell (types : Nat → Option Term) (d : V1.Decl) : Option Term :=
  (d.args.mapM (argument types)).map (.decl d.generic)

/-- Positions of declarations, each after those that it refers to. -/
private def order (types : Array (Nat × V1.Decl)) : Array Nat := Id.run do
  let at_ : Std.HashMap Nat Nat := (types.mapIdx fun k t => (t.1, k)).foldl (fun m t => m.insert t.1 t.2) {}
  let mut state : Array Nat := Array.replicate types.size 0
  let mut out := #[]
  for root in [0:types.size] do
    let mut todo := [root]
    repeat
      let k :: rest := todo | break
      if state[k]! == 2 then todo := rest; continue
      if state[k]! == 1 then
        state := state.set! k 2
        out := out.push k
        todo := rest
        continue
      state := state.set! k 1
      let needs : List Nat := match types[k]? with
        | some t => t.2.args.filterMap fun a => typeArg a >>= (at_[·]?)
        | none => []
      todo := (needs.filter (state[·]! == 0)) ++ todo
  return out

/-- The declarations of the types, each after those that it refers to. All come from the program. If
the order were wrong, a type would have no term. -/
def ordered (types : List (Nat × V1.Decl)) : List (Nat × V1.Decl) :=
  let all := types.toArray
  (order all).toList.filterMap (all[·]?)

/-- The types of a program spelled out. A type may only refer to earlier ones. -/
def spellTypes (types : Nat → Option Term) : List (Nat × V1.Decl) → Nat → Option Term
  | [] => types
  | (i, d) :: ds => spellTypes (fun j => if j = i then spell types d else types j) ds

/-- Libfunc `lib` of the program `p` spelled out. -/
def spelled (p : Sierra) (lib : Nat) : Option Term :=
  p.libfuncs.lookup lib >>= spell (spellTypes (fun _ => none) (ordered p.types))

/-! ## What they do -/

/-- Members of a struct type, or variants of an enum type. -/
def Term.members (kind : String) : Term → Option (List Term)
  | .decl g (.user :: ts) => if g = kind then some ts else none
  | _ => none

/-- Snapshots and boxes have the contents of the original. -/
def Term.bare : Term → Term
  | .decl "Snapshot" [t] => t.bare
  | .decl "Box" [t] => t.bare
  | t => t

/-- The canonical representative of a number in a cell. -/
def cell (n : Int) : Val := .word (n % HairyCairoSpec.PRIME).toNat

/-- Types with one cell that holds a number. -/
def Term.numeric : Term → Bool
  | .decl g [] => ["felt252", "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128",
      "bytes31", "ClassHash", "ContractAddress", "StorageAddress", "StorageBaseAddress"].contains g
  | .decl "BoundedInt" [.value _, .value _] => true
  | _ => false

mutual

/-- The value of a constant type. -/
def Term.constant : Term → Option Val
  | .decl "Const" [ty, .value n] => if ty.numeric then some (cell n) else none
  | .decl "Const" (.decl "Enum" _ :: .value (.ofNat i) :: [t]) => t.constant.map (.variant i)
  | .decl "Const" [.decl "NonZero" _, t] => t.constant
  | .decl "Const" (.decl "Struct" _ :: ts) => (Term.constants ts).map .list
  | _ => none

/-- The values of the members of a constant. -/
def Term.constants : List Term → Option (List Val)
  | [] => some []
  | t :: ts => t.constant.bind fun v => (Term.constants ts).map (v :: ·)

end

/-- Libfuncs that give one operand back: conversions that keep the cell, and moves in and out of a
box. A number has one representation in all integer types and in the field. -/
def keepers : List String := ["store_temp", "rename", "unwrap_non_zero", "u8_to_felt252",
  "u16_to_felt252", "u32_to_felt252", "u64_to_felt252", "u128_to_felt252", "i8_to_felt252",
  "i16_to_felt252", "i32_to_felt252", "i64_to_felt252", "i128_to_felt252", "bytes31_to_felt252",
  "upcast", "contract_address_to_felt252", "class_hash_to_felt252", "storage_address_to_felt252",
  "storage_address_from_base", "into_box", "local_into_box", "unbox", "box_forward_snapshot"]

/-- Libfuncs that neither read nor bind a value. -/
def idlers : List String := ["jump", "branch_align", "enable_ap_tracking", "disable_ap_tracking",
  "revoke_ap_tracking", "finalize_locals"]

/-- Libfuncs with one branch whose results depend on their operands alone, with the number of
builtin cursors, which come first and come back first, and of the other results. Their builtins leave
the prover no choice, and they have a result for all operands of their types. -/
def functions : List (String × Nat × Nat) := [("pedersen", 1, 1), ("hades_permutation", 1, 3),
  ("storage_base_address_from_felt252", 1, 1), ("storage_base_address_const", 0, 1),
  ("storage_address_from_base_and_offset", 0, 1), ("contract_address_const", 0, 1),
  ("class_hash_const", 0, 1), ("felt252_add", 0, 1), ("felt252_sub", 0, 1), ("felt252_mul", 0, 1),
  ("bool_to_felt252", 0, 1), ("bounded_int_add", 0, 1), ("bounded_int_sub", 0, 1),
  ("bounded_int_mul", 0, 1), ("bitwise", 1, 3), ("array_append", 0, 1), ("array_len", 0, 1),
  ("span_from_tuple", 0, 1), ("null", 0, 1), ("nullable_from_box", 0, 1),
  ("const_as_immediate", 0, 1), ("const_as_box", 0, 1)]

/-- Libfuncs of 2.22.0 that read the gas that is left or move it out of the wallet, and calls that
the reader cannot follow. -/
def observers : List String := ["get_unspent_gas", "get_available_gas", "gas_reserve_create",
  "gas_reserve_utilize", "coupon_buy", "coupon_refund", "coupon_call", "dummy_function_call",
  "cheatcode", "function_call"]

/-- System calls with the number of results after gas and system pointer when they succeed. All
return one array when they fail. -/
def syscalls : List (String × Nat) := [("call_contract", 1), ("deploy", 2), ("get_block_hash", 1),
  ("get_execution_info", 1), ("get_execution_info_v2", 1), ("get_execution_info_v3", 1),
  ("library_call", 1), ("storage_read", 1), ("storage_write", 0), ("emit_event", 0),
  ("send_message_to_l1", 0), ("replace_class", 0), ("keccak", 1), ("sha256_process_block", 1),
  ("sha512_process_block", 1),
  ("get_class_hash_at", 1), ("meta_tx_v0", 1), ("secp256k1_new", 1), ("secp256k1_add", 1),
  ("secp256k1_mul", 1), ("secp256k1_get_point_from_x", 1), ("secp256k1_get_xy", 2),
  ("secp256r1_new", 1), ("secp256r1_add", 1), ("secp256r1_mul", 1),
  ("secp256r1_get_point_from_x", 1), ("secp256r1_get_xy", 2)]

/-- The system call that a libfunc makes. -/
def syscall (g : String) : Option Nat :=
  if g.endsWith "_syscall" then syscalls.lookup (g.dropEnd "_syscall".length).toString else none

/-- What a libfunc does. -/
def classify : Term → Option HairyCairoSpec.Improve.Decl
  | .decl g args =>
    let known (op : Op) := some (Decl.known op)
    if observers.contains g then none else
    if g.endsWith "_syscall" then (syscall g).map fun n => .syscall [2 + n, 3] else
    if keepers.contains g then known .keep else
    if idlers.contains g then known .nothing else
    let other := match functions.lookup g with
      | some (k, n) => some (.total k n)
      | none => some .other
    match g, args with
    | "store_local", _ => known .store
    | "dup", _ | "snapshot_take", _ => known .dup
    | "drop", _ => known .drop
    -- A slot that nothing has written has no content, and neither has the table of builtin costs.
    | "alloc_local", _ | "get_builtin_costs", _ => known (.const .token)
    | "array_new", _ => known (.const .nil)
    -- A box has its contents, so a boxed constant is that constant.
    | "const_as_immediate", [t] | "const_as_box", t :: _ => match t.constant with
      | some v => known (.const v)
      | none => other
    | "felt252_const", [.value n] | "u8_const", [.value n] | "u16_const", [.value n]
    | "u32_const", [.value n] | "u64_const", [.value n] | "u128_const", [.value n] =>
      known (.const (cell n))
    | "struct_construct", [t] => match t.members "Struct" with
      | some ts => known (.build ts.length)
      | none => other
    | "struct_deconstruct", [t] | "struct_snapshot_deconstruct", [t]
    | "struct_boxed_deconstruct", [t] => match t.bare.members "Struct" with
      | some ts => known (.split ts.length)
      | none => other
    | "enum_init", [_, .value (.ofNat i)] => known (.init i)
    -- One meaning for the match of 2.22.0 and the two of earlier releases.
    | "enum_match", [t] | "enum_match_v2", [t] | "enum_snapshot_match", [t] =>
      match t.bare.members "Enum" with
      | some ts => known (.pick ts.length)
      | none => other
    | "bool_not_impl", _ => known .not
    | "withdraw_gas", _ | "withdraw_gas_all", _ => known .withdraw
    | "redeposit_gas", _ => known .refund
    | "felt252_dict_squash", _ => some .squash
    | _, _ => other
  | _ => none

/-! ## Worlds -/

/-- A meaning for each libfunc that `classify` leaves open, by what the libfunc is. -/
structure World where
  /-- What a prover can have accepted. -/
  accept : Term → List Val → Nat → List Val → Prop
  /-- What the reference prover does. -/
  run : Term → List Val → Option (Nat × List Val)
  /-- Honest results are accepted. -/
  sound : ∀ {t vs b outs}, run t vs = some (b, outs) → accept t vs b outs
  /-- The results of a function of its operands, after its cursors. -/
  apply : Term → List Val → Option (List Val)
  /-- What a squash returns. -/
  earned : Term → List Val → Nat
  /-- What a system call sends. -/
  request : Term → List Val → Option (Felt × List (List Felt))
  /-- How it reads the reply. -/
  reply : Term → List Val → Answer → Option (Nat × List Val)

/-- PREMISE. A system call can read each reply that is not garbled, and binds as many results as its
declaration says. -/
def World.Shaped (w : World) : Prop := ∀ t widths, classify t = some (.syscall widths) →
  ∀ vs a, (w.request t vs).isSome → a ≠ .garbled →
    ∃ b outs, w.reply t vs a = some (b, outs) ∧ widths[b]? = some outs.length

/-- The world seen through the numbers of one program. -/
def World.through (w : World) (name : Nat → Option Term) : Others :=
  let at_ (lib : Nat) : Term := (name lib).getD .user
  { accept := fun lib => w.accept (at_ lib)
    run := fun lib => w.run (at_ lib)
    sound := w.sound
    apply := fun lib => w.apply (at_ lib)
    earned := fun lib => w.earned (at_ lib)
    request := fun lib => w.request (at_ lib)
    reply := fun lib => w.reply (at_ lib) }

/-- The meaning of all declarations with these names. -/
def World.model (w : World) (name : Nat → Option Term) : Model Val :=
  HairyCairoSpec.Improve.model (w.through name) fun lib => name lib >>= classify

/-- Function `f` of the program `p` in the world `w`. Other functions of `p` matter only if `f` calls them. -/
def entry (w : World) (p : Sierra) (f : SFunc) : Entry Val where
  model := w.model (spelled p)
  code := Matching.listing p
  start := f.entry
  params := f.params.map (·.1)

theorem World.model_eq {w : World} {n n' : Nat → Option Term} {i j : Nat} (h : n i = n' j) :
    w.model n i = w.model n' j := by
  have here (n : Nat → Option Term) (i : Nat) : w.model n i = w.model (fun _ => n i) 0 := rfl
  rw [here n i, here n' j, h]

theorem World.through_shaped {w : World} (h : w.Shaped) (n : Nat → Option Term) :
    (w.through n).Shaped fun lib => n lib >>= classify := by
  intro lib widths hd
  obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
  have := h t widths hd
  simpa only [through, ht, Option.getD_some] using this

end HairyCairoChecker.Same
