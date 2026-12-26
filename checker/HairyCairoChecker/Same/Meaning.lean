import HairyCairoSpec.Same.Funded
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
open HairyCairoSpec.Improve (Val Entry Model)
open HairyCairoSpec.Same (Fn Fun Others)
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

/-- Libfuncs that are functions: the operands alone fix the branch and the results, no prover has a
choice, and there is a result for all operands of the right types. Each row has the number of builtin
cursors, which come first and come back first, and the number of other results on each branch.

Left out are `ec_point_from_x_nz`, where a prover picks the sign of `y`, the `ec_state` operations, which
start at a point that a prover picks, everything that leaves a check to a later `guarantee`, and
the dictionaries and circuits. Such an operation has to run in both programs in the same order. -/
def functions : List (Nat × List Nat × List String) := [
  (0, [1], ["bool_and_impl", "bool_or_impl", "bool_xor_impl", "felt252_div",
    "felt252_add_const", "felt252_sub_const", "felt252_mul_const", "felt252_div_const",
    "storage_address_from_base_and_offset", "null",
    "nullable_from_box", "nullable_forward_snapshot", "ec_point_zero", "ec_neg", "ec_neg_nz",
    "sha256_state_handle_init", "sha256_state_handle_digest", "sha512_state_handle_init",
    "sha512_state_handle_digest", "blake2s_compress", "blake2s_finalize", "const_as_immediate",
    "const_as_box"]),
  (0, [2], ["ec_point_unwrap"]),
  (0, [0, 1], ["match_nullable", "ec_point_is_zero"]),
  (0, [1, 0], ["ec_point_try_new_nz", "tuple_from_span"]),
  (0, [2, 1], ["array_snapshot_pop_back"]),
  (1, [1], ["pedersen", "u128_byte_reverse", "u8_sqrt", "u16_sqrt", "u32_sqrt", "u64_sqrt", "u128_sqrt"]),
  (1, [3], ["hades_permutation", "bitwise", "u8_bitwise", "u16_bitwise", "u32_bitwise", "u64_bitwise"]),
  (1, [2], ["bounded_int_div_rem"]),
  (1, [1, 0], ["downcast", "i8_try_from_felt252", "i16_try_from_felt252", "i32_try_from_felt252",
    "i64_try_from_felt252", "i128_try_from_felt252", "array_get", "array_slice"]),
  (1, [1, 1], ["i8_diff", "i16_diff", "i32_diff", "i64_diff", "i128_diff", "bounded_int_constrain"]),
  (1, [2, 1], ["array_snapshot_multi_pop_front", "array_snapshot_multi_pop_back"]),
  (1, [1, 1, 1], ["i8_overflowing_add_impl", "i16_overflowing_add_impl", "i32_overflowing_add_impl",
    "i64_overflowing_add_impl", "i128_overflowing_add_impl", "i8_overflowing_sub_impl",
    "i16_overflowing_sub_impl", "i32_overflowing_sub_impl", "i64_overflowing_sub_impl",
    "i128_overflowing_sub_impl"])]

/-- The row of a function. -/
def function (g : String) : Option (Nat × List Nat) :=
  (functions.find? (·.2.2.contains g)).map fun x => (x.1, x.2.1)

/-- Libfuncs that ask whether a number is zero. -/
def zeros : List String := ["felt252_is_zero", "u8_is_zero", "u16_is_zero", "u32_is_zero", "u64_is_zero",
  "u128_is_zero", "bounded_int_is_zero"]

/-- Libfuncs that compare two numbers. -/
def equals : List String := ["u8_eq", "u16_eq", "u32_eq", "u64_eq", "u128_eq", "i8_eq", "i16_eq",
  "i32_eq", "i64_eq", "i128_eq"]

/-- Conversions that keep a number below a bound and refuse all others. -/
def bounds : List (String × Nat) := [("u8_try_from_felt252", 2 ^ 8), ("u16_try_from_felt252", 2 ^ 16),
  ("u32_try_from_felt252", 2 ^ 32), ("u64_try_from_felt252", 2 ^ 64),
  ("bytes31_try_from_felt252", 2 ^ 248), ("class_hash_try_from_felt252", 2 ^ 251),
  ("contract_address_try_from_felt252", 2 ^ 251), ("storage_address_try_from_felt252", 2 ^ 251)]

/-- Unsigned types with the number of their values. -/
def unsigned : List (String × Nat) := [("u8", 2 ^ 8), ("u16", 2 ^ 16), ("u32", 2 ^ 32), ("u64", 2 ^ 64),
  ("u128", 2 ^ 128)]

/-- The least and the greatest number of a type of integers. -/
def Term.range : Term → Option (Int × Int)
  | .decl "BoundedInt" [.value a, .value b] => some (a, b)
  | .decl "NonZero" [t] => t.range
  | .decl g [] => match unsigned.lookup g with
    | some n => some (0, n - 1)
    | none => (unsigned.find? fun u => "i" ++ (u.1.drop 1).toString = g).map fun u => (-(u.2 / 2 : Nat), (u.2 / 2 : Nat) - 1)
  | _ => none

/-- The range of a type of natural numbers: the least one, and the first one above all. -/
def Term.naturals (t : Term) : Option (Nat × Nat) :=
  match t.range with
  | some (.ofNat a, .ofNat b) => some (a, b + 1)
  | _ => none

/-- Arithmetic whose result is a number in a cell. A bounded number is kept as a field element, also if it
is negative, so sums, differences and products are those of the field. -/
def arithmetic (g : String) : Option (Nat × Fun) :=
  if ["felt252_add", "bounded_int_add"].contains g then some (0, .add) else
  if ["felt252_sub", "bounded_int_sub"].contains g then some (0, .sub) else
  if ["felt252_mul", "bounded_int_mul", "u8_wide_mul", "u16_wide_mul", "u32_wide_mul", "u64_wide_mul",
    "i8_wide_mul", "i16_wide_mul", "i32_wide_mul", "i64_wide_mul"].contains g then some (0, .mul) else
  if ["u8_safe_divmod", "u16_safe_divmod", "u32_safe_divmod", "u64_safe_divmod",
    "u128_safe_divmod"].contains g then some (1, .divide) else
  match unsigned.find? (fun u => u.1 ++ "_overflowing_add" = g),
      unsigned.find? (fun u => u.1 ++ "_overflowing_sub" = g) with
  | some u, _ => some (1, .overAdd u.2)
  | _, some u => some (1, .overSub u.2)
  | _, _ => none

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

/-- How a claim counts the system calls that only read. -/
inductive Reads where
  /-- Like all other system calls: both programs make the same ones in the same order. -/
  | calls
  /-- PREMISE. As functions of the state, which only the other system calls change, and which always
  succeed. The system pointer stands for the state, so two reads of one address without another system
  call between them give the same. The execution info is the same during the whole call. Reads are no
  part of the claim then: one program may make more of them, and in another order. On the network a read
  fails only if the gas is over, which no claim here covers, or in an address domain other than 0. The checker
refuses a program whose domains it does not see to be 0 (`Same/Domain.lean`). -/
  | steady
deriving DecidableEq, Repr

/-- What a claim says about system calls that only read, and about withdrawals of gas. -/
structure View where
  /-- How system calls that only read count. -/
  reads : Reads := .calls
  /-- Every withdrawal of gas succeeds. This is no premise: `Alike.funded` turns the result into a claim about the
  runs of the real programs in which no withdrawal fails. -/
  paid : Bool := false
deriving DecidableEq, Repr

/-- All system calls count, and a withdrawal of gas can fail. -/
abbrev View.calls : View := {}

/-- The system calls that only read, with the number of the operands that the answer does not depend on.
The first operand is the gas and the second one the system pointer. -/
def readers : List (String × Nat) := [("storage_read_syscall", 1), ("get_execution_info_syscall", 2),
  ("get_execution_info_v2_syscall", 2), ("get_execution_info_v3_syscall", 2)]

/-- What a libfunc does, if system calls that only read are calls. A function without a known meaning
has the number 0 here. -/
def described : Term → Option HairyCairoSpec.Same.Decl
  | .decl g args =>
    let fn (f : Fun) : Option HairyCairoSpec.Same.Decl := some (.sure 0 (.fn f))
    if observers.contains g then none else
    if g.endsWith "_syscall" then (syscall g).map fun n => .syscall [2 + n, 3] else
    if keepers.contains g then fn .keep else
    if idlers.contains g then fn .nothing else
    if zeros.contains g then fn .isZero else
    if equals.contains g then fn .equal else
    let other : Option HairyCairoSpec.Same.Decl := match function g with
      | some (k, ws) => some (.sure k (.lib 0 ws))
      | none => match bounds.lookup g with
        | some n => some (.sure 1 (.fn (.below n)))
        | none => some (.other 0)
    match arithmetic g with
    | some (k, f) => some (.sure k (.fn f))
    | none => match g, args with
    | "store_local", _ => fn .second
    | "dup", _ | "snapshot_take", _ => fn .copy
    | "drop", _ => fn .nothing
    -- A slot that nothing has written has no content, and neither has the table of builtin costs.
    | "alloc_local", _ | "get_builtin_costs", _ => fn (.const .token)
    -- An array is the list of its elements, and so is a struct.
    | "array_new", _ => fn (.const .nil)
    | "array_append", _ => fn .append
    | "array_len", _ => fn .length
    | "array_pop_front", _ | "array_snapshot_pop_front", _ => fn (.front true)
    | "array_pop_front_consume", _ => fn (.front false)
    | "span_from_tuple", _ => fn .keep
    -- A box has its contents, so a boxed constant is that constant.
    | "const_as_immediate", [t] | "const_as_box", t :: _ => match t.constant with
      | some v => fn (.const v)
      | none => other
    | "felt252_const", [.value n] | "u8_const", [.value n] | "u16_const", [.value n]
    | "u32_const", [.value n] | "u64_const", [.value n] | "u128_const", [.value n]
    | "i8_const", [.value n] | "i16_const", [.value n] | "i32_const", [.value n]
    | "i64_const", [.value n] | "i128_const", [.value n] | "bytes31_const", [.value n]
    | "class_hash_const", [.value n] | "contract_address_const", [.value n]
    | "storage_base_address_const", [.value n] => fn (.const (cell n))
    | "bounded_int_trim_min", [t] => match t.range with
      | some (n, _) => fn (.trim (cell n))
      | none => other
    | "bounded_int_trim_max", [t] => match t.range with
      -- The comparison adds one to the value, and one after `PRIME - 1` comes 0.
      | some (.ofNat _, .ofNat n) =>
        if n + 1 < HairyCairoSpec.PRIME then fn (.trimLast (n + 1)) else fn (.trim (cell n))
      | some (_, n) => fn (.trim (cell n))
      | none => other
    | "bounded_int_wrap_non_zero", _ => fn .keep
    -- Only natural numbers are in the order of their cells.
    | "bounded_int_constrain", [t, .value (.ofNat n)] => match t.naturals with
      | some _ => some (.sure 1 (.fn (.constrain n)))
      | none => other
    | "bounded_int_div_rem", [t, u] => match t.naturals, u.naturals with
      | some _, some _ => some (.sure 1 (.fn .divide))
      | _, _ => other
    | "downcast", [t, u] => match t.naturals, u.naturals with
      | some (a, _), some (c, d) => if c ≤ a then some (.sure 1 (.fn (.below d))) else other
      | _, _ => other
    | "storage_base_address_from_felt252", _ => some (.sure 1 (.fn .base))
    | "u256_is_zero", _ => fn .wideZero
    | "struct_construct", [t] => match t.members "Struct" with
      | some ts => fn (.build ts.length)
      | none => other
    | "struct_deconstruct", [t] | "struct_snapshot_deconstruct", [t]
    | "struct_boxed_deconstruct", [t] => match t.bare.members "Struct" with
      | some ts => fn (.split ts.length)
      | none => other
    | "enum_init", [t, .value (.ofNat i)] => match t.members "Enum" with
      | some ts => if i < ts.length then fn (.init (ts.length - 1) i) else other
      | none => other
    -- One meaning for the match of 2.22.0 and the two of earlier releases.
    | "enum_match", [t] | "enum_match_v2", [t] | "enum_snapshot_match", [t] =>
      match t.bare.members "Enum" with
      | some (_ :: ts) => fn (.pick ts.length)
      | _ => other
    | "bool_not_impl", _ => fn .not
    | "bool_to_felt252", _ => fn .which
    | "enum_from_bounded_int", [t] => match t.members "Enum" with
      | some (_ :: ts) => if ts.all fun t => (t.members "Struct").any (·.isEmpty) then fn (.tag ts.length) else other
      | _ => other
    | "u128s_from_felt252", _ => some (.sure 1 (.fn .halves))
    | "withdraw_gas", _ | "withdraw_gas_all", _ => some .withdraw
    | "redeposit_gas", _ => some .refund
    | "felt252_dict_squash", _ => some .squash
    | _, _ => other
  | _ => none

/-- What a libfunc does, where a read that is no call returns the gas and the system pointer as they were, and
the value. -/
def reading (r : Reads) (t : Term) : Option HairyCairoSpec.Same.Decl :=
  match r, t with
  | .steady, .decl g _ => match readers.lookup g with
    | some hidden => some (.sure 2 (.sole 0 [1, 1]) hidden)
    | none => described t
  | _, _ => described t

/-- A withdrawal that always succeeds: it takes its first branch and gives the range check and the gas back. -/
def funded : HairyCairoSpec.Same.Decl → HairyCairoSpec.Same.Decl
  | .withdraw => .sure 2 (.sole 0 [0, 0])
  | d => d

/-- What a libfunc does. -/
def describe (r : View) (t : Term) : Option HairyCairoSpec.Same.Decl :=
  (reading r.reads t).map (if r.paid then funded else id)

/-- The declaration with its own number. -/
def numbered (lib : Nat) : HairyCairoSpec.Same.Decl → HairyCairoSpec.Same.Decl
  | .sure k (.lib _ ws) h => .sure k (.lib lib ws) h
  | .sure k (.sole _ ws) h => .sure k (.sole lib ws) h
  | d => d

/-- What the libfunc with the number `lib` does. -/
def classify (r : View) (lib : Nat) (t : Term) : Option HairyCairoSpec.Same.Decl :=
  (describe r t).map (numbered lib)

/-! ## Worlds -/

/-- A meaning for each libfunc that `classify` leaves open, by what the libfunc is. -/
structure World where
  /-- What a prover can have accepted. -/
  accept : Term → List Val → Nat → List Val → Prop
  /-- What the reference prover does. -/
  run : Term → List Val → Option (Nat × List Val)
  /-- Honest results are accepted. -/
  sound : ∀ {t vs b outs}, run t vs = some (b, outs) → accept t vs b outs
  /-- The branch and the results of a function, after its cursors. For a steady read the first
  operand is the system pointer. -/
  apply : Term → List Val → Nat × List Val
  /-- What a squash returns. -/
  earned : Term → List Val → Nat
  /-- What a system call sends. -/
  request : Term → List Val → Option (Felt × List (List Felt))
  /-- How it reads the reply. -/
  reply : Term → List Val → Answer → Option (Nat × List Val)

/-- PREMISE. A system call can read each reply that is not garbled, and binds as many results as its
declaration says. -/
def World.Shaped (r : View) (w : World) : Prop := ∀ t widths, describe r t = some (.syscall widths) →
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
def World.model (r : View) (w : World) (name : Nat → Option Term) : Model Val :=
  HairyCairoSpec.Same.model (w.through name) fun lib => name lib >>= classify r lib

/-- Function `f` of the program `p` in the world `w`. Other functions of `p` matter only if `f` calls them. -/
def entry (r : View) (w : World) (p : Sierra) (f : SFunc) : Entry Val where
  model := w.model r (spelled p)
  code := Matching.listing p
  start := f.entry
  params := f.params.map (·.1)

theorem World.model_eq {r : View} {w : World} {n n' : Nat → Option Term} {i j : Nat} (h : n i = n' j) :
    w.model r n i = w.model r n' j := by
  simp only [model, HairyCairoSpec.Same.model, h]
  cases ht : n' j with
  | none => rfl
  | some t =>
    simp only [Option.bind_some, Option.bind_eq_bind, classify]
    cases describe r t with
    | none => rfl
    | some d =>
      cases d with
      | sure k f => cases f <;> simp only [Option.map_some, numbered, HairyCairoSpec.Same.Fn.call,
          HairyCairoSpec.Same.Fn.run, through, h, ht]
      | _ => simp only [Option.map_some, numbered, through, h, ht]

theorem World.through_shaped {r : View} {w : World} (h : w.Shaped r) (n : Nat → Option Term) :
    (w.through n).Shaped fun lib => n lib >>= classify r lib := by
  intro lib widths hd
  obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
  have hd : describe r t = some (.syscall widths) := by
    obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.mp hd
    rw [hd]
    unfold numbered at e
    split at e
    · cases e
    · cases e
    · rw [e]
  have := h t widths hd
  simpa only [through, ht, Option.getD_some] using this

end HairyCairoChecker.Same
