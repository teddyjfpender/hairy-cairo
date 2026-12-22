import HairyCairoChecker.Math.CompositeShape

/-! # Declared operand and result types of typed producers

A packet operand must come from a producer whose exact result slot has the
operand's nominal type (`CompositeSource`). `CompositeRole` names the
transport operations and the integer, box and array producers, whose types
it resolves through the exact type tree. This table adds the remaining
operations of the catalogue as local boundaries: builtin, curve, circuit,
hash, dictionary, range and Starknet operations, and boxes and arrays of
types outside the exact tree.

An entry only says which nominal types the operation takes and returns on
each branch. It makes no claim about what the operation computes, about
validity of the results or about ownership. Every type is the unique
declaration of its name and arguments in the program, with permissions
that agree with upstream's type rules, and the registry must select an
implementation. `CompositeSource.producing` separately checks the arity and
cell width of every operand, the arity of every branch and the physical
reference of the demanded result.

`tools/check_producer_types.lean` compares every entry with the specialized
signatures that the pinned upstream registry prints for each declaration in
the corpus, and requires that every name in the table is exercised.
-/

namespace HairyCairoChecker.Math.Composite

open HairyCairoSpec V1

/-- Nominal operands and results of one declaration, by branch and position. -/
structure Types where
  /-- Operand type IDs in declaration order. -/
  inputs : List Nat
  /-- Result type IDs of each branch. -/
  outputs : List (List Nat)
  deriving DecidableEq, Repr

namespace Producer

/-- A type determined by the program and the declaration's generic arguments. -/
abbrev Ty := V1.Sierra → List Arg → Option Nat

/-- The generic type argument at a position. -/
def arg (i : Nat) : Ty := fun _ as => match as[i]? with
  | some (.ty n) => some n
  | _ => none

/-- A type constructor applied to types. -/
def app (kind : String) (ts : List Ty) : Ty := fun p as => do
  unique p.types kind ((← ts.mapM fun t => t p as).map .ty)

/-- A type without generic arguments. -/
def leaf (kind : String) : Ty := app kind []

/-- A type constructor applied to integers. -/
def ints (kind : String) (zs : List Int) : Ty := fun p _ => unique p.types kind (zs.map .value)

/-- A user type with this identity and these members. -/
def user (kind : String) (tag : Nat) (ts : List Ty) : Ty := fun p as => do
  unique p.types kind (.user tag :: (← ts.mapM fun t => t p as).map .ty)

/-- The snapshot of a type: the type itself when upstream's rules let it be
duplicated, otherwise its snapshot wrapper. -/
def snap (t : Ty) : Ty := fun p as => do
  let n ← t p as
  if (← recompute p n).duplicatable then return n
  unique p.types "Snapshot" [.ty n]

/-- The identity upstream hashes from the name `Tuple`. -/
def tupleTag : Nat := 0x2ee1e2b1b89f8c495f200e4956278a4d47395fe262f27b52e5865c9524c08c3

/-- A tuple. -/
def tuple (ts : List Ty) : Ty := user "Struct" tupleTag ts

/-- Members of a product or variants of a sum. -/
def members (kind : String) (t : Ty) : V1.Sierra → List Arg → Option (List Nat) := fun p as => do
  let (k,.user _ :: ms) ← (p.types.lookup (← t p as)).bind key | none
  guard (k == kind)
  ms.mapM fun m => match m with
    | .ty n => some n
    | _ => none

/-- The common type of all members of a nonempty product. -/
def element (t : Ty) : Ty := fun p as => do
  let n :: rest ← members "Struct" t p as | none
  guard (rest.all (· == n))
  return n

/-- One cell of a felt. -/
def felt : Ty := leaf "felt252"
/-- Range-check pointer. -/
def rc : Ty := leaf "RangeCheck"
/-- 96-bit range-check pointer. -/
def rc96 : Ty := leaf "RangeCheck96"
/-- Gas counter. -/
def gas : Ty := leaf "GasBuiltin"
/-- System pointer. -/
def system : Ty := leaf "System"
/-- A box. -/
def box (t : Ty) : Ty := app "Box" [t]
/-- An array. -/
def array (t : Ty) : Ty := app "Array" [t]
/-- A nonzero value. -/
def nonzero (t : Ty) : Ty := app "NonZero" [t]
/-- A nullable box. -/
def nullable (t : Ty) : Ty := app "Nullable" [t]
/-- `core::integer::u256`. -/
def u256 : Ty := user "Struct" 0x25e2ca4b84968c2d8b83ef476ca8549410346b00836ce79beaf538155990bb2
  [leaf "u128",leaf "u128"]
/-- `core::integer::u512`. -/
def u512 : Ty := user "Struct" 0x2907a9767b8e0b68c23345eea8650b1366373b598791523a07fddaa450ba526
  (List.replicate 4 (leaf "u128"))
/-- `core::circuit::u384`. -/
def u384 : Ty := user "Struct" 0x35de1f6419a35f1a8c6f276f09c80570ebf482614031777c6d07679cf95b8bb
  (List.replicate 4 (ints "BoundedInt" [0,2^96-1]))
/-- `core::bool`. -/
def bool : Ty := user "Enum" 0x3288d594b9a45d15bb2fcb7903f06cdb06b27f0ba88186ec4cfaa98307cb972
  [tuple [],tuple []]
/-- `core::array::Span::<core::felt252>`. -/
def feltSpan : Ty := user "Struct" 0x1baeba72e79e9db2587cf44fedb2f3700b2075a5e8e39a562584862c4b71f62
  [snap (array felt)]
/-- `core::array::Span::<core::integer::u64>`. -/
def wordSpan : Ty := user "Struct" 0x3f829a4bc463d91621ba418d447cc38c95ddc483f9ccfebae79050eb7b3dcb6
  [snap (array (leaf "u64"))]
/-- A product identified by its user type alone. Its members are not checked
here: a consumer that opens it uses the members of the declaration. -/
def named (tag : Nat) : Ty := fun p _ => do
  let [(n,_)] := p.types.filter fun (_,d) =>
    d.generic == "Struct" && (key d).any fun k => k.2.head? == some (.user tag) | none
  return n
/-- `core::option::Option` of a secp256k1 point. -/
def k1Option : Ty := user "Enum" 0x3179e7829d19e62b12c79010203ceee40c98166e97eb104c25ad1adb6b9675a
  [leaf "Secp256k1Point",tuple []]
/-- `core::option::Option` of a secp256r1 point. -/
def r1Option : Ty := user "Enum" 0xcb47311929e7a903ce831cb2b3e67fe265f121b394a36bc46c17cf352547fc
  [leaf "Secp256r1Point",tuple []]
/-- A canonical M31 residue. -/
def m31 : Ty := ints "BoundedInt" [0,2^31-2]
/-- A deferred unsigned 32-bit word. -/
def word : Ty := ints "BoundedIntGuarantee" [0,2^32-1]
/-- A deferred product. -/
def product : Ty := leaf "U128MulGuarantee"
/-- A tuple of eight or sixteen equal words. -/
def words (n : Nat) (t : Ty) : Ty := box (tuple (List.replicate n t))

private def fixed (ins : List Ty) (outs : List (List Ty)) (p : V1.Sierra) (as : List Arg) :
    Option Types := do
  return ⟨← ins.mapM fun t => t p as, ← outs.mapM fun ts => ts.mapM fun t => t p as⟩

private def syscall (ins outs : List Ty) :=
  fixed ([gas,system] ++ ins) [[gas,system] ++ outs,[gas,system,array felt]]

private def curve (name : String) (point option : Ty) :
    List (String × (V1.Sierra → List Arg → Option Types)) :=
  [(name ++ "_new_syscall",syscall [u256,u256] [option]),
   (name ++ "_mul_syscall",syscall [point,u256] [point]),
   (name ++ "_add_syscall",syscall [point,point] [point]),
   (name ++ "_get_xy_syscall",syscall [point] [u256,u256]),
   (name ++ "_get_point_from_x_syscall",syscall [u256,bool] [option])]

private def bitwise (t : Ty) := fixed [leaf "Bitwise",t,t] [[leaf "Bitwise",t,t,t]]

private def multiPop := fixed [rc,snap (array (element (arg 0)))]
  [[rc,snap (array (element (arg 0))),snap (box (arg 0))],[rc,snap (array (element (arg 0)))]]

private def snapshotPop := fixed [snap (array (arg 0))]
  [[snap (array (arg 0)),box (snap (arg 0))],[snap (array (arg 0))]]

/-- One row for each machine integer of these widths. -/
private def widths (row : String → String × (V1.Sierra → List Arg → Option Types))
    (bits signs : List String) : List (String × (V1.Sierra → List Arg → Option Types)) :=
  signs.flatMap fun sign => bits.map fun n => row (sign ++ n)

private def every := ["8","16","32","64","128"]

private def boolPair := fixed [bool,bool] [[bool]]

private def digest := fixed [words 8 (leaf "u32"),leaf "u32",words 16 (leaf "u32")] [[words 8 (leaf "u32")]]

/-- Every operation of the table with its operand and result types. -/
def table : List (String × (V1.Sierra → List Arg → Option Types)) :=
  widths (fun t => (t ++ "_try_from_felt252",fixed [rc,felt] [[rc,leaf t],[rc]]))
    ["8","16","32","64"] ["u"] ++
  widths (fun t => (t ++ "_try_from_felt252",fixed [rc,felt] [[rc,leaf t],[rc]])) every ["i"] ++
  widths (fun t => (t ++ "_is_zero",fixed [leaf t] [[],[nonzero (leaf t)]])) every ["u"] ++
  widths (fun t => ("i" ++ t ++ "_diff",
    fixed [rc,leaf ("i" ++ t),leaf ("i" ++ t)] [[rc,leaf ("u" ++ t)],[rc,leaf ("u" ++ t)]])) every [""] ++ [
  -- Gas counters. Amounts belong to the gas rules.
  ("withdraw_gas",fixed [rc,gas] [[rc,gas],[rc,gas]]),
  ("withdraw_gas_all",fixed [rc,gas,leaf "BuiltinCosts"] [[rc,gas],[rc,gas]]),
  ("redeposit_gas",fixed [gas] [[gas]]),
  ("get_available_gas",fixed [gas] [[gas,leaf "u128"]]),
  ("get_unspent_gas",fixed [gas] [[gas,leaf "u128"]]),
  ("gas_reserve_create",fixed [rc,gas,leaf "u128"] [[rc,gas,leaf "GasReserve"],[rc,gas]]),
  ("gas_reserve_utilize",fixed [gas,leaf "GasReserve"] [[gas]]),
  -- Booleans and field elements.
  ("bool_and_impl",boolPair),
  ("bool_or_impl",boolPair),
  ("bool_xor_impl",boolPair),
  ("bool_not_impl",fixed [bool] [[bool]]),
  ("bool_to_felt252",fixed [bool] [[felt]]),
  ("felt252_is_zero",fixed [felt] [[],[nonzero felt]]),
  ("felt252_div",fixed [felt,nonzero felt] [[felt]]),
  -- Arrays, spans, boxes and nullable values of any declared element.
  ("array_new",fixed [] [[array (arg 0)]]),
  ("array_append",fixed [array (arg 0),arg 0] [[array (arg 0)]]),
  ("array_len",fixed [snap (array (arg 0))] [[leaf "u32"]]),
  ("array_get",fixed [rc,snap (array (arg 0)),leaf "u32"] [[rc,box (snap (arg 0))],[rc]]),
  ("array_slice",fixed [rc,snap (array (arg 0)),leaf "u32",leaf "u32"] [[rc,snap (array (arg 0))],[rc]]),
  ("array_pop_front",fixed [array (arg 0)] [[array (arg 0),box (arg 0)],[array (arg 0)]]),
  ("array_pop_front_consume",fixed [array (arg 0)] [[array (arg 0),box (arg 0)],[]]),
  ("array_snapshot_pop_front",snapshotPop),
  ("array_snapshot_pop_back",snapshotPop),
  ("array_snapshot_multi_pop_front",multiPop),
  ("array_snapshot_multi_pop_back",multiPop),
  ("span_from_tuple",fixed [box (snap (arg 0))] [[snap (array (element (arg 0)))]]),
  ("tuple_from_span",fixed [snap (array (element (arg 0)))] [[snap (box (arg 0))],[]]),
  ("unbox",fixed [box (arg 0)] [[arg 0]]),
  ("into_box",fixed [arg 0] [[box (arg 0)]]),
  ("local_into_box",fixed [arg 0] [[box (arg 0)]]),
  ("box_forward_snapshot",fixed [snap (box (arg 0))] [[box (snap (arg 0))]]),
  ("null",fixed [] [[nullable (arg 0)]]),
  ("nullable_from_box",fixed [box (arg 0)] [[nullable (arg 0)]]),
  ("nullable_forward_snapshot",fixed [snap (nullable (arg 0))] [[nullable (snap (arg 0))]]),
  ("match_nullable",fixed [nullable (arg 0)] [[],[box (arg 0)]]),
  ("struct_boxed_deconstruct",fun p as => do
    return ⟨[← box (arg 0) p as],[← (← members "Struct" (arg 0) p as).mapM fun m =>
      box (fun _ _ => some m) p as]⟩),
  ("enum_boxed_match",fun p as => do
    return ⟨[← box (arg 0) p as],← (← members "Enum" (arg 0) p as).mapM fun m => do
      return [← box (fun _ _ => some m) p as]⟩),
  ("unwrap_non_zero",fixed [nonzero (arg 0)] [[arg 0]]),
  -- Integers with fixed or declared operand types.
  ("downcast",fixed [rc,arg 0] [[rc,arg 1],[rc]]),
  ("u128s_from_felt252",fixed [rc,felt] [[rc,leaf "u128"],[rc,leaf "u128",leaf "u128"]]),
  ("u128_guarantee_mul",fixed [leaf "u128",leaf "u128"] [[leaf "u128",leaf "u128",product]]),
  ("u128_mul_guarantee_verify",fixed [rc,product] [[rc]]),
  ("u128_to_u32_guarantees",fixed [leaf "u128"] [List.replicate 4 word]),
  ("u128_byte_reverse",fixed [leaf "Bitwise",leaf "u128"] [[leaf "Bitwise",leaf "u128"]]),
  ("u256_is_zero",fixed [u256] [[],[nonzero u256]]),
  ("u256_sqrt",fixed [rc,u256] [[rc,leaf "u128"]]),
  ("u256_safe_divmod",fixed [rc,u256,nonzero u256] [[rc,u256,u256,product]]),
  ("u512_safe_divmod_by_u256",fixed [rc,u512,nonzero u256]
    [[rc,u512,u256] ++ List.replicate 5 product]),
  ("u256_guarantee_inv_mod_n",fixed [rc,u256,nonzero u256]
    [[rc,nonzero u256] ++ List.replicate 8 product,[rc,product,product]]),
  ("int_range_try_new",fixed [rc,arg 0,arg 0] [[rc,app "IntRange" [arg 0]],[rc,app "IntRange" [arg 0]]]),
  ("int_range_pop_front",fixed [app "IntRange" [arg 0]] [[],[app "IntRange" [arg 0],arg 0]]),
  ("bytes31_try_from_felt252",fixed [rc,felt] [[rc,leaf "bytes31"],[rc]]),
  ("bytes31_to_felt252",fixed [leaf "bytes31"] [[felt]]),
  -- Builtin records.
  ("bitwise",bitwise (leaf "u128")),
  ("u8_bitwise",bitwise (leaf "u8")),
  ("u16_bitwise",bitwise (leaf "u16")),
  ("u32_bitwise",bitwise (leaf "u32")),
  ("u64_bitwise",bitwise (leaf "u64")),
  ("pedersen",fixed [leaf "Pedersen",felt,felt] [[leaf "Pedersen",felt]]),
  -- Dictionaries.
  ("felt252_dict_entry_get",fixed [app "Felt252Dict" [arg 0],felt] [[app "Felt252DictEntry" [arg 0],arg 0]]),
  ("felt252_dict_squash",fixed [rc,gas,leaf "SegmentArena",app "Felt252Dict" [arg 0]]
    [[rc,gas,leaf "SegmentArena",app "SquashedFelt252Dict" [arg 0]]]),
  ("squashed_felt252_dict_entries",fixed [app "SquashedFelt252Dict" [arg 0]]
    [[array (tuple [felt,arg 0,arg 0])]]),
  -- Curve points.
  ("ec_point_zero",fixed [] [[leaf "EcPoint"]]),
  ("ec_neg",fixed [leaf "EcPoint"] [[leaf "EcPoint"]]),
  ("ec_neg_nz",fixed [nonzero (leaf "EcPoint")] [[nonzero (leaf "EcPoint")]]),
  ("ec_point_is_zero",fixed [leaf "EcPoint"] [[],[nonzero (leaf "EcPoint")]]),
  ("ec_point_unwrap",fixed [nonzero (leaf "EcPoint")] [[felt,felt]]),
  ("ec_point_try_new_nz",fixed [felt,felt] [[nonzero (leaf "EcPoint")],[]]),
  ("ec_point_from_x_nz",fixed [rc,felt] [[rc,nonzero (leaf "EcPoint")],[rc]]),
  ("ec_state_init",fixed [] [[leaf "EcState"]]),
  ("ec_state_add",fixed [leaf "EcState",nonzero (leaf "EcPoint")] [[leaf "EcState"]]),
  ("ec_state_add_mul",fixed [leaf "EcOp",leaf "EcState",felt,nonzero (leaf "EcPoint")]
    [[leaf "EcOp",leaf "EcState"]]),
  ("ec_state_try_finalize_nz",fixed [leaf "EcState"] [[nonzero (leaf "EcPoint")],[]]),
  -- M31 and QM31.
  ("m31_add",fixed [m31,m31] [[m31]]),
  ("m31_sub",fixed [m31,m31] [[m31]]),
  ("m31_mul",fixed [m31,m31] [[m31]]),
  ("m31_div",fixed [m31,nonzero m31] [[m31]]),
  ("qm31_add",fixed [leaf "qm31",leaf "qm31"] [[leaf "qm31"]]),
  ("qm31_sub",fixed [leaf "qm31",leaf "qm31"] [[leaf "qm31"]]),
  ("qm31_mul",fixed [leaf "qm31",leaf "qm31"] [[leaf "qm31"]]),
  ("qm31_div",fixed [leaf "qm31",nonzero (leaf "qm31")] [[leaf "qm31"]]),
  ("qm31_const",fixed [] [[leaf "qm31"]]),
  ("qm31_from_m31",fixed [m31] [[leaf "qm31"]]),
  ("qm31_is_zero",fixed [leaf "qm31"] [[],[nonzero (leaf "qm31")]]),
  ("qm31_pack",fixed [m31,m31,m31,m31] [[leaf "qm31"]]),
  ("qm31_unpack",fixed [rc,leaf "qm31"] [[rc,m31,m31,m31,m31]]),
  -- Circuits.
  ("into_u96_guarantee",fixed [arg 0] [[leaf "U96Guarantee"]]),
  ("try_into_circuit_modulus",fixed [tuple (List.replicate 4 (ints "BoundedInt" [0,2^96-1]))]
    [[leaf "CircuitModulus"],[]]),
  ("init_circuit_data",fixed [rc96] [[rc96,app "CircuitInputAccumulator" [arg 0]]]),
  ("add_circuit_input",fixed [app "CircuitInputAccumulator" [arg 0],
    tuple (List.replicate 4 (leaf "U96Guarantee"))]
    [[app "CircuitData" [arg 0]],[app "CircuitInputAccumulator" [arg 0]]]),
  ("get_circuit_descriptor",fixed [] [[app "CircuitDescriptor" [arg 0]]]),
  ("eval_circuit",fixed [leaf "AddMod",leaf "MulMod",app "CircuitDescriptor" [arg 0],app "CircuitData" [arg 0],
    leaf "CircuitModulus",ints "BoundedInt" [0,0],ints "BoundedInt" [1,1]]
    [[leaf "AddMod",leaf "MulMod",app "CircuitOutputs" [arg 0]],
     [leaf "AddMod",leaf "MulMod",app "CircuitPartialOutputs" [arg 0],leaf "CircuitFailureGuarantee"]]),
  ("get_circuit_output",fixed [app "CircuitOutputs" [arg 0]] [[u384,ints "U96LimbsLtGuarantee" [4]]]),
  ("circuit_failure_guarantee_verify",fixed [rc96,leaf "MulMod",leaf "CircuitFailureGuarantee",
    ints "BoundedInt" [0,0],ints "BoundedInt" [1,1]] [[rc96,leaf "MulMod",ints "U96LimbsLtGuarantee" [4]]]),
  -- Hash states.
  ("sha256_state_handle_init",fixed [words 8 (leaf "u32")] [[leaf "Sha256StateHandle"]]),
  ("sha256_state_handle_digest",fixed [leaf "Sha256StateHandle"] [[words 8 (leaf "u32")]]),
  ("sha512_state_handle_init",fixed [words 8 (leaf "u64")] [[leaf "Sha512StateHandle"]]),
  ("sha512_state_handle_digest",fixed [leaf "Sha512StateHandle"] [[words 8 (leaf "u64")]]),
  ("blake2s_compress",digest),
  ("blake2s_finalize",digest),
  -- Starknet values.
  ("bytes31_const",fixed [] [[leaf "bytes31"]]),
  ("class_hash_const",fixed [] [[leaf "ClassHash"]]),
  ("contract_address_const",fixed [] [[leaf "ContractAddress"]]),
  ("class_hash_to_felt252",fixed [leaf "ClassHash"] [[felt]]),
  ("contract_address_to_felt252",fixed [leaf "ContractAddress"] [[felt]]),
  ("class_hash_try_from_felt252",fixed [rc,felt] [[rc,leaf "ClassHash"],[rc]]),
  ("contract_address_try_from_felt252",fixed [rc,felt] [[rc,leaf "ContractAddress"],[rc]]),
  ("storage_base_address_const",fixed [] [[leaf "StorageBaseAddress"]]),
  ("storage_base_address_from_felt252",fixed [rc,felt] [[rc,leaf "StorageBaseAddress"]]),
  ("storage_address_from_base",fixed [leaf "StorageBaseAddress"] [[leaf "StorageAddress"]]),
  ("storage_address_from_base_and_offset",fixed [leaf "StorageBaseAddress",leaf "u8"] [[leaf "StorageAddress"]]),
  ("storage_address_try_from_felt252",fixed [rc,felt] [[rc,leaf "StorageAddress"],[rc]]),
  ("storage_address_to_felt252",fixed [leaf "StorageAddress"] [[felt]]),
  -- System calls. The second branch always carries the revert data.
  ("keccak_syscall",syscall [wordSpan] [u256]),
  ("sha256_process_block_syscall",syscall [leaf "Sha256StateHandle",words 16 (leaf "u32")] [leaf "Sha256StateHandle"]),
  ("sha512_process_block_syscall",syscall [leaf "Sha512StateHandle",words 16 (leaf "u64")] [leaf "Sha512StateHandle"]),
  ("call_contract_syscall",syscall [leaf "ContractAddress",felt,feltSpan] [feltSpan]),
  ("library_call_syscall",syscall [leaf "ClassHash",felt,feltSpan] [feltSpan]),
  ("meta_tx_v0_syscall",syscall [leaf "ContractAddress",felt,feltSpan,feltSpan] [feltSpan]),
  ("deploy_syscall",syscall [leaf "ClassHash",felt,feltSpan,bool] [leaf "ContractAddress",feltSpan]),
  ("replace_class_syscall",syscall [leaf "ClassHash"] []),
  ("get_class_hash_at_syscall",syscall [leaf "ContractAddress"] [leaf "ClassHash"]),
  ("get_block_hash_syscall",syscall [leaf "u64"] [felt]),
  ("emit_event_syscall",syscall [feltSpan,feltSpan] []),
  ("send_message_to_l1_syscall",syscall [felt,feltSpan] []),
  ("storage_read_syscall",syscall [leaf "u32",leaf "StorageAddress"] [felt]),
  ("storage_write_syscall",syscall [leaf "u32",leaf "StorageAddress",felt] []),
  ("get_execution_info_syscall",syscall []
    [box (named 0x19367431bdedfe09ea99eed9ade3de00f195dd97087ed511b8942ebb45dbc5a)]),
  ("get_execution_info_v2_syscall",syscall []
    [box (named 0x7d4d99e9ed8d285b5c61b493cedb63976bc3d9da867933d829f49ce838b5e7)]),
  ("get_execution_info_v3_syscall",syscall []
    [box (named 0x3dda549830dd1ec87f88217fc4be4b8f53ab537bba2ecca1d3169d839f21191)]),
  ("cheatcode",fixed [feltSpan] [[feltSpan]])]

/-- The table with the calls of both secp256 curves. -/
def rows : List (String × (V1.Sierra → List Arg → Option Types)) :=
  table ++ curve "secp256k1" (leaf "Secp256k1Point") k1Option ++
    curve "secp256r1" (leaf "Secp256r1Point") r1Option

end Producer

/-- The table's row for a declaration, before any check of the registry. -/
def declaredTypes (p : V1.Sierra) (d : V1.Decl) : Option Types := do
  let (name,args) ← key d
  let build ← Producer.rows.lookup name
  build p args

/-- Operand and result types of one declaration in the table. Every type
must have permissions, recomputed and equal to the declared ones. -/
def producerTypes (p : V1.Sierra) (d : V1.Decl) (ctx : ImplCtx) : Option Types := do
  let k ← declaredTypes p d
  guard (p.implFor d ctx).isSome
  guard ((k.inputs ++ k.outputs.flatten).all fun n => (permissions p n).isSome)
  return k

end HairyCairoChecker.Math.Composite
