import HairyCairoChecker.LirSierra.Builtins

/-! # Resolved system-call boundaries

The canonical record tags below are user type IDs of the pinned corelib
types. Checking both tag and members prevents another record of the same
size from impersonating an ABI parameter. This checks the caller side,
including gas, System and the revert payload. External host responses
retain the assumptions of the corresponding Sierra primitive. -/

namespace HairyCairoChecker.LirSierra

private def feltSpan (t : Table) : Except String Nat := do
  t.record 782572820229152792105145177694740816763001980856532159945905090893343825762
    [← t.view (← t.require "felt252")]

private def executionInfo (t : Table) (version : Nat) : Except String Nat := do
  let f ← t.require "felt252"
  let address ← t.require "ContractAddress"
  let u ← t.require "u64"
  let wide ← t.require "u128"
  let felts ← feltSpan t
  let box := t.wrap "Box"
  let block ← box (← t.record 1584064236820419267635853880275057357497142966426465622513080398763825874917
    [u,u,address])
  let (txHash,infoHash) : Nat × Nat ← match version with
    | 1 => pure (1311591681366727100053328626396740590119038174476558212695017318172456171879,
        712752056230952147112465546512164546685036797379963700882913452643338533978)
    | 2 => pure (1485298396456562585458258705735398759980834552075423021701728656790685322041,
        221391467073327924041011052339733471441050020995554893254144785727444530663)
    | 3 => pure (1292551471656274596626157764771130186752909739429321150934438911874653119563,
        1748552517090744680153050753915764682608896279641209830490992044970179957137)
    | _ => throw "LIR: unknown execution info version"
  let mut fields := [f,address,wide,felts,f,f,f]
  if version > 1 then
    let resource ← t.record 1449063728204456669537166935530586908681132053296035067898008429082243872008
      [f,u,wide]
    let bounds ← t.record 610414687265092333515030097572820485100775140138339320017824976575632481516
      [← t.view resource]
    let mode ← t.require "u32"
    fields := fields ++ [bounds,wide,felts,mode,mode,felts]
    if version == 3 then fields := fields ++ [felts]
  let tx ← box (← t.record txHash fields)
  box (← t.record infoHash [block,tx,address,address,f])

private def pointCall (t : Table) (name : String) : Except String (List Nat × List Nat) := do
  let r1 := name.startsWith "secp256r1_"
  let point ← t.require (if r1 then "Secp256r1Point" else "Secp256k1Point")
  let optionId := if r1 then 359161301828066816353896056394890427804574373516281633701680940220256962556
                  else 1398669743760131059097706040648486469726257380560733514231441300013520086874
  let wide := t.uint256
  let option : Except String Nat := do
    t.require "Enum" [.user optionId,.ty point,.ty (← t.tuple [])]
  match name with
  | "secp256r1_new_syscall" | "secp256k1_new_syscall" => return ([← wide,← wide],[← option])
  | "secp256r1_add_syscall" | "secp256k1_add_syscall" => return ([point,point],[point])
  | "secp256r1_mul_syscall" | "secp256k1_mul_syscall" => return ([point,← wide],[point])
  | "secp256r1_get_point_from_x_syscall" | "secp256k1_get_point_from_x_syscall" =>
    return ([← wide,← t.boolean],[← option])
  | "secp256r1_get_xy_syscall" | "secp256k1_get_xy_syscall" => return ([point],[← wide,← wide])
  | _ => throw s!"LIR: unknown point syscall {name}"

private def systemCall (t : Table) (name : String) : Except String (List Nat × List Nat) := do
  let f := t.require "felt252"
  let addr := t.require "ContractAddress"
  let slot := t.require "StorageAddress"
  let hash := t.require "ClassHash"
  let span := feltSpan t
  match name with
  | "storage_read_syscall" => return ([← t.require "u32",← slot],[← f])
  | "storage_write_syscall" => return ([← t.require "u32",← slot,← f],[])
  | "get_block_hash_syscall" => return ([← t.require "u64"],[← f])
  | "get_execution_info_syscall" => return ([],[← executionInfo t 1])
  | "get_execution_info_v2_syscall" => return ([],[← executionInfo t 2])
  | "get_execution_info_v3_syscall" => return ([],[← executionInfo t 3])
  | "get_class_hash_at_syscall" => return ([← addr],[← hash])
  | "replace_class_syscall" => return ([← hash],[])
  | "call_contract_syscall" => return ([← addr,← f,← span],[← span])
  | "deploy_syscall" => return ([← hash,← f,← span,← t.boolean],[← addr,← span])
  | "meta_tx_v0_syscall" => return ([← addr,← f,← span,← span],[← span])
  | "library_call_syscall" => return ([← hash,← f,← span],[← span])
  | "emit_event_syscall" => return ([← span,← span],[])
  | "send_message_to_l1_syscall" => return ([← f,← span],[])
  | "keccak_syscall" =>
    let words ← t.record 1795404030673916403924765535833065922923308905235671705465484589114192026806
      [← t.view (← t.require "u64")]
    return ([words],[← t.uint256])
  | "sha256_process_block_syscall" | "sha512_process_block_syscall" =>
    let large := name.startsWith "sha512"
    let h ← t.require (if large then "Sha512StateHandle" else "Sha256StateHandle")
    let block ← t.fixedBox (← t.require (if large then "u64" else "u32")) 16
    return ([h,block],[h])
  | _ => pointCall t name

private def scalarType : String → String
  | "contract_address" => "ContractAddress"
  | "class_hash" => "ClassHash"
  | "storage_base_address" => "StorageBaseAddress"
  | "storage_address" => "StorageAddress"
  | _ => "bytes31"

/-- Check one operation at concrete parameter and branch types. The
non-system operations are dispatched to the other specialization families. -/
def specialize (t : Table) (op : Op) (args : List Nat) (branches : List (List Nat)) :
    Except String Unit := do
  let sig := exactTypes op.name args branches
  let single := fun xs ys => sig xs [ys]
  if op.name.endsWith "_syscall" then
    unless op.args.isEmpty do throw "LIR: unexpected syscall generics"
    let (ins,outs) ← systemCall t op.name
    let tokens := [← t.require "GasBuiltin",← t.require "System"]
    let revert ← t.wrap "Array" (← t.require "felt252")
    return ← sig (tokens ++ ins) [tokens ++ outs,tokens ++ [revert]]
  match op.name,op.args with
  | "contract_address_const", [.val x] | "class_hash_const", [.val x]
  | "storage_base_address_const", [.val x] | "bytes31_const", [.val x] =>
    let name := scalarType (op.name.dropEnd "_const".length).toString
    let limit : Int := if name == "bytes31" then 2^248
                       else if name == "StorageBaseAddress" then 2^251-256 else 2^251
    unless 0 ≤ x && x < limit do throw "LIR: literal outside address or byte range"
    single [] [← t.require name]
  | "contract_address_to_felt252", [] | "storage_address_to_felt252", []
  | "class_hash_to_felt252", [] | "bytes31_to_felt252", [] =>
    let name := scalarType (op.name.dropEnd "_to_felt252".length).toString
    single [← t.require name] [← t.require "felt252"]
  | "class_hash_try_from_felt252", [] | "contract_address_try_from_felt252", []
  | "storage_address_try_from_felt252", [] | "bytes31_try_from_felt252", [] =>
    let name := scalarType (op.name.dropEnd "_try_from_felt252".length).toString
    let rc ← t.require "RangeCheck"
    sig [rc,← t.require "felt252"] [[rc,← t.require name],[rc]]
  | "storage_address_from_base", [] =>
    single [← t.require "StorageBaseAddress"] [← t.require "StorageAddress"]
  | "storage_address_from_base_and_offset", [] =>
    single [← t.require "StorageBaseAddress",← t.require "u8"] [← t.require "StorageAddress"]
  | "storage_base_address_from_felt252", [] =>
    let rc ← t.require "RangeCheck"
    single [rc,← t.require "felt252"] [rc,← t.require "StorageBaseAddress"]
  | "cheatcode", [.val _] => single [← feltSpan t] [← feltSpan t]
  | _, _ => checkBuiltins t op args branches

end HairyCairoChecker.LirSierra
