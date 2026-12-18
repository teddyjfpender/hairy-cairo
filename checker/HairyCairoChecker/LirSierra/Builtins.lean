import HairyCairoChecker.LirSierra.Data

/-! # Explicit cursor and verifier-token types

These are layout checks. The arithmetic and builtin contracts themselves
come from the Sierra refinement relations on the matched operations. -/

namespace HairyCairoChecker.LirSierra

private def packedArithmetic (t : Table) (op : Op) (args : List Nat) (branches : List (List Nat)) :
    Except String Unit := do
  let sig := exactTypes op.name args branches
  let single := fun xs ys => sig xs [ys]
  let m31 := t.require "BoundedInt" [.val 0,.val 2147483646]
  match op.name,op.args with
  | "qm31_const", [.val a,.val b,.val c,.val d] =>
    unless [a,b,c,d].all (fun x => 0 ≤ x && x < 2147483647) do throw "LIR: invalid m31 digit"
    single [] [← t.require "qm31"]
  | "qm31_pack", [] => single (List.replicate 4 (← m31)) [← t.require "qm31"]
  | "qm31_unpack", [] =>
    let rc ← t.require "RangeCheck"
    single [rc,← t.require "qm31"] (rc :: List.replicate 4 (← m31))
  | "qm31_is_zero", [] =>
    let q ← t.require "qm31"
    sig [q] [[],[← t.wrap "NonZero" q]]
  | "qm31_from_m31", [] => single [← m31] [← t.require "qm31"]
  | "qm31_add", [] | "qm31_sub", [] | "qm31_mul", [] | "qm31_div", []
  | "m31_add", [] | "m31_sub", [] | "m31_mul", [] | "m31_div", [] =>
    let ty ← if op.name.startsWith "q" then t.require "qm31" else m31
    let rhs ← if op.name.endsWith "_div" then t.wrap "NonZero" ty else pure ty
    single [ty,rhs] [ty]
  | _, _ => throw "LIR: malformed m31 operation"

private def wide (t : Table) (name : String) (args : List Nat) (branches : List (List Nat)) :
    Except String Unit := do
  let sig := exactTypes name args branches
  let single := fun xs ys => sig xs [ys]
  let u ← t.require "u128"
  let rc := t.require "RangeCheck"
  let guarantee := t.require "U128MulGuarantee"
  match name with
  | "u128_guarantee_mul" => single [u,u] [u,u,← guarantee]
  | "u128_mul_guarantee_verify" => single [← rc,← guarantee] [← rc]
  | "bitwise" =>
    let bw ← t.require "Bitwise"
    single [bw,u,u] [bw,u,u,u]
  | "u128_byte_reverse" =>
    let bw ← t.require "Bitwise"
    single [bw,u] [bw,u]
  | "u128s_from_felt252" => sig [← rc,← t.require "felt252"] [[← rc,u],[← rc,u,u]]
  | "u256_is_zero" =>
    let x ← t.uint256
    sig [x] [[],[← t.wrap "NonZero" x]]
  | "u256_sqrt" => single [← rc,← t.uint256] [← rc,u]
  | "u256_safe_divmod" =>
    let x ← t.uint256
    single [← rc,x,← t.wrap "NonZero" x] [← rc,x,x,← guarantee]
  | "u512_safe_divmod_by_u256" =>
    let x ← t.uint256
    let y ← t.record 1159897769424095660224076697209220737089719684708254832646669860957835732262
      [u,u,u,u]
    single [← rc,y,← t.wrap "NonZero" x] ([← rc,y,x] ++ List.replicate 5 (← guarantee))
  | "u256_guarantee_inv_mod_n" =>
    let x ← t.uint256
    let nz ← t.wrap "NonZero" x
    let token ← guarantee
    sig [← rc,x,nz] [[← rc,nz] ++ List.replicate 8 token,[← rc,token,token]]
  | _ => throw s!"LIR: unknown wide integer operation {name}"

private def curve (t : Table) (name : String) (args : List Nat) (branches : List (List Nat)) :
    Except String Unit := do
  let sig := exactTypes name args branches
  let single := fun xs ys => sig xs [ys]
  let f := t.require "felt252"
  let pt := t.require "EcPoint"
  let nz := pt >>= t.wrap "NonZero"
  let state := t.require "EcState"
  match name with
  | "ec_point_zero" => single [] [← pt]
  | "ec_point_is_zero" => sig [← pt] [[],[← nz]]
  | "ec_neg" => single [← pt] [← pt]
  | "ec_neg_nz" => single [← nz] [← nz]
  | "ec_point_try_new_nz" => sig [← f,← f] [[← nz],[]]
  | "ec_point_unwrap" => single [← nz] [← f,← f]
  | "ec_point_from_x_nz" =>
    let rc ← t.require "RangeCheck"
    sig [rc,← f] [[rc,← nz],[rc]]
  | "ec_state_init" => single [] [← state]
  | "ec_state_add" => single [← state,← nz] [← state]
  | "ec_state_add_mul" =>
    let cursor ← t.require "EcOp"
    single [cursor,← state,← f,← nz] [cursor,← state]
  | "ec_state_try_finalize_nz" => sig [← state] [[← nz],[]]
  | _ => throw s!"LIR: unknown curve operation {name}"

private def circuit (t : Table) (op : Op) (args : List Nat) (branches : List (List Nat)) :
    Except String Unit := do
  let sig := exactTypes op.name args branches
  let single := fun xs ys => sig xs [ys]
  let check := t.require "RangeCheck96"
  let mul := t.require "MulMod"
  let guarantee := t.require "U96Guarantee"
  let lt := fun n => t.require "U96LimbsLtGuarantee" [.val n]
  let u96 := t.require "BoundedInt" [.val 0,.val (2^96-1)]
  let zero := t.require "BoundedInt" [.val 0,.val 0]
  let one := t.require "BoundedInt" [.val 1,.val 1]
  match op.name,op.args with
  | "try_into_circuit_modulus", [] =>
    sig [← t.tuple (List.replicate 4 (← u96))] [[← t.require "CircuitModulus"],[]]
  | "init_circuit_data", [.ty a] =>
    single [← check] [← check,← t.wrap "CircuitInputAccumulator" a]
  | "add_circuit_input", [.ty a] =>
    let acc ← t.wrap "CircuitInputAccumulator" a
    sig [acc,← t.tuple (List.replicate 4 (← guarantee))] [[← t.wrap "CircuitData" a],[acc]]
  | "get_circuit_descriptor", [.ty a] => single [] [← t.wrap "CircuitDescriptor" a]
  | "eval_circuit", [.ty a] =>
    let add ← t.require "AddMod"
    sig [add,← mul,← t.wrap "CircuitDescriptor" a,← t.wrap "CircuitData" a,
         ← t.require "CircuitModulus",← zero,← one]
      [[add,← mul,← t.wrap "CircuitOutputs" a],
       [add,← mul,← t.wrap "CircuitPartialOutputs" a,← t.require "CircuitFailureGuarantee"]]
  | "get_circuit_output", [.ty a,.ty _] =>
    let value ← t.record 1522814854757834472230132341902684137345606109910888798041442318854665910459
      (List.replicate 4 (← u96))
    single [← t.wrap "CircuitOutputs" a] [value,← lt 4]
  | "circuit_failure_guarantee_verify", [] =>
    single [← check,← mul,← t.require "CircuitFailureGuarantee",← zero,← one] [← check,← mul,← lt 4]
  | "into_u96_guarantee", [.ty a] =>
    let .bounded r := (← fetch t.types a).repr | throw "LIR: expected a bounded limb"
    unless 0 ≤ r.lo && r.hi < 2^96 do throw "LIR: limb too wide"
    single [a] [← guarantee]
  | "u96_guarantee_verify", [] => single [← check,← guarantee] [← check]
  | "u96_single_limb_less_than_guarantee_verify", [] => single [← lt 1] [← guarantee]
  | "u96_limbs_less_than_guarantee_verify", [.val n] =>
    unless 2 ≤ n && n ≤ 4 do throw "LIR: invalid peeling width"
    sig [← lt n] [[← lt (n-1)],[← guarantee]]
  | "u96_limbs_less_than_guarantee_verify_v2", [.val n] =>
    unless 1 ≤ n && n ≤ 4 do throw "LIR: invalid multi-limb width"
    single [← check,← lt n] [← check]
  | _, _ => throw s!"LIR: malformed circuit operation {op.name}"

/-- Check every multi-cell argument and token, including consumption
on the failure branch of circuits and modular inversions. -/
def checkBuiltins (t : Table) (op : Op) (args : List Nat) (branches : List (List Nat)) :
    Except String Unit := do
  let single := fun xs ys => exactTypes op.name args branches xs [ys]
  if op.name.startsWith "qm31_" || op.name.startsWith "m31_" then
    return ← packedArithmetic t op args branches
  if op.name.contains "circuit" || op.name.startsWith "u96_" || op.name == "into_u96_guarantee" then
    return ← circuit t op args branches
  if op.name.startsWith "ec_" && op.args.isEmpty then return ← curve t op.name args branches
  if ["u128_guarantee_mul","u128_mul_guarantee_verify","bitwise","u128_byte_reverse",
      "u128s_from_felt252","u256_is_zero","u256_sqrt","u256_safe_divmod",
      "u512_safe_divmod_by_u256","u256_guarantee_inv_mod_n"].contains op.name && op.args.isEmpty then
    return ← wide t op.name args branches
  match op.name,op.args with
  | "pedersen", [] =>
    let cursor ← t.require "Pedersen"
    let x ← t.require "felt252"
    single [cursor,x,x] [cursor,x]
  | "hades_permutation", [] =>
    let cursor ← t.require "Poseidon"
    let x ← t.require "felt252"
    single [cursor,x,x,x] [cursor,x,x,x]
  | "blake2s_compress", [] | "blake2s_finalize", []
  | "blake2s_compress_guarantees", [] | "blake2s_finalize_guarantees", [] =>
    let count ← t.require "u32"
    let state ← t.fixedBox count 8
    let item ← if op.name.endsWith "_guarantees" then
      t.require "BoundedIntGuarantee" [.val 0,.val 4294967295] else pure count
    single [state,count,← t.fixedBox item 16] [state]
  | "sha256_state_handle_init", [] | "sha256_state_handle_digest", []
  | "sha512_state_handle_init", [] | "sha512_state_handle_digest", [] =>
    let large := op.name.startsWith "sha512"
    let state ← t.require (if large then "Sha512StateHandle" else "Sha256StateHandle")
    let words ← t.fixedBox (← t.require (if large then "u64" else "u32")) 8
    if op.name.endsWith "_init" then single [words] [state] else single [state] [words]
  | _, _ => checkData t op args branches

end HairyCairoChecker.LirSierra
