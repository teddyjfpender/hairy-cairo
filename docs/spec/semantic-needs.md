# What each unproved program still needs

> **History.** This is a measurement at commit `f7c273d2`, with notes on what came later. For what is missing from the
> Cairo source to CASM, which is another question, see [What is missing](source-frontier.md).

A semantic refusal names only the first obstacle. This page lists all of them.
It covers the 71 programs of the 2.22.0 corpus that had no proved semantic
typing on either route at revision `f7c273d2`. The method asks the checker's own
domain and rule functions about every declared type, every signature and every
statement. See [automatic typing](automatic-typing.md) for the rules.

The rules added since then finish one program, `u256_inv_mod`, on both routes.
They supply every need for locals, `upcast`, `downcast` and interval arithmetic
in the table.

The [book of all functions](automatic-typing.md#loops-and-recursive-functions)
then supplies `gas measure`, `withdraw_gas`, `redeposit_gas`, panic payloads in
several functions, and results with leading implicit arguments. It finishes nine
programs on both routes: amm_swap, closures, felt_div, loop_break, loop_sum,
mutual_recursion, recursion_fib, u16_math and u256_divmod. Each of the other 61
programs still has another rule missing. The ranking below is the baseline.

A weaker level now covers eight of those 61. [Its section](#safe-typed-returns)
lists what the last 53 programs need, most common first.

The list is a diagnostic, not a proof. A program with nothing missing can still
be refused by the traversal, for example for a result layout. Two entries stand
for more than one rule:

* `gas measure` means that a loop or recursive call needs a decreasing gas
  counter. It is listed for every program that withdraws gas. A `withdraw_gas`
  that also charges builtins reads their prices from the heap. That variant is
  still missing. It blocks bitwise_u256 and pedersen_hash, next to the builtin.
* `array_new`, `array_append`, `enum_init` and `type Array` often occur only in
  a panic payload. The existing payload helper covers one shared copy, so
  `u256_inv_mod` is accepted although the survey still lists them.

Rules fall into three groups by what the Sierra relation says.

| Group | Examples | Consequence |
|---|---|---|
| Deterministic, or free only in values that nothing can read | interval arithmetic, casts, locals, modular inversion | Proved here. No level changes. |
| Free choice of an address | `array_new`, `into_box`, dictionaries | At most `exact-up-to-allocation`. |
| Reads the heap | `bitwise`, `uN_bitwise`, `pedersen`, `hades_permutation`, `unbox`, `ec_state_*` | No unconditional rule exists. On a heap without the expected builtin cells the relation admits no return, so both current levels, which quantify over every heap, would be false. These need a level conditional on the heap. |

`unsafe_panic` has no return at all, so a program that reaches it is outside
both levels too.

## Ranking

Each step adds the set of rules that finishes the most programs for each new
rule, given the earlier steps. The rows are the reference route at the baseline.
The native route differs only for the programs marked below.

| Step | Rules added | Programs finished |
|---|---|---|
| 1 | `bitwise` | 1: bitwise_ops |
| 2 | `u16_bitwise` | 1: uint_narrow |
| 3 | `unsafe_panic` | 1: unreachable_branch |
| 4 | `array_append`, `array_new`, `bounded_int_sub`, `bounded_int_trim_max`, `bounded_int_trim_min`, `enable_ap_tracking`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `upcast`, `withdraw_gas` | 9: amm_swap, bitwise_u256, closures, felt_div, loop_break, loop_sum, mutual_recursion, u16_math, u256_divmod |
| 5 | `array_len`, `array_pop_front`, `array_snapshot_pop_front`, `locals`, `type enum`, `type result`, `unbox` | 9: enum_payloads, erc20_event_serde, erc20_supply_u256, felt_compare, generics_traits, option_result, recursion_fib, serde_roundtrip, u256_checked_math |
| 6 | `array_get` | 2: array_ops, insertion_sort |
| 7 | `pedersen` | 2: merkle_claim, pedersen_hash |
| 8 | `get_unspent_gas` | 1: gas_with_builtins |
| 9 | `type Box` | 1: nested_arrays |
| 10 | `array_slice` | 1: multicall_calldata |
| 11 | `u64_bitwise` | 1: shifts_pow2 |
| 12 | `array_snapshot_pop_back` | 1: span_slice |
| 13 | `u8_bitwise` | 1: u8_math |
| 14 | `felt252_dict_entry_finalize`, `felt252_dict_entry_get`, `felt252_dict_new`, `felt252_dict_squash`, `get_builtin_costs`, `hades_permutation`, `type Felt252Dict`, `type SquashedFelt252Dict`, `withdraw_gas_all` | 8: account_multisig, dict_entry, dict_felt, erc20_allowance, erc20_transfer, hash_mix, poseidon_hash, tx_nonce_hash |
| 15 | `squashed_felt252_dict_entries` | 1: dict_entries |
| 16 | `print`, `trace` | 1: debug_branch |
| 17 | `emit_event_syscall`, `send_message_to_l1_syscall` | 1: sn_events |
| 18 | `array_pop_front_consume`, `into_box` | 1: snapshots_bytes31 |
| 19 | `u256_guarantee_inv_mod_n`, `unwrap_non_zero` | 1: u256_inv_mod |
| 20 | `bounded_int_div_rem`, `bounded_int_mul`, `downcast`, `enum_from_bounded_int` | 2: byte_array, bytes31_ops |
| 21 | `keccak_syscall`, `u128_byte_reverse` | 1: keccak_u256 |
| 22 | `bounded_int_add`, `bounded_int_constrain` | 1: panic_message |
| 23 | `drop`, `dup`, `int_range_pop_front`, `int_range_try_new`, `store_temp`, `type Struct` | 2: range_iterator, range_signed |
| 24 | `blake2s_compress`, `blake2s_finalize`, `local_into_box`, `u32_bitwise` | 1: blake_blocks |
| 25 | `const_as_box`, `enum_boxed_match`, `gas_reserve_create`, `gas_reserve_utilize` | 1: boxed_enum_gas |
| 26 | `match_nullable`, `null`, `nullable_from_box` | 1: nullable_box |
| 27 | `box_forward_snapshot`, `nullable_forward_snapshot`, `type Nullable` | 1: forward_snapshots |
| 28 | `cheatcode`, `get_execution_info_v3_syscall`, `span_from_tuple` | 1: sn_cheatcode |
| 29 | `array_snapshot_multi_pop_back`, `struct_boxed_deconstruct`, `tuple_from_span` | 1: boxes_spans |
| 30 | `get_block_hash_syscall`, `get_execution_info_syscall`, `get_execution_info_v2_syscall` | 1: sn_exec_info |
| 31 | `blake2s_compress_guarantees`, `blake2s_finalize_guarantees`, `type BoundedIntGuarantee`, `u128_to_u32_guarantees` | 1: blake_guarantees |
| 32 | `array_snapshot_multi_pop_front`, `sha256_process_block_syscall`, `sha256_state_handle_digest`, `sha256_state_handle_init`, `type Sha256StateHandle` | 1: sha256_words |
| 33 | `sha512_process_block_syscall`, `sha512_state_handle_digest`, `sha512_state_handle_init`, `type Sha512StateHandle` | 1: sha512_block |
| 34 | `call_contract_syscall`, `deploy_syscall`, `get_class_hash_at_syscall`, `library_call_syscall`, `meta_tx_v0_syscall`, `replace_class_syscall` | 1: sn_calls |
| 35 | `secp256k1_add_syscall`, `secp256k1_get_point_from_x_syscall`, `secp256k1_get_xy_syscall`, `secp256k1_mul_syscall`, `secp256k1_new_syscall`, `type Secp256k1Point` | 1: sn_secp256k1 |
| 36 | `secp256r1_add_syscall`, `secp256r1_get_point_from_x_syscall`, `secp256r1_get_xy_syscall`, `secp256r1_mul_syscall`, `secp256r1_new_syscall`, `type Secp256r1Point` | 1: sn_secp256r1 |
| 37 | `storage_address_from_base`, `storage_address_from_base_and_offset`, `storage_base_address_const`, `storage_base_address_from_felt252`, `storage_read_syscall`, `storage_write_syscall` | 1: sn_storage |
| 38 | `ec_point_try_new_nz`, `ec_point_unwrap`, `ec_state_add_mul`, `ec_state_init`, `ec_state_try_finalize_nz`, `type EcPoint`, `type EcState`, `type NonZero` | 1: ec_ops |
| 39 | `ec_neg`, `ec_neg_nz`, `ec_point_from_x_nz`, `ec_point_is_zero`, `ec_point_zero`, `ec_state_add` | 1: ec_points |
| 40 | `add_circuit_input`, `circuit_failure_guarantee_verify`, `eval_circuit`, `get_circuit_descriptor`, `get_circuit_output`, `init_circuit_data`, `into_u96_guarantee`, `try_into_circuit_modulus`, `type Circuit`, `type CircuitData`, `type CircuitInput`, `type CircuitInputAccumulator`, `type CircuitModulus`, `type CircuitPartialOutputs`, `type InverseGate`, `type MulModGate`, `type U96Guarantee`, `u96_limbs_less_than_guarantee_verify_v2` | 2: circuit_failure, circuit_inverse |
| 41 | `type AddModGate` | 1: circuit_modmul |
| 42 | `type SubModGate` | 1: circuit_shared |
| 43 | `m31_add`, `m31_div`, `m31_mul`, `m31_sub`, `qm31_add`, `qm31_const`, `qm31_div`, `qm31_from_m31`, `qm31_is_zero`, `qm31_mul`, `qm31_pack`, `qm31_sub`, `qm31_unpack`, `type qm31` | 1: qm31_ops |

## Per program

*Supplied* lists the baseline needs that a rule now covers. Programs without a
native row need the same rules on both routes.

| Program | Supplied | Still missing |
|---|---|---|
| account_multisig | `bounded_int_trim_max`, `locals`, `upcast` | `array_append`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `enum_match_v2`, `felt252_dict_entry_finalize`, `felt252_dict_entry_get`, `felt252_dict_new`, `felt252_dict_squash`, `gas measure`, `get_builtin_costs`, `hades_permutation`, `redeposit_gas`, `type Array`, `type Felt252Dict`, `type Felt252DictEntry`, `type SquashedFelt252Dict`, `type result`, `unbox`, `withdraw_gas`, `withdraw_gas_all` |
| account_multisig (native) | `bounded_int_trim_max`, `locals`, `upcast` | `array_append`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `enum_match_v2`, `felt252_dict_entry_finalize`, `felt252_dict_entry_get`, `felt252_dict_new`, `felt252_dict_squash`, `gas measure`, `get_builtin_costs`, `hades_permutation`, `redeposit_gas`, `type Array`, `type Felt252Dict`, `type SquashedFelt252Dict`, `type result`, `unbox`, `withdraw_gas`, `withdraw_gas_all` |
| amm_swap | `bounded_int_sub`, `bounded_int_trim_max`, `bounded_int_trim_min`, `enable_ap_tracking`, `upcast` | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `withdraw_gas` |
| array_ops | `bounded_int_trim_max`, `enable_ap_tracking`, `locals`, `upcast` | `array_append`, `array_get`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `redeposit_gas`, `type Array`, `type result`, `unbox`, `withdraw_gas` |
| bitwise_ops | none | `bitwise` |
| bitwise_u256 | `bounded_int_trim_max`, `upcast` | `array_append`, `array_new`, `bitwise`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `withdraw_gas` |
| blake_blocks | `locals` | `blake2s_compress`, `blake2s_finalize`, `local_into_box`, `u32_bitwise`, `unbox` |
| blake_guarantees | `locals` | `blake2s_compress_guarantees`, `blake2s_finalize_guarantees`, `const_as_box`, `local_into_box`, `type BoundedIntGuarantee`, `type Box`, `u128_to_u32_guarantees`, `u32_bitwise`, `unbox` |
| boxed_enum_gas | none | `const_as_box`, `enum_boxed_match`, `gas_reserve_create`, `gas_reserve_utilize`, `redeposit_gas`, `type Box`, `type enum`, `unbox` |
| boxes_spans | `enable_ap_tracking`, `locals` | `array_append`, `array_new`, `array_pop_front`, `array_snapshot_multi_pop_back`, `const_as_box`, `enum_init`, `enum_match_v2`, `gas measure`, `get_unspent_gas`, `local_into_box`, `redeposit_gas`, `span_from_tuple`, `struct_boxed_deconstruct`, `tuple_from_span`, `type Array`, `type enum`, `type result`, `unbox`, `withdraw_gas` |
| byte_array | `bounded_int_div_rem`, `bounded_int_mul`, `bounded_int_sub`, `bounded_int_trim_max`, `bounded_int_trim_min`, `downcast`, `upcast` | `array_append`, `array_get`, `array_len`, `array_new`, `enum_from_bounded_int`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `type enum`, `type result`, `unbox`, `withdraw_gas` |
| bytes31_ops | `bounded_int_div_rem`, `bounded_int_trim_max`, `downcast`, `upcast` | `array_append`, `array_new`, `enum_from_bounded_int`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `type enum`, `withdraw_gas` |
| circuit_failure | none | `add_circuit_input`, `array_append`, `array_new`, `circuit_failure_guarantee_verify`, `enum_init`, `enum_match_v2`, `eval_circuit`, `get_circuit_descriptor`, `get_circuit_output`, `init_circuit_data`, `into_u96_guarantee`, `try_into_circuit_modulus`, `type Array`, `type Circuit`, `type CircuitData`, `type CircuitInput`, `type CircuitInputAccumulator`, `type CircuitModulus`, `type CircuitPartialOutputs`, `type InverseGate`, `type MulModGate`, `type U96Guarantee`, `u96_limbs_less_than_guarantee_verify_v2` |
| circuit_failure (native) | none | `add_circuit_input`, `array_append`, `array_new`, `circuit_failure_guarantee_verify`, `enum_init`, `enum_match_v2`, `eval_circuit`, `get_circuit_descriptor`, `get_circuit_output`, `init_circuit_data`, `into_u96_guarantee`, `try_into_circuit_modulus`, `type Array`, `type Circuit`, `type CircuitData`, `type CircuitFailureGuarantee`, `type CircuitInput`, `type CircuitInputAccumulator`, `type CircuitModulus`, `type CircuitPartialOutputs`, `type InverseGate`, `type MulModGate`, `type U96Guarantee`, `u96_limbs_less_than_guarantee_verify_v2` |
| circuit_inverse | none | `add_circuit_input`, `array_append`, `array_new`, `circuit_failure_guarantee_verify`, `enum_init`, `enum_match_v2`, `eval_circuit`, `get_circuit_descriptor`, `get_circuit_output`, `init_circuit_data`, `into_u96_guarantee`, `try_into_circuit_modulus`, `type Array`, `type Circuit`, `type CircuitData`, `type CircuitInput`, `type CircuitInputAccumulator`, `type CircuitModulus`, `type CircuitPartialOutputs`, `type InverseGate`, `type MulModGate`, `type U96Guarantee`, `u96_limbs_less_than_guarantee_verify_v2` |
| circuit_inverse (native) | none | `add_circuit_input`, `array_append`, `array_new`, `circuit_failure_guarantee_verify`, `enum_init`, `enum_match_v2`, `eval_circuit`, `get_circuit_descriptor`, `get_circuit_output`, `init_circuit_data`, `into_u96_guarantee`, `try_into_circuit_modulus`, `type Array`, `type Circuit`, `type CircuitData`, `type CircuitFailureGuarantee`, `type CircuitInput`, `type CircuitInputAccumulator`, `type CircuitModulus`, `type CircuitPartialOutputs`, `type InverseGate`, `type MulModGate`, `type U96Guarantee`, `u96_limbs_less_than_guarantee_verify_v2` |
| circuit_modmul | none | `add_circuit_input`, `array_append`, `array_new`, `circuit_failure_guarantee_verify`, `enum_init`, `enum_match_v2`, `eval_circuit`, `get_circuit_descriptor`, `get_circuit_output`, `init_circuit_data`, `into_u96_guarantee`, `try_into_circuit_modulus`, `type AddModGate`, `type Array`, `type Circuit`, `type CircuitData`, `type CircuitInput`, `type CircuitInputAccumulator`, `type CircuitModulus`, `type CircuitPartialOutputs`, `type MulModGate`, `type U96Guarantee`, `u96_limbs_less_than_guarantee_verify_v2` |
| circuit_modmul (native) | none | `add_circuit_input`, `array_append`, `array_new`, `circuit_failure_guarantee_verify`, `enum_init`, `enum_match_v2`, `eval_circuit`, `get_circuit_descriptor`, `get_circuit_output`, `init_circuit_data`, `into_u96_guarantee`, `try_into_circuit_modulus`, `type AddModGate`, `type Array`, `type Circuit`, `type CircuitData`, `type CircuitFailureGuarantee`, `type CircuitInput`, `type CircuitInputAccumulator`, `type CircuitModulus`, `type CircuitPartialOutputs`, `type MulModGate`, `type U96Guarantee`, `u96_limbs_less_than_guarantee_verify_v2` |
| circuit_shared | none | `add_circuit_input`, `array_append`, `array_new`, `circuit_failure_guarantee_verify`, `enum_init`, `enum_match_v2`, `eval_circuit`, `get_circuit_descriptor`, `get_circuit_output`, `init_circuit_data`, `into_u96_guarantee`, `try_into_circuit_modulus`, `type AddModGate`, `type Array`, `type Circuit`, `type CircuitData`, `type CircuitInput`, `type CircuitInputAccumulator`, `type CircuitModulus`, `type CircuitPartialOutputs`, `type MulModGate`, `type SubModGate`, `type U96Guarantee`, `u96_limbs_less_than_guarantee_verify_v2` |
| circuit_shared (native) | none | `add_circuit_input`, `array_append`, `array_new`, `circuit_failure_guarantee_verify`, `enum_init`, `enum_match_v2`, `eval_circuit`, `get_circuit_descriptor`, `get_circuit_output`, `init_circuit_data`, `into_u96_guarantee`, `try_into_circuit_modulus`, `type AddModGate`, `type Array`, `type Circuit`, `type CircuitData`, `type CircuitFailureGuarantee`, `type CircuitInput`, `type CircuitInputAccumulator`, `type CircuitModulus`, `type CircuitPartialOutputs`, `type MulModGate`, `type SubModGate`, `type U96Guarantee`, `u96_limbs_less_than_guarantee_verify_v2` |
| closures | `bounded_int_trim_max`, `upcast` | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `withdraw_gas` |
| debug_branch | none | `array_append`, `array_new`, `print`, `trace`, `type Array` |
| dict_entries | none | `array_len`, `felt252_dict_entry_finalize`, `felt252_dict_entry_get`, `felt252_dict_new`, `felt252_dict_squash`, `squashed_felt252_dict_entries`, `type Array`, `type Felt252Dict`, `type SquashedFelt252Dict` |
| dict_entry | `bounded_int_trim_max`, `locals`, `upcast` | `array_append`, `array_new`, `enum_init`, `felt252_dict_entry_finalize`, `felt252_dict_entry_get`, `felt252_dict_new`, `felt252_dict_squash`, `gas measure`, `redeposit_gas`, `type Array`, `type Felt252Dict`, `type SquashedFelt252Dict`, `type result`, `withdraw_gas` |
| dict_felt | `enable_ap_tracking`, `locals` | `array_append`, `array_new`, `enum_init`, `felt252_dict_entry_finalize`, `felt252_dict_entry_get`, `felt252_dict_new`, `felt252_dict_squash`, `gas measure`, `redeposit_gas`, `type Array`, `type Felt252Dict`, `type SquashedFelt252Dict`, `type result`, `withdraw_gas` |
| ec_ops | none | `array_append`, `array_new`, `ec_point_try_new_nz`, `ec_point_unwrap`, `ec_state_add_mul`, `ec_state_init`, `ec_state_try_finalize_nz`, `enum_init`, `type Array`, `type EcPoint`, `type EcState`, `type NonZero` |
| ec_points | none | `array_append`, `array_new`, `ec_neg`, `ec_neg_nz`, `ec_point_from_x_nz`, `ec_point_is_zero`, `ec_point_unwrap`, `ec_point_zero`, `ec_state_add`, `ec_state_init`, `ec_state_try_finalize_nz`, `enum_init`, `type Array`, `type EcPoint`, `type EcState`, `type NonZero`, `unwrap_non_zero` |
| enum_payloads | `enable_ap_tracking` | `array_append`, `array_new`, `array_pop_front`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `redeposit_gas`, `type Array`, `type enum`, `type result`, `unbox`, `withdraw_gas` |
| erc20_allowance | `enable_ap_tracking`, `locals` | `array_append`, `array_new`, `array_pop_front`, `enum_init`, `felt252_dict_entry_finalize`, `felt252_dict_entry_get`, `felt252_dict_new`, `felt252_dict_squash`, `gas measure`, `hades_permutation`, `redeposit_gas`, `type Array`, `type Felt252Dict`, `type Felt252DictEntry`, `type SquashedFelt252Dict`, `type enum`, `type result`, `unbox`, `withdraw_gas` |
| erc20_allowance (native) | `enable_ap_tracking`, `locals` | `array_append`, `array_new`, `array_pop_front`, `enum_init`, `felt252_dict_entry_finalize`, `felt252_dict_entry_get`, `felt252_dict_new`, `felt252_dict_squash`, `gas measure`, `hades_permutation`, `redeposit_gas`, `type Array`, `type Felt252Dict`, `type SquashedFelt252Dict`, `type enum`, `type result`, `unbox`, `withdraw_gas` |
| erc20_event_serde | `locals` | `array_append`, `array_len`, `array_new`, `array_pop_front`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `redeposit_gas`, `type Array`, `type enum`, `type result`, `unbox`, `withdraw_gas` |
| erc20_supply_u256 | `bounded_int_sub`, `bounded_int_trim_max`, `bounded_int_trim_min`, `enable_ap_tracking`, `upcast` | `array_append`, `array_new`, `array_pop_front`, `enum_init`, `gas measure`, `redeposit_gas`, `type Array`, `type result`, `unbox`, `withdraw_gas` |
| erc20_transfer | `bounded_int_trim_max`, `enable_ap_tracking`, `locals`, `upcast` | `array_append`, `array_new`, `array_pop_front`, `enum_init`, `felt252_dict_entry_finalize`, `felt252_dict_entry_get`, `felt252_dict_new`, `felt252_dict_squash`, `gas measure`, `redeposit_gas`, `type Array`, `type Felt252Dict`, `type SquashedFelt252Dict`, `type result`, `unbox`, `withdraw_gas` |
| felt_compare | `bounded_int_trim_max`, `enable_ap_tracking`, `upcast` | `array_append`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `redeposit_gas`, `type Array`, `type result`, `unbox`, `withdraw_gas` |
| felt_div | none | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `withdraw_gas` |
| forward_snapshots | none | `array_append`, `array_len`, `array_new`, `box_forward_snapshot`, `enum_init`, `into_box`, `match_nullable`, `nullable_forward_snapshot`, `nullable_from_box`, `type Array`, `type Box`, `type Nullable`, `unbox` |
| gas_with_builtins | none | `get_unspent_gas`, `pedersen` |
| generics_traits | `locals` | `array_append`, `array_new`, `array_pop_front`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `type result`, `unbox`, `withdraw_gas` |
| hash_mix | none | `array_append`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `get_builtin_costs`, `hades_permutation`, `pedersen`, `redeposit_gas`, `type Array`, `type result`, `unbox`, `withdraw_gas_all` |
| insertion_sort | `enable_ap_tracking`, `locals` | `array_append`, `array_get`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `redeposit_gas`, `type Array`, `type result`, `unbox`, `withdraw_gas` |
| keccak_u256 | `bounded_int_div_rem`, `bounded_int_sub`, `bounded_int_trim_min`, `enable_ap_tracking`, `locals`, `upcast` | `array_append`, `array_len`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `keccak_syscall`, `redeposit_gas`, `type Array`, `type result`, `u128_byte_reverse`, `unbox`, `withdraw_gas` |
| loop_break | `bounded_int_trim_max`, `upcast` | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `withdraw_gas` |
| loop_sum | `bounded_int_trim_max`, `upcast` | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `withdraw_gas` |
| merkle_claim | `locals` | `array_append`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `enum_match_v2`, `gas measure`, `pedersen`, `redeposit_gas`, `type Array`, `type result`, `unbox`, `withdraw_gas` |
| multicall_calldata | `bounded_int_trim_max`, `locals`, `upcast` | `array_append`, `array_len`, `array_new`, `array_slice`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `redeposit_gas`, `type Array`, `type Box`, `type enum`, `type result`, `unbox`, `withdraw_gas` |
| mutual_recursion | `bounded_int_sub`, `bounded_int_trim_max`, `bounded_int_trim_min`, `enable_ap_tracking`, `upcast` | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `withdraw_gas` |
| nested_arrays | `bounded_int_trim_max`, `enable_ap_tracking`, `upcast` | `array_append`, `array_get`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `type Box`, `unbox`, `withdraw_gas` |
| nullable_box | `enable_ap_tracking` | `array_append`, `array_new`, `array_snapshot_pop_front`, `const_as_box`, `enum_init`, `gas measure`, `match_nullable`, `null`, `nullable_from_box`, `redeposit_gas`, `type Array`, `type result`, `unbox`, `withdraw_gas` |
| option_result | `enable_ap_tracking`, `locals` | `array_append`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `redeposit_gas`, `type Array`, `type enum`, `type result`, `unbox`, `withdraw_gas` |
| panic_message | `bounded_int_add`, `bounded_int_constrain`, `bounded_int_sub`, `bounded_int_trim_max`, `bounded_int_trim_min`, `enable_ap_tracking`, `upcast` | `array_append`, `array_len`, `array_new`, `array_snapshot_pop_back`, `array_snapshot_pop_front`, `enum_from_bounded_int`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `type enum`, `type result`, `unbox`, `withdraw_gas` |
| pedersen_hash | none | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `gas measure`, `pedersen`, `redeposit_gas`, `type Array`, `withdraw_gas` |
| poseidon_hash | none | `array_append`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `get_builtin_costs`, `hades_permutation`, `redeposit_gas`, `type Array`, `type result`, `unbox`, `withdraw_gas_all` |
| qm31_ops | none | `array_append`, `array_new`, `enum_init`, `m31_add`, `m31_div`, `m31_mul`, `m31_sub`, `qm31_add`, `qm31_const`, `qm31_div`, `qm31_from_m31`, `qm31_is_zero`, `qm31_mul`, `qm31_pack`, `qm31_sub`, `qm31_unpack`, `type Array`, `type qm31` |
| range_iterator | `locals` | `array_append`, `array_new`, `drop`, `dup`, `enum_init`, `enum_match_v2`, `gas measure`, `int_range_pop_front`, `int_range_try_new`, `redeposit_gas`, `store_temp`, `type Array`, `type Struct`, `type result`, `withdraw_gas` |
| range_signed | `locals` | `array_append`, `array_new`, `drop`, `dup`, `enum_init`, `enum_match_v2`, `gas measure`, `int_range_pop_front`, `int_range_try_new`, `redeposit_gas`, `store_temp`, `type Array`, `type Struct`, `type result`, `withdraw_gas` |
| recursion_fib | `locals` | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `withdraw_gas` |
| serde_roundtrip | `enable_ap_tracking`, `locals` | `array_append`, `array_len`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `redeposit_gas`, `type Array`, `type enum`, `type result`, `unbox`, `withdraw_gas` |
| sha256_words | `bounded_int_mul`, `bounded_int_trim_max`, `downcast`, `upcast` | `array_append`, `array_len`, `array_new`, `array_snapshot_multi_pop_front`, `const_as_box`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `sha256_process_block_syscall`, `sha256_state_handle_digest`, `sha256_state_handle_init`, `type Array`, `type Sha256StateHandle`, `type result`, `u32_bitwise`, `unbox`, `withdraw_gas` |
| sha512_block | `bounded_int_add`, `bounded_int_div_rem`, `bounded_int_mul`, `bounded_int_sub`, `bounded_int_trim_min`, `downcast`, `enable_ap_tracking`, `locals`, `upcast` | `array_append`, `array_len`, `array_new`, `array_snapshot_multi_pop_front`, `array_snapshot_pop_front`, `const_as_box`, `enum_from_bounded_int`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `sha512_process_block_syscall`, `sha512_state_handle_digest`, `sha512_state_handle_init`, `type Array`, `type Sha512StateHandle`, `type enum`, `type result`, `u64_bitwise`, `unbox`, `withdraw_gas` |
| shifts_pow2 | `bounded_int_trim_max`, `upcast` | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `u64_bitwise`, `withdraw_gas` |
| sn_calls | `locals` | `array_append`, `array_len`, `array_new`, `array_snapshot_pop_front`, `call_contract_syscall`, `deploy_syscall`, `enum_init`, `enum_match_v2`, `gas measure`, `get_class_hash_at_syscall`, `library_call_syscall`, `meta_tx_v0_syscall`, `redeposit_gas`, `replace_class_syscall`, `type Array`, `type result`, `unbox`, `withdraw_gas` |
| sn_cheatcode | none | `array_append`, `array_new`, `cheatcode`, `const_as_box`, `enum_init`, `enum_match_v2`, `get_execution_info_v3_syscall`, `into_box`, `redeposit_gas`, `span_from_tuple`, `type Array`, `type Box`, `unbox` |
| sn_events | none | `array_append`, `array_new`, `emit_event_syscall`, `enum_init`, `enum_match_v2`, `redeposit_gas`, `send_message_to_l1_syscall`, `type Array` |
| sn_exec_info | none | `array_append`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `enum_match_v2`, `get_block_hash_syscall`, `get_execution_info_syscall`, `get_execution_info_v2_syscall`, `get_execution_info_v3_syscall`, `redeposit_gas`, `type Array`, `type Box`, `unbox` |
| sn_exec_info (native) | none | `array_append`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `enum_match_v2`, `get_block_hash_syscall`, `get_execution_info_syscall`, `get_execution_info_v2_syscall`, `get_execution_info_v3_syscall`, `redeposit_gas`, `type Array`, `type Box`, `type enum`, `unbox` |
| sn_secp256k1 | none | `array_append`, `array_new`, `bitwise`, `enum_init`, `redeposit_gas`, `secp256k1_add_syscall`, `secp256k1_get_point_from_x_syscall`, `secp256k1_get_xy_syscall`, `secp256k1_mul_syscall`, `secp256k1_new_syscall`, `type Array`, `type Secp256k1Point`, `type enum` |
| sn_secp256r1 | none | `array_append`, `array_new`, `bitwise`, `enum_init`, `redeposit_gas`, `secp256r1_add_syscall`, `secp256r1_get_point_from_x_syscall`, `secp256r1_get_xy_syscall`, `secp256r1_mul_syscall`, `secp256r1_new_syscall`, `type Array`, `type Secp256r1Point`, `type enum` |
| sn_storage | none | `enum_init`, `enum_match_v2`, `redeposit_gas`, `storage_address_from_base`, `storage_address_from_base_and_offset`, `storage_base_address_const`, `storage_base_address_from_felt252`, `storage_read_syscall`, `storage_write_syscall`, `type Array` |
| snapshots_bytes31 | none | `array_append`, `array_len`, `array_new`, `array_pop_front_consume`, `into_box`, `type Array`, `type enum`, `unbox` |
| span_slice | `enable_ap_tracking` | `array_append`, `array_new`, `array_slice`, `array_snapshot_pop_back`, `array_snapshot_pop_front`, `enum_init`, `gas measure`, `redeposit_gas`, `type Array`, `type result`, `unbox`, `withdraw_gas` |
| tx_nonce_hash | `bounded_int_trim_max`, `enable_ap_tracking`, `locals`, `upcast` | `array_append`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `felt252_dict_entry_finalize`, `felt252_dict_entry_get`, `felt252_dict_new`, `felt252_dict_squash`, `gas measure`, `get_builtin_costs`, `hades_permutation`, `redeposit_gas`, `type Array`, `type Felt252Dict`, `type Felt252DictEntry`, `type SquashedFelt252Dict`, `type result`, `unbox`, `withdraw_gas`, `withdraw_gas_all` |
| tx_nonce_hash (native) | `bounded_int_trim_max`, `enable_ap_tracking`, `locals`, `upcast` | `array_append`, `array_new`, `array_snapshot_pop_front`, `enum_init`, `felt252_dict_entry_finalize`, `felt252_dict_entry_get`, `felt252_dict_new`, `felt252_dict_squash`, `gas measure`, `get_builtin_costs`, `hades_permutation`, `redeposit_gas`, `type Array`, `type Felt252Dict`, `type SquashedFelt252Dict`, `type result`, `unbox`, `withdraw_gas`, `withdraw_gas_all` |
| u16_math | none | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `withdraw_gas` |
| u256_checked_math | `bounded_int_sub`, `bounded_int_trim_max`, `bounded_int_trim_min`, `upcast` | `array_append`, `array_new`, `array_pop_front`, `bitwise`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `type result`, `unbox`, `withdraw_gas` |
| u256_divmod | `enable_ap_tracking` | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `gas measure`, `redeposit_gas`, `type Array`, `withdraw_gas` |
| u256_inv_mod | `u256_guarantee_inv_mod_n`, `unwrap_non_zero` | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `type Array` |
| u8_math | none | `array_append`, `array_new`, `enum_init`, `enum_match_v2`, `type Array`, `u8_bitwise` |
| uint_narrow | none | `u16_bitwise` |
| unreachable_branch | none | `unsafe_panic` |

## Safe typed returns

[Safe typed returns](automatic-typing.md#safe-typed-returns) is the weakest
level. It proves 47 of the 100 programs, the same ones on both routes. Eight of
them have neither stronger level: bytes31_ops, debug_branch, felt_compare,
panic_message, range_iterator, range_signed, uint_narrow and
unreachable_branch. The other 53 programs have no proved semantic typing.

This level has rules for most of the libfuncs listed above. What stops the 53
programs is mostly a relation that returns cells without a range. The survey
assumes the declared types for five groups of such results. It then withdraws
one assumption at a time. A group blocks a program when the program fails without
that assumption and with all the others. Both routes have the same blockers.
The assumptions exist only in the survey, and `sierra-casm-safe` never uses them.

| Blocker | Programs | Only blocker | Reason | Needs another track |
|---|---|---|---|---|
| memory contents | 24 | 10: array_ops, enum_payloads, erc20_supply_u256, generics_traits, insertion_sort, nested_arrays, nullable_box, option_result, snapshots_bytes31, span_slice | `unbox` and dictionary reads return cells without a type. The relation must say what a box, an array or a dictionary holds. | Yes: array, box and dictionary contents |
| price table | 13 | 5: gas_with_builtins, hash_mix, merkle_claim, pedersen_hash, poseidon_hash | `withdraw_gas`, `redeposit_gas` and `get_unspent_gas` read builtin prices from the heap. The heap must hold the metered price table. | Yes: builtin and heap contract |
| builtin contract | 14 | 6: bitwise_ops, circuit_failure, circuit_inverse, circuit_modmul, circuit_shared, u8_math | `bitwise`, `uN_bitwise`, `u128_byte_reverse` and `get_circuit_output` have ranged outputs only if the builtin segment is correct. | Yes: builtin contract |
| array length | 9 | 3: forward_snapshots, multicall_calldata, serde_roundtrip | `array_len` returns an address difference, and no relation bounds it by `u32`. | Yes: array layout and allocation bound |
| squash refund | 7 | 1: dict_felt | `felt252_dict_squash` returns more gas than it receives. The refund must be bounded by the accesses that were paid for. | Yes: dictionary squash. `spec/HairyCairoSpec/Gas/Squash` has a bound, but composition does not use it |

The five assumptions together finish 37 of the 53 programs. The other 16 stop
at something else as well:

| Missing | Programs | Needs another track |
|---|---|---|
| A bound on the gas that a system call returns | 8: keccak_u256, sn_calls, sn_cheatcode, sn_events, sn_exec_info, sn_secp256k1, sn_secp256r1, sn_storage | Yes: a handler contract. The [call rule](../../spec/HairyCairoSpec/Refine/AutomaticSafeCalls.lean) types the call itself, but the relation lets the handler return any cell as the counter |
| Boxed enums, `multi_pop`, gas reserves and deferred guarantees | 5: blake_guarantees, boxed_enum_gas, boxes_spans, sha256_words, sha512_block | Yes for the boxed selector, the amount in a reserve and pointer order. Guarantees that go into a box have a deferred meaning, which the rule does not cover |
| Elliptic curve state | 2: ec_ops, ec_points | In part: an on-curve domain is missing here, and `ec_state_try_finalize_nz` also needs heap cells |
| QM31 | 1: qm31_ops | No: only a packed QM31 domain and its rules are missing |

The rules for system calls, storage bases, gas reserves and curve points changed what
stops 13 of these 16 programs. They finished none.

A path behind a missing rule is not visited, so the list for these 16 programs
can be incomplete. *No rule* names the refusals that remain with all five
assumptions. *Returned gas* is a `redeposit_gas`, call or return that needs a bounded
counter and gets the unbounded one of a system call.

| Program | Blockers | No rule |
|---|---|---|
| account_multisig | memory contents, squash refund, price table | none |
| array_ops | memory contents | none |
| bitwise_ops | builtin contract | none |
| bitwise_u256 | builtin contract, price table | none |
| blake_blocks | memory contents, builtin contract | none |
| blake_guarantees | memory contents, builtin contract | `u128_to_u32_guarantees` |
| boxed_enum_gas | price table | `enum_boxed_match`, `gas_reserve_utilize` |
| boxes_spans | memory contents | `array_snapshot_multi_pop_back` |
| byte_array | memory contents, array length | none |
| circuit_failure | builtin contract | none |
| circuit_inverse | builtin contract | none |
| circuit_modmul | builtin contract | none |
| circuit_shared | builtin contract | none |
| dict_entries | array length, squash refund | none |
| dict_entry | memory contents, squash refund | none |
| dict_felt | squash refund | none |
| ec_ops | none | `ec_state_try_finalize_nz` |
| ec_points | none | `ec_state_add` |
| enum_payloads | memory contents | none |
| erc20_allowance | memory contents, squash refund, price table | none |
| erc20_event_serde | memory contents, array length | none |
| erc20_supply_u256 | memory contents | none |
| erc20_transfer | memory contents, squash refund | none |
| forward_snapshots | array length | none |
| gas_with_builtins | price table | none |
| generics_traits | memory contents | none |
| hash_mix | price table | none |
| insertion_sort | memory contents | none |
| keccak_u256 | memory contents, array length, builtin contract, price table | returned gas |
| merkle_claim | price table | none |
| multicall_calldata | array length | none |
| nested_arrays | memory contents | none |
| nullable_box | memory contents | none |
| option_result | memory contents | none |
| pedersen_hash | price table | none |
| poseidon_hash | price table | none |
| qm31_ops | none | `qm31_const`, `unsupported parameter or return type` |
| serde_roundtrip | array length | none |
| sha256_words | memory contents, array length, builtin contract | `array_snapshot_multi_pop_front` |
| sha512_block | memory contents, array length, builtin contract | `array_snapshot_multi_pop_front` |
| shifts_pow2 | builtin contract, price table | none |
| sn_calls | none | returned gas |
| sn_cheatcode | none | returned gas |
| sn_events | none | returned gas |
| sn_exec_info | none | returned gas |
| sn_secp256k1 | none | returned gas, `enum_match_v2` |
| sn_secp256r1 | none | returned gas, `enum_match_v2` |
| sn_storage | none | returned gas, `storage_address_from_base_and_offset`, `storage_base_address_const` |
| snapshots_bytes31 | memory contents | none |
| span_slice | memory contents | none |
| tx_nonce_hash | memory contents, squash refund, price table | none |
| u256_checked_math | memory contents, builtin contract, price table | none |
| u8_math | builtin contract | none |

## Reproduce

```sh
python3 tools/semantic_needs.py survey --corpus build/targets/2.22.0/corpus --work WORK \
  --oracle rs/target/release/hc-oracle --rust rs/target/release/hc --hs HC_HS \
  --checker checker/.lake/build/bin/hc-check > after.jsonl
python3 tools/semantic_needs.py table --before before.jsonl --after after.jsonl \
  --report BASELINE/metered-coverage.json
```

The survey reads the rules of the checked-out revision. The baseline predates
`slotType`, `stepFor` and `inverseStep`, so `before.jsonl` came from the same
survey with those three lookups removed from `tools/semantic_needs.lean`.

The blockers of safe typed returns come from the same artifacts:

```sh
python3 tools/semantic_needs.py survey --safe --corpus build/targets/2.22.0/corpus --work WORK \
  --oracle rs/target/release/hc-oracle --rust rs/target/release/hc --hs HC_HS \
  --checker checker/.lake/build/bin/hc-check > safe.jsonl
python3 tools/semantic_needs.py blockers --survey safe.jsonl
```
