#!/usr/bin/env python3
"""Check the exact mathematical proof inventory against the pinned Sierra catalog.

The Lean control driver exports the actual checked rows. The catalog supplies
only names. No libfunc status, corpus hit or compiler answer implies coverage.
"""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "libfuncs/index.json"
REPORT = ROOT / "docs/spec/mathematical-operations-coverage.json"
VERSION = "cairo-lang-sierra 2.22.0"
RULES = {"hc-math/uint/v1": ("u", 44), "hc-math/sint/v1": ("i", 34),
         "hc-math/felt252/v1": ("felt252_", 9), "hc-math/literal/v1": ("", 15),
         "hc-math/bool/v1": ("bool_", 5), "hc-math/bounded/v1": ("bounded_int_", 3),
         "hc-math/bounded-arithmetic/v2": ("bounded_int_", 3),
         "hc-math/structural/v1": ("", 3), "hc-math/store/v1": ("store_temp", 1),
         "hc-math/struct/v1": ("struct_", 3), "hc-math/const-immediate/v2": ("const_as_immediate", 1),
         "hc-math/enum/v1": ("enum_", 3), "hc-math/cast/v1": ("", 2),
         "hc-math/array/v1": ("array_", 2), "hc-math/align/v1": ("branch_align", 1),
         "hc-math/jump/v1": ("jump", 1),
         "hc-math/word-witness/v1": ("u128_to_u32_guarantees", 1),
         "hc-math/ap-tracking/v1": ("", 3), "hc-math/frame/v1": ("", 2),
         "hc-math/local-store/v1": ("store_local", 1),
         "hc-math/redeposit/v1": ("redeposit_gas", 1),
         "hc-math/gas-read/v1": ("get_", 2),
         "hc-math/downcast/v1": ("downcast", 1),
         "hc-math/address/v1": ("", 4),
         "hc-math/snapshot/v1": ("snapshot_take", 1),
         "hc-math/reinterpret/v1": ("", 13),
         "hc-math/packed/v1": ("", 8),
         "hc-math/bounded-trim/v1": ("bounded_int_trim_", 2),
         "hc-math/withdraw/v1": ("withdraw_gas", 1),
         "hc-math/mul-guarantee/v1": ("u128_mul_guarantee_verify", 1),
         "hc-math/mul-witness/v1": ("u128_guarantee_mul", 1),
         "hc-math/array-read/v1": ("array_", 5),
         "hc-math/box/v1": ("", 2),
         "hc-math/array-span/v1": ("", 7),
         "hc-math/integer-interval/v1": ("", 4),
         "hc-math/bounded-division/v1": ("bounded_int_div_rem", 1),
         "hc-math/word-pair/v1": ("u256_", 2),
         "hc-math/curve-point/v1": ("ec_", 7),
         "hc-math/cell-token/v1": ("", 6),
         "hc-math/storage-key/v1": ("", 4),
         "hc-math/gas-reserve/v1": ("gas_reserve_", 2),
         "hc-math/snapshot-match/v1": ("enum_snapshot_match", 1),
         "hc-math/builtin-record/v1": ("", 7),
         "hc-math/dictionary-record/v1": ("felt252_dict_", 3),
         "hc-math/boxed-match/v1": ("enum_boxed_match", 1),
         "hc-math/curve-accumulator/v1": ("ec_state_", 3),
         "hc-math/circuit-data/v1": ("", 8),
         "hc-math/qm31-coefficients/v1": ("qm31_", 2),
         "hc-math/host-request/v1": ("", 2),
         "hc-math/wide-division/v1": ("u", 2),
         "hc-math/blake-round/v1": ("blake2s_", 4),
         "hc-math/byte-order/v1": ("u128_byte_reverse", 1),
         "hc-math/priced-withdraw/v1": ("withdraw_gas_all", 1),
         "hc-math/program-pointer/v1": ("", 4),
         "hc-math/syscall-record/v1": ("", 27),
         "hc-math/circuit-run/v1": ("", 2),
         "hc-math/curve-root/v1": ("ec_point_from_x_nz", 1),
         "hc-math/modular-inverse/v1": ("u256_guarantee_inv_mod_n", 1),
         "hc-math/dict-squash/v1": ("felt252_dict_squash", 1),
         "hc-math/host-reply/v1": ("cheatcode", 1)}
# Versions beyond the canonical one per ID. Receipt-free and receipt-bound
# evidence never share a string: Coverage.strength_at proves that a row has a
# receipt-bound version exactly when no rule covers it without the receipt.
ADDITIONAL = {
    "hc-math/enum-dispatch/v1": ["enum_match_v2"],
    "hc-math/cursor-store/v1": ["store_temp"],
    "hc-math/packet-store/v1": ["store_temp"],
    "hc-math/packet-move/v1": ["drop", "dup", "rename"],
    "hc-math/packet-struct/v1": ["struct_construct", "struct_deconstruct", "struct_snapshot_deconstruct"],
    "hc-math/packet-enum/v1": ["enum_init"],
    "hc-math/local-cells/v1": ["store_local"],
    "hc-math/short-cast/v1": ["downcast"],
    "hc-math/address-site/v1": ["contract_address_to_felt252", "class_hash_to_felt252",
                                "contract_address_try_from_felt252", "class_hash_try_from_felt252"],
    "hc-math/array-build/v1": ["array_new", "array_append"],
    "hc-math/unwrap/v1": ["unwrap_non_zero"],
}
RECEIPT_BOUND = [
    "hc-math/local-store/v1", "hc-math/redeposit/v1", "hc-math/gas-read/v1", "hc-math/cursor-store/v1",
    "hc-math/downcast/v1", "hc-math/address/v1", "hc-math/packet-store/v1", "hc-math/packet-move/v1",
    "hc-math/snapshot/v1", "hc-math/packet-struct/v1", "hc-math/packet-enum/v1",
    "hc-math/local-cells/v1", "hc-math/short-cast/v1", "hc-math/address-site/v1",
]
PACKED = {f"{domain}_{op}" for domain in ("m31", "qm31") for op in ("add", "sub", "mul", "div")}
REPRESENTATIONS = {
    "bytes31_to_felt252", "storage_address_to_felt252", "storage_address_from_base",
    "qm31_from_m31", "into_u96_guarantee", "box_forward_snapshot", "nullable_forward_snapshot",
    "nullable_from_box", "squashed_felt252_dict_entries", "sha256_state_handle_init",
    "sha256_state_handle_digest", "sha512_state_handle_init", "sha512_state_handle_digest",
}
PACKETS = ["store_temp", "drop", "dup", "rename", "struct_construct", "struct_deconstruct",
           "struct_snapshot_deconstruct", "enum_init", "snapshot_take"]
ADDRESS_IDS = {"contract_address_try_from_felt252", "class_hash_try_from_felt252",
               "contract_address_to_felt252", "class_hash_to_felt252"}
GAS_READS = {
    "get_available_gas": "One checked linear gas token and a u128 equal to its u64 counter",
    "get_unspent_gas": (
        "One checked linear gas token and a u128 equal to its counter plus the actual solved wallet. "
        "Seven zero builtin counts and reserve + 2^64 <= 2^128 are required. Runtime pricing is excluded. "
        "The gas_metadata obligation remains."
    ),
}
ARRAY_RULES = {
    "array_new": "Array<felt252> raw empty descriptor. Segment ownership requires a disjoint reservation.",
    "array_append": "One felt252 and the physical memory equation. Ownership additionally requires unwrapped placement, an exact prefix and free capacity.",
}
FRAME = {
    "alloc_local": "Positive-width opaque Uninitialized token with arbitrary future contents at a checked FP slot",
    "finalize_locals": "Dense entry prefix with a fresh AP = FP and exact two-word reservation. No store semantics.",
}
TRACKING = {"enable_ap_tracking", "disable_ap_tracking", "revoke_ap_tracking"}
CASTS = {
    "upcast": "Whole-interval inclusion among nominal machine integers, BoundedInt, bytes31 and felt252",
    "unwrap_non_zero": "A nonempty NonZero of the same scalar types or nominal core::integer::u256",
}
ENUMS = {
    "enum_init": "Both variants for ordinary two-way enums with a unit alternative, plus checked success constructors",
    "enum_match": "Both branches of unboxed two-way enum matches with a unit alternative",
    "enum_match_v2": ("Both branches of unboxed two-way v2 matches with a unit alternative. Any arm count on "
                      "opaque raw arm slots through the receipt-free dispatch family, under its own version"),
}
STRUCTS = {
    "struct_construct": "Ordinary flat member domains, exact ordered IDs and cell widths",
    "struct_deconstruct": "Ordinary flat member domains, exact ordered IDs and cell widths",
    "struct_snapshot_deconstruct": "Only copyable products with own-type snapshots for every field",
}
MACHINES = [f"{sign}{width}" for sign in ("u", "i") for width in (8, 16, 32, 64, 128)]
NONZERO_CONSTANTS = ["felt252", "BoundedInt", "bytes31", *MACHINES]
SCALAR_CONSTANTS = [*NONZERO_CONSTANTS, "ContractAddress", "ClassHash"]
CONSTANTS = {
    "scalar_rules": "hc-math/scalar-constant/v1",
    "scalar_types": SCALAR_CONSTANTS,
    "nonzero_types": NONZERO_CONSTANTS,
    "pair_rules": "hc-math/u256-constant/v1",
    "pair_types": ["core::integer::u256", "NonZero<core::integer::u256>"],
}
ARITHMETIC = {
    name: "Each operand is BoundedInt or a listed machine integer, with legal tight BoundedInt output"
    for name in ("bounded_int_add", "bounded_int_sub", "bounded_int_mul")
}
MOVES = {"store_temp", "dup", "drop", "rename"}
TRIMS = {
    "bounded_int_trim_max": "Any integer type with range [lo, hi), -2^128 <= lo < hi <= 2^128; removes hi - 1",
    "bounded_int_trim_min": "Any integer type with range [lo, hi), -2^128 <= lo < hi <= 2^128; removes lo",
}
# Operations whose catalogue entry is their own Sierra relation. The reading is
# reviewed here, per ID. HEAP_RELATIONS read the run's memory.
RELATIONS = {
    "hc-math/array-span/v1": {
        "array_slice": "Any element width n: [a + i*n, a + (i + len)*n] under the Sierra in-range condition, one range check",
        "array_snapshot_pop_back": "Any element width n: [a, b - n] and a box at b - n exactly when a != b",
        "array_snapshot_multi_pop_front": "0 < n < 2^32 cells: [a + n, b] and a box at a exactly when a + n <= b < 2^64",
        "array_snapshot_multi_pop_back": "0 < n < 2^32 cells: [a, b - n] and a box at b - n exactly when a + n <= b < 2^64",
        "span_from_tuple": "Any tuple width n: [a, a + n]",
        "tuple_from_span": "Any tuple width n: a box at a exactly when b - a = n",
        "struct_boxed_deconstruct": "Any member widths: a box at each partial sum",
    },
    "hc-math/integer-interval/v1": {
        "int_range_try_new": "Signed readings at a distance below 2^128: [x, y] when x <= y, else [y, y] on branch 1",
        "int_range_pop_front": "Nothing exactly when both ends are equal, else [x + 1, y] and x",
        "bounded_int_constrain": "Signed comparison of x >= -2^128 with the declared constant, x unchanged",
        "enum_from_bounded_int": "Selector of empty variant x < n, n <= 127",
    },
    "hc-math/bounded-division/v1": {
        "bounded_int_div_rem": "Natural quotient and remainder for x < N and 0 < y < D, all three lowerings",
    },
    "hc-math/word-pair/v1": {
        "u256_is_zero": "Branch 0 exactly for two zero limbs, else the unchanged pair",
        "u256_sqrt": "Floor square root of lo + hi * 2^128 with both limbs below 2^128",
    },
    "hc-math/curve-point/v1": {
        "ec_point_zero": "The sentinel (0, 0)",
        "ec_neg": "(x, -y)",
        "ec_neg_nz": "(x, -y)",
        "ec_point_is_zero": "Branch 0 exactly for (0, 0), assuming y = 0 only there",
        "ec_point_unwrap": "Both coordinates",
        "ec_point_try_new_nz": "The point exactly when it satisfies the curve equation",
        "ec_state_add": "Secant sum of two curve points with distinct abscissae and a sum on the curve",
    },
    "hc-math/cell-token/v1": {
        "null": "The cell zero",
        "match_nullable": "Branch 0 exactly for the cell zero, else the unchanged cell",
        "qm31_is_zero": "Branch 0 exactly for the cell zero, else the unchanged cell",
        "qm31_const": "Four reduced coefficients packed with radix 2^36",
        "coupon_buy": "A value without cells. The price is a gas obligation",
        "coupon_refund": "Consumes the value. The credit is a gas obligation",
    },
    "hc-math/storage-key/v1": {
        "storage_address_try_from_felt252": "x exactly when x < 2^251, three range checks",
        "bytes31_try_from_felt252": "x exactly when x < 2^248, three range checks",
        "storage_base_address_from_felt252": "x mod (2^251 - 256), three range checks",
        "storage_address_from_base_and_offset": "The field sum. Operand bounds come from typing",
    },
    "hc-math/gas-reserve/v1": {
        "gas_reserve_create": "Counters below 2^128: x - y and y exactly when y <= x, else x on branch 1",
        "gas_reserve_utilize": "The field sum. No claim that it stays below 2^128",
    },
    "hc-math/snapshot-match/v1": {
        "enum_snapshot_match": "The variant with the present selector and the last cells of the body, any widths, 1 to 127 variants",
    },
}
HEAP_RELATIONS = {
    "hc-math/builtin-record/v1": {
        **{name: "The record at the pointer. AND, XOR, OR only under the bitwise contract"
           for name in ("bitwise", "u8_bitwise", "u16_bitwise", "u32_bitwise", "u64_bitwise")},
        "pedersen": "The record at the pointer. No hash function is named",
        "hades_permutation": "The record at the pointer. No permutation is named",
    },
    "hc-math/dictionary-record/v1": {
        "felt252_dict_new": "Arena triple copied with its count incremented, start read from the info record",
        "felt252_dict_entry_get": "Key in the first cell, previous value from the second. No history claim",
        "felt252_dict_entry_finalize": "New value in the cell before the entry pointer. No history claim",
    },
    "hc-math/boxed-match/v1": {
        "enum_boxed_match": "The variant whose selector is stored in the box, and the address of its payload",
    },
    "hc-math/curve-accumulator/v1": {
        "ec_state_init": "A curve point that is also stored in the returned box. No claim of randomness",
        "ec_state_add_mul": "The builtin record of accumulator, point and scalar. No claim of scalar multiplication",
        "ec_state_try_finalize_nz": "Secant subtraction of the boxed point, branch 1 exactly for equal points",
    },
    "hc-math/circuit-data/v1": {
        "u96_single_limb_less_than_guarantee_verify": "The field difference of the last pair, zero included",
        "u96_limbs_less_than_guarantee_verify": "2 to 4 pairs: the shorter token for equal high limbs, else their difference",
        "u96_limbs_less_than_guarantee_verify_v2": "1 to 4 pairs: the nonzero difference of the highest unequal pair is in the "
            "RangeCheck96 cell. Strict comparison under Contract96 and bounded limbs",
        "u96_guarantee_verify": "The operand is in the RangeCheck96 cell, pointer + 1. The bound is the external contract",
        "try_into_circuit_modulus": "The four limbs exactly when their value exceeds one",
        "init_circuit_data": "Pointer arithmetic for the layout derived from the circuit type",
        "add_circuit_input": "Four cells at the pointer, branch 0 exactly at the declared end",
        "get_circuit_output": "The four cells at the offset of the gate and the modulus. No claim that the circuit was evaluated",
    },
    "hc-math/qm31-coefficients/v1": {
        "qm31_pack": "Four reduced coefficients to one cell with radix 2^36",
        "qm31_unpack": "The unique reduced coefficients of a packed cell",
    },
    "hc-math/host-request/v1": {
        "print": "A request with the array ends and no results. The host effect is open",
        "trace": "A request with the immediate flag and no results. The host effect is open",
    },
    "hc-math/wide-division/v1": {
        "u256_safe_divmod": "Exact quotient and remainder under the returned product guarantee",
        "u512_safe_divmod_by_u256": "Exact quotient and remainder under the five returned product guarantees",
    },
    "hc-math/blake-round/v1": {
        name: "The result box holds the compression of the canonical words in the state and message boxes"
        for name in ("blake2s_compress", "blake2s_compress_guarantees", "blake2s_finalize", "blake2s_finalize_guarantees")
    },
    "hc-math/byte-order/v1": {
        "u128_byte_reverse": "A function of the AND lanes of four records. Byte reversal under the bitwise contract",
    },
    "hc-math/priced-withdraw/v1": {
        "withdraw_gas_all": "Declared constant and token counts at the prices in memory: branch 0 exactly when the counter covers them",
    },
    "hc-math/program-pointer/v1": {
        "get_builtin_costs": "The word after the runner's return. The price table behind it is the runner's",
        "local_into_box": "The address of the n > 0 local cells, from the saved frame pointer. No ownership claim",
        "const_as_box": "The address of the declared constant's cells in the loaded bytecode",
        "get_circuit_descriptor": "The address of the gate table derived from the circuit type, and both gate counts",
    },
    "hc-math/syscall-record/v1": {
        name: "The request holds the caller's gas and arguments, branch 0 exactly for a zero flag, and the results "
              "are the response cells. No claim about the handler"
        for name in (
            "call_contract_syscall", "deploy_syscall", "emit_event_syscall", "get_block_hash_syscall",
            "get_class_hash_at_syscall", "get_execution_info_syscall", "get_execution_info_v2_syscall",
            "get_execution_info_v3_syscall", "keccak_syscall", "library_call_syscall", "meta_tx_v0_syscall",
            "replace_class_syscall", "secp256k1_add_syscall", "secp256k1_get_point_from_x_syscall",
            "secp256k1_get_xy_syscall", "secp256k1_mul_syscall", "secp256k1_new_syscall",
            "secp256r1_add_syscall", "secp256r1_get_point_from_x_syscall", "secp256r1_get_xy_syscall",
            "secp256r1_mul_syscall", "secp256r1_new_syscall", "send_message_to_l1_syscall",
            "sha256_process_block_syscall", "sha512_process_block_syscall", "storage_read_syscall",
            "storage_write_syscall",
        )
    },
    "hc-math/circuit-run/v1": {
        "eval_circuit": "One record per builtin batch, branch 0 exactly when the multiplication record holds the "
            "requested count. No claim that a record implies its equations",
        "circuit_failure_guarantee_verify": "The missing gate, a positive nullifier and the extra multiplication record. "
            "Strictness and the builtin contract are premises",
    },
    "hc-math/curve-root/v1": {
        "ec_point_from_x_nz": "The point with the smaller square root as ordinate, or a proof that no ordinate exists. "
            "The outcome is unique",
    },
    "hc-math/modular-inverse/v1": {
        "u256_guarantee_inv_mod_n": "The least inverse, or no inverse exists, under the eight or two returned product "
            "guarantees. The verifiers owe those products",
    },
    "hc-math/dict-squash/v1": {
        "felt252_dict_squash": "The checked squash protocol with its actual steps and stack growth. The map with every key "
            "once and its last value follows under the runner's arena and range-check conditions",
    },
    "hc-math/host-reply/v1": {
        "cheatcode": "The two reserved stack cells of one invocation. No claim about the host that fills them",
    },
}
LAYOUT_FAMILIES = {
    "bounded_int_trim_max": "hc-math/bounded-trim/v1",
    "bounded_int_trim_min": "hc-math/bounded-trim/v1",
    "withdraw_gas": "hc-math/withdraw/v1",
    "u128_mul_guarantee_verify": "hc-math/mul-guarantee/v1",
    "u128_guarantee_mul": "hc-math/mul-witness/v1",
    "array_pop_front": "hc-math/array-read/v1",
    "array_snapshot_pop_front": "hc-math/array-read/v1",
    "array_pop_front_consume": "hc-math/array-read/v1",
    "array_get": "hc-math/array-read/v1",
    "array_len": "hc-math/array-read/v1",
    "unbox": "hc-math/box/v1",
    "into_box": "hc-math/box/v1",
    **{name: rules for table in (RELATIONS, HEAP_RELATIONS) for rules, rows in table.items() for name in rows},
}
ARRAY_READS = {
    "array_pop_front": "Any element width n: branch 0 exactly when [a, b] has a != b, rest [a + n, b] and a box at a",
    "array_snapshot_pop_front": "Any element width n: branch 0 exactly when [a, b] has a != b, rest [a + n, b] and a box at a",
    "array_pop_front_consume": "Any element width n: branch 0 exactly when a != b, rest [a + n, b] and a box at a; nothing when empty",
    "array_get": "Any element width n: RC advances by one; branch 0 under the Sierra in-range condition with a box at a + i * n",
    "array_len": "The only q with q * n = b - a in the field, for elements of n > 0 cells",
}
BOXES = {
    "unbox": "Any payload width n: exactly the n memory cells at the box pointer",
    "into_box": "Any payload width n: the returned pointer addresses exactly the n input cells (address one when empty)",
}
BOUNDED = {
    "bounded_int_is_zero": "BoundedInt<L,H> intervals containing zero, with NonZero<BoundedInt<L,H>>",
    "bounded_int_wrap_non_zero": "BoundedInt<L,H> intervals excluding zero, with NonZero<BoundedInt<L,H>>",
    "bounded_int_guarantee_verify": "BoundedIntGuarantee<0,4294967295> with RangeCheck",
}
SETTLED = {"entry": "bounded_guarantees::split", "producer": "u128_to_u32_guarantees",
           "consumer": "bounded_int_guarantee_verify", "uses": 4}
BOOLEANS = {"bool_and_impl", "bool_or_impl", "bool_xor_impl", "bool_not_impl", "bool_to_felt252"}
LITERALS = {f"{sign}{width}_const" for sign in ("u", "i") for width in (8, 16, 32, 64, 128)} | {
    "class_hash_const", "contract_address_const", "storage_base_address_const", "bytes31_const", "felt252_const"}


def names(label, rows):
    if not isinstance(rows, list) or not all(isinstance(x, str) and x for x in rows):
        raise ValueError(f"malformed IDs in {label}")
    if len(rows) != len(set(rows)):
        raise ValueError(f"duplicate IDs in {label}")
    return set(rows)


def strength(rules):
    """Name the kind of evidence behind a reviewed version. Unknown versions fail."""
    if rules not in RULES and rules not in ADDITIONAL:
        raise ValueError(f"unreviewed rules version {rules}")
    return "receipt-bound" if rules in RECEIPT_BOUND else "receipt-free"


def site_rules(lean):
    """Every version that may be reported for each generic ID."""
    allowed = {}
    for group in lean["groups"]:
        for name in group["witnesses"]:
            allowed.setdefault(name, set()).add(group["rules"])
    for route in lean["strength"]["additional"]:
        for name in route["names"]:
            allowed.setdefault(name, set()).add(route["rules"])
    return {name: frozenset(rules) for name, rules in allowed.items()}


def check_strength(lean, witnesses):
    """Pin the proved receipt-bound versions and every version outside the canonical inventory."""
    data = lean.get("strength", {})
    if data.get("receipt_bound") != RECEIPT_BOUND:
        raise ValueError("receipt-bound rules versions changed")
    if data.get("additional") != [dict(rules=rules, names=ids) for rules, ids in ADDITIONAL.items()]:
        raise ValueError("additional rules versions changed")
    if ADDITIONAL.keys() & RULES.keys() or not set(RECEIPT_BOUND) <= ADDITIONAL.keys() | RULES.keys():
        raise ValueError("one version names two kinds of evidence")
    if not {name for ids in ADDITIONAL.values() for name in ids} <= witnesses:
        raise ValueError("additional version without a standalone operation")


def report(catalog, lean):
    ids = names("pinned catalog", catalog["ids"])
    families = names("V1.families", lean["families"])
    calls = names("V1.Decl.calls", lean["calls"])
    if catalog["upstream"] != VERSION or [g["rules"] for g in lean["groups"]] != list(RULES):
        raise ValueError("unreviewed Sierra or mathematical rules version")
    inventory = set()
    witnesses = set()
    counts = {}
    for group in lean["groups"]:
        rules = group["rules"]
        prefix, size = RULES[rules]
        rows = names(f"{rules} inventory", group["inventory"])
        proofs = names(f"{rules} execution witnesses", group["witnesses"])
        if inventory & rows or not all(row.startswith(prefix) for row in rows):
            raise ValueError(f"overlapping or wrong arithmetic family for {rules}")
        if rules == "hc-math/bounded-arithmetic/v2":
            if rows != set(ARITHMETIC) or group.get("machine_operands") != MACHINES:
                raise ValueError("interval arithmetic inventory or machine operands changed")
        elif "machine_operands" in group:
            raise ValueError("machine operand evidence attributed to the wrong family")
        if rules == "hc-math/const-immediate/v2":
            if rows != {"const_as_immediate"} or any(group.get(k) != v for k, v in CONSTANTS.items()):
                raise ValueError("constant inventory, type specializations or subrules changed")
        elif group.keys() & CONSTANTS.keys():
            raise ValueError("Const evidence attributed to the wrong family")
        if rules == "hc-math/structural/v1" and rows != MOVES - {"store_temp"}:
            raise ValueError("movement specialization inventory changed")
        if rules == "hc-math/cast/v1" and rows != set(CASTS):
            raise ValueError("cast specialization inventory changed")
        if rules == "hc-math/enum/v1" and rows != set(ENUMS):
            raise ValueError("enum specialization inventory changed")
        if rules == "hc-math/struct/v1" and rows != set(STRUCTS):
            raise ValueError("struct specialization inventory changed")
        if rules == "hc-math/word-witness/v1" and rows != {SETTLED["producer"]}:
            raise ValueError("raw word producer changed")
        if rules == "hc-math/array/v1" and rows != set(ARRAY_RULES):
            raise ValueError("array specialization inventory changed")
        if rules == "hc-math/gas-read/v1" and rows != set(GAS_READS):
            raise ValueError("gas observations changed")
        if rules == "hc-math/address/v1" and rows != ADDRESS_IDS:
            raise ValueError("251-bit address inventory changed")
        if rules == "hc-math/snapshot/v1":
            if rows != {"snapshot_take"} or group.get("packet_families") != PACKETS:
                raise ValueError("snapshot or composite transport signatures changed")
        if rules == "hc-math/packed/v1" and rows != PACKED:
            raise ValueError("packed arithmetic inventory changed")
        if rules == "hc-math/reinterpret/v1" and rows != REPRESENTATIONS:
            raise ValueError("nominal conversion inventory changed")
        if rules == "hc-math/bounded-trim/v1" and rows != set(TRIMS):
            raise ValueError("interval trim inventory changed")
        if rules == "hc-math/withdraw/v1" and rows != {"withdraw_gas"}:
            raise ValueError("constant gas withdrawal inventory changed")
        if rules == "hc-math/mul-guarantee/v1" and rows != {"u128_mul_guarantee_verify"}:
            raise ValueError("u128 product verifier inventory changed")
        if rules == "hc-math/mul-witness/v1" and rows != {"u128_guarantee_mul"}:
            raise ValueError("raw u128 product witness inventory changed")
        if rules == "hc-math/array-read/v1" and rows != set(ARRAY_READS):
            raise ValueError("array descriptor read inventory changed")
        if rules == "hc-math/box/v1" and rows != set(BOXES):
            raise ValueError("box inventory changed")
        readings = {**RELATIONS, **HEAP_RELATIONS}.get(rules)
        if readings is not None and rows != set(readings):
            raise ValueError(f"relational inventory changed for {rules}")
        if rules == "hc-math/downcast/v1" and rows != {"downcast"}:
            raise ValueError("unsigned downcast inventory changed")
        if rules == "hc-math/redeposit/v1" and rows != {"redeposit_gas"}:
            raise ValueError("constant gas credit inventory changed")
        if rules == "hc-math/local-store/v1" and rows != {"store_local"}:
            raise ValueError("local store inventory changed")
        if rules == "hc-math/frame/v1" and rows != set(FRAME):
            raise ValueError("local frame inventory changed")
        if rules == "hc-math/ap-tracking/v1" and rows != TRACKING:
            raise ValueError("AP tracking inventory changed")
        if rules == "hc-math/jump/v1" and rows != {"jump"}:
            raise ValueError("jump inventory changed")
        if rules == "hc-math/align/v1" and rows != {"branch_align"}:
            raise ValueError("alignment inventory changed")
        if rules == "hc-math/store/v1" and rows != {"store_temp"}:
            raise ValueError("store specialization inventory changed")
        if rules == "hc-math/bounded/v1" and rows != set(BOUNDED):
            raise ValueError("bounded specialization inventory changed")
        if rules == "hc-math/bool/v1" and rows != BOOLEANS:
            raise ValueError("Boolean inventory changed")
        if rules == "hc-math/literal/v1" and rows != LITERALS:
            raise ValueError("scalar literal inventory changed")
        if len(rows) != size or proofs != rows:
            raise ValueError(f"unexpected mathematical proof coverage for {rules}")
        counts[rules] = len(rows)
        inventory.update(rows)
        witnesses.update(proofs)
    if not set(PACKETS) <= witnesses:
        raise ValueError("missing standalone packet operation")
    check_strength(lean, witnesses)
    # The FP-relative constructions supplement the typed movement proofs.
    # One canonical rule per ID determines the count and every site label.
    cell = lean.get("single_cell", {})
    if (cell.get("rules") != "hc-math/move/v1" or names("single-cell IDs", cell.get("inventory")) != MOVES
            or names("single-cell witnesses", cell.get("witnesses")) != MOVES or not MOVES <= witnesses):
        raise ValueError("single-cell movement evidence changed")
    if len(ids) != catalog["count"] or len(ids) != 288:
        raise ValueError("catalog cardinality changed")
    if families & calls or families | calls != ids:
        raise ValueError(f"registry mismatch, unclassified {sorted(ids - families - calls)}, "
                         f"unknown {sorted((families | calls) - ids)}, overlap {sorted(families & calls)}")
    if calls != {"coupon_call", "dummy_function_call", "function_call"}:
        raise ValueError("whole-program call set changed")
    if not witnesses <= inventory <= families:
        raise ValueError("proof coverage outside the underlying inventory")
    if lean.get("settled") != SETTLED or SETTLED["producer"] not in witnesses or (
            SETTLED["consumer"] not in witnesses):
        raise ValueError("deferred producer and its four verifiers must remain separate")
    return {
        "catalog": "libfuncs/index.json",
        "upstream": VERSION,
        "rules": counts,
        "evidence_strength": {
            "receipt_bound": RECEIPT_BOUND,
            "receipt_free": [rules for rules in [*RULES, *ADDITIONAL] if strength(rules) == "receipt-free"],
            "additional_rules": ADDITIONAL,
            "scope": (
                "Receipt-bound rows rest on the complete kernel receipt of the measured program. "
                "Receipt-free rows rest on the declaration and builder context alone and claim no operand "
                "provenance. Coverage.strength_at proves that a row reports a receipt-bound version exactly "
                "when the same program without a receipt has no rule at that statement."
            ),
        },
        "unit": "distinct generic Sierra IDs with a proved standalone specialization",
        "scope": "standalone operation proofs on admitted declarations only, no whole-program verdict",
        "const_as_immediate_specializations": {
            **CONSTANTS,
            "scalar_scope": "Const<T, n> or Const<NonZero<T>, Const<T, n>> with a legal raw integer",
            "pair_scope": "Nominal u256 with two u128 Const limbs in low-high order, optionally NonZero",
        },
        "bounded_specializations": {**BOUNDED, **ARITHMETIC},
        "bounded_arithmetic_machine_operands": MACHINES,
        "single_cell_witnesses": cell,
        "structural_specializations": "Ordinary typed whole values, linear members allowed only for rename",
        "additional_packet_specializations": {
            "names": PACKETS,
            "scope": (
                "Opaque nominal layouts over supported machine scalars, unsigned NonZero, BoundedInt, "
                "Struct, Enum, Array, Box and Snapshot. Every dependency must be storable and droppable "
                "with explicit matching flags. Duplicating requires copy permission. A wrapped view "
                "requires the distinct checked Snapshot declaration. Sum constructors check the exact "
                "member, selector and leading zero fill. No payload validity, heap ownership or "
                "automatic typing follows."
            ),
            "evidence": (
                "Complete receipt, exact signed code, references and all incoming nominal sources, "
                "following transport to entry parameters, recognized typed primitive outputs or callee "
                "return signatures. Excludes back edges and unknown producers. Standalone existence "
                "uses a canonical frame. Every exit at actual references is conditional on placement."
            ),
        },
        "enum_specializations": ENUMS,
        "raw_word_specialization": "Modular four-cell family only. Canonical limbs require all four verifier obligations.",
        "cast_specializations": CASTS,
        "packed_arithmetic": {
            "names": sorted(PACKED),
            "scope": (
                "Reduced coefficients. Scalar arithmetic requires zero upper coordinates. "
                "Both division rules require a nonzero divisor of the same nominal type. "
                "One decoded instruction realizes each result, including the inverse equations."
            ),
        },
        "representation_specializations": {
            "names": sorted(REPRESENTATIONS),
            "scope": (
                "Nominal declaration and exact zero-step transport of one value. "
                "U96 requires the full unsigned 96-bit BoundedInt, squashed entries require felt252, "
                "and forwarded snapshots require a checked noncopyable payload. "
                "No ownership, allocation, hash computation or deferred settlement follows."
            ),
        },
        "array_specializations": ARRAY_RULES,
        "frame_specializations": FRAME,
        "gas_read_specializations": GAS_READS,
        "address_specializations": (
            "ContractAddress and ClassHash below 2^251. Checked field casts use FP−4 RC and "
            "FP−3 field input with failure displacement 28. All three RC cells satisfy the "
            "integer split relation, which can admit more than one witness. Projections preserve "
            "an exact typed FP−3 result or a matching raw literal. Heap references are excluded."
        ),
        "downcast_specialization": (
            "Strict unsigned narrowing across 8, 16, 32, 64 and 128 bits. Requires a checked receipt, "
            "an FP−3 input, RC at FP−4 or AP−3, and a failure displacement of 17. All incoming "
            "paths must resolve the two operands through supported nominal producers. Both arms, "
            "exact RC word and real signed code are checked."
        ),
        "layout_families": {
            "names": LAYOUT_FAMILIES,
            "scope": (
                "Receipt-free. The meaning is proved once over every input reference list and relative "
                "target (Impl.direct_sound). Per site only the nominal declaration, an arithmetic side "
                "condition and agreement with the real registry are evaluated. Exact rules have a "
                "deterministic outcome on the whole admitted domain; raw rules (the u128 product witness "
                "and into_box) leave hint-chosen cells open. Every rule has a total executable evaluator "
                "and a law. Heap-reading rules (box) hold in the run's own write-once memory. No operand "
                "provenance, ownership, deferred or external settlement, or claim about cells outside the "
                "Sierra outputs. A covered row does not claim that a CASM execution exists at its own "
                "layout. Each generic ID has at least one standalone execution, at a layout its own declaration admits."
            ),
        },
        "trim_specializations": TRIMS,
        "array_read_specializations": ARRAY_READS,
        "box_specializations": BOXES,
        "relational_specializations": {
            "names": RELATIONS,
            "scope": (
                "The mathematical reading is the operation's own deterministic Sierra relation on explicit "
                "operands (Direct.Relation). The domain is every admitted input with an outcome, so the "
                "evaluator cannot shrink it. Operand ranges are hypotheses that typing has to supply."
            ),
        },
        "heap_relational_specializations": {
            "names": HEAP_RELATIONS,
            "scope": (
                "Equations between operands, results and cells of the run's own memory (HeapRelation). "
                "What an external segment owes in those cells is a premise and never discharged here. "
                "The checker still reports its indexed obligations, such as external_air, external_dictionary, "
                "external_arena, external_random and gas_metadata, at the same statements. The program-pointer rows "
                "hold for runs through the called return and the constants in the loaded bytecode (Compiled.Realizes). "
                "The dictionary squash has a run-dependent step count and stack growth (Compiled.Dynamic)."
            ),
        },
        "withdraw_specialization": (
            "Constant metadata charge k < 2^128 with no builtin token counts. Success exactly when "
            "k <= g for a counter g < 2^128, leaving g - k. Priced withdrawals, withdraw_gas_all and "
            "the gas_metadata obligation are excluded."
        ),
        "mul_guarantee_specialization": (
            "Ordinary verifier only. Exactly the guarantees with a, b, hi, lo < 2^128 and "
            "a * b = hi * 2^128 + lo."
        ),
        "mul_witness_specialization": (
            "Raw producer only: operands below 2^128 and the exact output shape, with the guarantee "
            "carrying both operands and the two returned limb cells. The limbs are hint-supplied. "
            "No product, settlement or uniqueness follows without the verifier."
        ),
        "redeposit_specialization": (
            "Exact solved constant transfer on a direct gas cell with zero builtin counts and a complete "
            "receipt. Its function preserves one nominal gas variable through every branch and return. "
            "Calls use the callee signature. The caller must establish input plus credit below 2^64. "
            "Runtime-priced refunds are excluded. The gas_metadata obligation remains."
        ),
        "local_store_specialization": (
            "One AP-relative cell or a full multi-cell unbox through an FP-relative pointer. "
            "Both require an ordinary typed payload, exact allocation, single-entry source suffix, "
            "path-sensitive token accounting and a complete receipt. Heap placement and ownership are separate."
        ),
        "ap_tracking_specialization": "Zero-step empty fallthrough with an unknown AP marker only for revocation. Reference liveness is separate.",
        "jump_specialization": "Exact signed relative edge to a certified statement outside the jump instruction",
        "struct_specializations": STRUCTS,
        "store_specialization": (
            "store_temp<T> for the checked ordinary domain, physical PanicResult<(felt252,)> with opaque "
            "error pointers, and nine one-cell linear builtin cursors with a complete receipt, exact "
            "operand, nominal entry provenance and single following use. Cursor validity is an input premise."
        ),
        "deferred_compositions_outside_standalone_count": [lean["settled"]],
        "totals": {
            "pinned": len(ids),
            "local_families": len(families),
            "whole_program_calls": len(calls),
            "exact_sierra_and_conditional_casm": len(inventory),
            "also_constructive_local_execution": len(witnesses),
            "without_this_mathematical_bridge": len(ids - inventory),
        },
        "disjoint_groups": {
            "bridge_and_local_witness": sorted(witnesses),
            "bridge_without_local_witness": sorted(inventory - witnesses),
            "uncovered_local_families": sorted(families - inventory),
            "uncovered_whole_program_calls": sorted(calls),
        },
    }


def check_snapshot(data, snapshot):
    if json.dumps(data, indent=2) + "\n" != snapshot:
        raise ValueError(f"coverage differs from {REPORT.relative_to(ROOT)}, review --print before updating")


def negative_controls(catalog, lean, snapshot):
    # Retain cardinalities wherever possible so a count-only check cannot pass.
    for kind in ("packed_lost", "packed_alias", "representation_lost", "representation_alias", "packet_swapped", "packet_omitted", "packet_added", "snapshot_alias",
                 "snapshot_lost", "snapshot_stale", "snapshot_duplicate", "read_alias", "read_lost", "read_duplicate", "read_stale",
                 "address_alias", "address_lost", "address_stale", "address_duplicate",
                 "downcast_alias", "downcast_lost", "downcast_stale", "downcast_duplicate",
                 "trim_alias", "trim_lost", "trim_stale", "trim_duplicate",
                 "withdraw_alias", "withdraw_lost", "withdraw_stale", "withdraw_all",
                 "product_alias", "product_lost", "product_stale", "product_producer",
                 "producer_lost", "producer_stale", "producer_verifier",
                 "array_read_alias", "array_read_lost", "array_read_stale", "array_read_append",
                 "box_alias", "box_lost", "box_stale", "box_constant",
                 *(f"relation_{fault}_{i}" for fault in ("lost", "alias", "stale", "extra")
                   for i in range(len(RELATIONS) + len(HEAP_RELATIONS))), "relation_reordered",
                 "refund_alias", "refund_lost", "refund_stale", "refund_duplicate",
                 "local_alias", "local_lost", "local_stale", "local_duplicate",
                 "array_alias", "array_lost", "array_stale", "array_duplicate",
                 "frame_alias", "frame_lost", "frame_stale", "frame_duplicate",
                 "raw_alias", "raw_version", "raw_lost",
                 "tracking_alias", "tracking_lost", "tracking_stale", "tracking_duplicate",
                 "cast_alias", "cast_lost", "cast_stale", "cast_duplicate",
                 "jump_alias", "jump_version", "jump_lost",
                 "align_alias", "align_lost", "align_version",
                 "unclassified", "renamed", "false_witness", "overstated", "duplicate", "lost_witness",
                 "signed_lost", "signed_duplicate", "signed_renamed", "swapped", "stale", "dropped_family",
                 "field_lost", "field_alias", "field_version", "zero_alias", "immediate_lost",
                 "immediate_alias", "immediate_duplicate", "literal_missing", "literal_alias",
                 "boolean_missing", "boolean_alias", "boolean_stale", "bounded_alias", "bounded_missing",
                 "move_missing", "move_alias", "move_stale", "single_cell_lost", "single_cell_extra", "single_cell_stale",
                 "arithmetic_alias", "arithmetic_missing", "arithmetic_stale", "arithmetic_swap",
                 "machine_missing", "machine_alias", "machine_wrong_family", "machine_extra",
                 "scalar_missing", "scalar_alias", "scalar_extra", "scalar_nested", "scalar_stale",
                 "scalar_wrong_family", "scalar_duplicate", "scalar_version",
                 "pair_missing", "pair_duplicate", "pair_extra", "pair_alias", "pair_wrong_family",
                 "pair_version", "pair_stale", "pair_double_count",
                 "enum_alias", "enum_lost", "enum_stale",
                 "struct_alias", "struct_lost", "struct_stale",
                 "store_alias", "store_lost", "store_stale",
                 "bounded_stale", "deferred_claim", "fewer_verifiers", "wrong_verifier", "wrong_producer",
                 "strength_missing", "strength_promoted", "strength_demoted", "route_lost", "route_shared", "route_alias",
                 "site_demoted", "site_shared", "site_alias"):
        altered = deepcopy(lean)
        index = deepcopy(catalog)
        (unsigned, signed, field, literal, boolean, bounded, arithmetic,
         movement, store, struct, scalar, enum, cast, array, align, jump, raw, tracking, frame, local, refund, reads, downcast, address, view, representation, packed,
         trim, withdraw, product, producer, array_read, box, *relational) = altered["groups"]
        if kind == "packed_lost":
            packed["witnesses"].remove("qm31_div")
        elif kind == "packed_alias":
            for key in ("inventory", "witnesses"):
                packed[key][0] = "qm31_is_zero"
        elif kind == "representation_lost":
            representation["witnesses"].pop()
        elif kind == "representation_alias":
            for key in ("inventory", "witnesses"):
                representation[key][0] = "storage_address_try_from_felt252"
        elif kind == "packet_swapped":
            view["packet_families"][3] = "reinterpret_cast"
        elif kind == "packet_omitted":
            view["packet_families"].remove("struct_snapshot_deconstruct")
        elif kind == "packet_added":
            view["packet_families"].append("array_get")
        elif kind == "snapshot_alias":
            for key in ("inventory", "witnesses"):
                view[key][0] = "snapshot_take_alt"
        elif kind == "snapshot_lost":
            view["witnesses"] = []
        elif kind == "snapshot_stale":
            view["rules"] = "hc-math/snapshot/v0"
        elif kind == "snapshot_duplicate":
            view["witnesses"].append("snapshot_take")
        elif kind == "read_alias":
            for key in ("inventory", "witnesses"):
                reads[key][1] = "get_builtin_costs"
        elif kind == "read_lost":
            reads["witnesses"].pop()
        elif kind == "read_duplicate":
            for key in ("inventory", "witnesses"):
                reads[key][1] = reads[key][0]
        elif kind == "read_stale":
            reads["rules"] = "hc-math/gas-read/v0"
        elif kind == "address_alias":
            for key in ("inventory", "witnesses"):
                address[key][0] = "storage_address_try_from_felt252"
        elif kind == "address_lost":
            address["witnesses"].remove("class_hash_try_from_felt252")
        elif kind == "address_stale":
            address["rules"] = "hc-math/address/v0"
        elif kind == "address_duplicate":
            for key in ("inventory", "witnesses"):
                address[key][1] = address[key][0]
        elif kind == "downcast_alias":
            downcast["inventory"] = downcast["witnesses"] = ["downcast_extra"]
        elif kind == "downcast_lost":
            downcast["witnesses"] = []
        elif kind == "downcast_stale":
            downcast["rules"] = "hc-math/downcast/v0"
        elif kind == "downcast_duplicate":
            for key in ("inventory", "witnesses"):
                downcast[key].append("downcast")
        elif kind == "trim_alias":
            for key in ("inventory", "witnesses"):
                trim[key][0] = "bounded_int_constrain"
        elif kind == "trim_lost":
            trim["witnesses"].remove("bounded_int_trim_min")
        elif kind == "trim_stale":
            trim["rules"] = "hc-math/bounded-trim/v0"
        elif kind == "trim_duplicate":
            for key in ("inventory", "witnesses"):
                trim[key][1] = trim[key][0]
        elif kind == "withdraw_alias":
            withdraw["inventory"] = withdraw["witnesses"] = ["withdraw_gas_extra"]
        elif kind == "withdraw_lost":
            withdraw["witnesses"] = []
        elif kind == "withdraw_stale":
            withdraw["rules"] = "hc-math/withdraw/v0"
        elif kind == "withdraw_all":
            for key in ("inventory", "witnesses"):
                withdraw[key].append("withdraw_gas_all")
        elif kind == "product_alias":
            product["inventory"] = product["witnesses"] = ["u128_mul_guarantee_verify_extra"]
        elif kind == "product_lost":
            product["witnesses"] = []
        elif kind == "product_stale":
            product["rules"] = "hc-math/mul-guarantee/v0"
        elif kind == "product_producer":
            for key in ("inventory", "witnesses"):
                product[key].append("u128_guarantee_mul")
        elif kind == "producer_lost":
            producer["witnesses"] = []
        elif kind == "producer_stale":
            producer["rules"] = "hc-math/mul-witness/v0"
        elif kind == "producer_verifier":
            for key in ("inventory", "witnesses"):
                producer[key].append("u128_mul_guarantee_verify")
        elif kind == "array_read_alias":
            for key in ("inventory", "witnesses"):
                array_read[key][0] = "array_pop_back"
        elif kind == "array_read_lost":
            array_read["witnesses"].remove("array_get")
        elif kind == "array_read_stale":
            array_read["rules"] = "hc-math/array-read/v0"
        elif kind == "array_read_append":
            for key in ("inventory", "witnesses"):
                array_read[key].append("array_append")
        elif kind.startswith("relation_"):
            _, fault, *place = kind.split("_")
            row = relational[int(place[0])] if place else None
            if fault == "lost":
                row["witnesses"].pop()
            elif fault == "stale":
                row["rules"] = row["rules"].removesuffix("v1") + "v0"
            elif fault == "alias":
                # A catalogued ID that no rule covers keeps every cardinality.
                for key in ("inventory", "witnesses"):
                    row[key][0] = "unsafe_panic"
            elif fault == "extra":
                for key in ("inventory", "witnesses"):
                    row[key].append("unsafe_panic")
            else:
                # Two families exchange one witnessed operation each.
                for key in ("inventory", "witnesses"):
                    relational[0][key][0], relational[1][key][0] = relational[1][key][0], relational[0][key][0]
        elif kind == "box_alias":
            for key in ("inventory", "witnesses"):
                box[key][0] = "box_forward_snapshot"
        elif kind == "box_lost":
            box["witnesses"].remove("into_box")
        elif kind == "box_stale":
            box["rules"] = "hc-math/box/v0"
        elif kind == "box_constant":
            for key in ("inventory", "witnesses"):
                box[key].append("const_as_box")
        elif kind == "refund_alias":
            refund["inventory"] = refund["witnesses"] = ["redeposit_gas_extra"]
        elif kind == "refund_lost":
            refund["witnesses"] = []
        elif kind == "refund_stale":
            refund["rules"] = "hc-math/redeposit/v0"
        elif kind == "refund_duplicate":
            for key in ("inventory", "witnesses"):
                refund[key].append("redeposit_gas")
        elif kind == "local_alias":
            local["inventory"] = local["witnesses"] = ["store_local_extra"]
        elif kind == "local_lost":
            local["witnesses"] = []
        elif kind == "local_stale":
            local["rules"] = "hc-math/local-store/v0"
        elif kind == "local_duplicate":
            for key in ("inventory", "witnesses"):
                local[key].append("store_local")
        elif kind == "array_alias":
            for key in ("inventory", "witnesses"):
                array[key][0] = "array_len"
        elif kind == "array_lost":
            array["witnesses"].remove("array_append")
        elif kind == "array_stale":
            array["rules"] = "hc-math/array/v0"
        elif kind == "array_duplicate":
            for key in ("inventory", "witnesses"):
                array[key][0] = array[key][1]
        elif kind == "frame_alias":
            for key in ("inventory", "witnesses"):
                frame[key][0] = "store_local"
        elif kind == "frame_lost":
            frame["witnesses"].remove("finalize_locals")
        elif kind == "frame_stale":
            frame["rules"] = "hc-math/frame/v0"
        elif kind == "frame_duplicate":
            for key in ("inventory", "witnesses"):
                frame[key][0] = frame[key][1]
        elif kind == "raw_alias":
            raw["inventory"] = raw["witnesses"] = ["u128_to_u32_guarantees_extra"]
        elif kind == "raw_lost":
            raw["witnesses"] = []
        elif kind == "raw_version":
            raw["rules"] = "hc-math/word-witness/v0"
        elif kind == "tracking_alias":
            for key in ("inventory", "witnesses"):
                tracking[key][0] = "resume_ap_tracking"
        elif kind == "tracking_lost":
            tracking["witnesses"].remove("revoke_ap_tracking")
        elif kind == "tracking_stale":
            tracking["rules"] = "hc-math/ap-tracking/v0"
        elif kind == "tracking_duplicate":
            for key in ("inventory", "witnesses"):
                tracking[key][0] = tracking[key][1]
        elif kind == "cast_alias":
            for key in ("inventory", "witnesses"):
                cast[key][cast[key].index("upcast")] = "downcast"
        elif kind == "cast_lost":
            cast["witnesses"].remove("unwrap_non_zero")
        elif kind == "cast_stale":
            cast["rules"] = "hc-math/cast/v0"
        elif kind == "cast_duplicate":
            cast["inventory"] = ["upcast", "upcast"]
        elif kind == "jump_alias":
            jump["inventory"] = jump["witnesses"] = ["jump_rel"]
        elif kind == "jump_lost":
            jump["witnesses"] = []
        elif kind == "jump_version":
            jump["rules"] = "hc-math/jump/v0"
        elif kind == "align_alias":
            align["inventory"] = align["witnesses"] = ["branch_align_extra"]
        elif kind == "align_lost":
            align["witnesses"] = []
        elif kind == "align_version":
            align["rules"] = "hc-math/align/v0"
        elif kind == "enum_lost":
            enum["witnesses"].remove("enum_match_v2")
        elif kind == "enum_alias":
            for key in ("inventory", "witnesses"):
                enum[key][enum[key].index("enum_match")] = "enum_snapshot_match"
        elif kind == "enum_stale":
            enum["rules"] = "hc-math/enum/v0"
        elif kind == "scalar_version":
            scalar["scalar_rules"] = "hc-math/scalar-constant/v0"
        elif kind == "pair_missing":
            scalar["pair_types"].pop()
        elif kind == "pair_duplicate":
            scalar["pair_types"][1] = scalar["pair_types"][0]
        elif kind == "pair_extra":
            scalar["pair_types"].append("core::integer::u512")
        elif kind == "pair_alias":
            scalar["pair_types"][0] = "Struct"
        elif kind == "pair_wrong_family":
            literal["pair_types"] = scalar["pair_types"]
        elif kind == "pair_version":
            scalar["pair_rules"] = scalar["scalar_rules"]
        elif kind == "pair_stale":
            scalar["rules"] = scalar["scalar_rules"]
        elif kind == "pair_double_count":
            altered["groups"].append(deepcopy(scalar))
        elif kind == "scalar_missing":
            scalar["witnesses"].remove("const_as_immediate")
        elif kind == "scalar_alias":
            for key in ("inventory", "witnesses"):
                scalar[key][0] = "const_as_box"
        elif kind == "scalar_extra":
            scalar["scalar_types"].append("Struct")
        elif kind == "scalar_nested":
            scalar["nonzero_types"].append("ContractAddress")
        elif kind == "scalar_stale":
            scalar["rules"] = "hc-math/scalar-constant/v0"
        elif kind == "scalar_wrong_family":
            literal["nonzero_types"] = scalar["nonzero_types"]
        elif kind == "scalar_duplicate":
            scalar["scalar_types"][2] = scalar["scalar_types"][1]
        elif kind == "struct_lost":
            struct["witnesses"].remove("struct_deconstruct")
        elif kind == "struct_alias":
            for key in ("inventory", "witnesses"):
                struct[key].remove("struct_snapshot_deconstruct")
                struct[key].append("struct_boxed_deconstruct")
        elif kind == "struct_stale":
            struct["rules"] = "hc-math/struct/v0"
        elif kind == "store_lost":
            store["witnesses"].remove("store_temp")
        elif kind == "store_alias":
            for key in ("inventory", "witnesses"):
                store[key] = ["store_local"]
        elif kind == "store_stale":
            store["rules"] = "hc-math/store/v0"
        elif kind == "machine_missing":
            arithmetic["machine_operands"].remove("u128")
        elif kind == "machine_alias":
            arithmetic["machine_operands"][3] = "i64"
        elif kind == "machine_wrong_family":
            bounded["machine_operands"] = arithmetic["machine_operands"]
        elif kind == "machine_extra":
            arithmetic["machine_operands"].append("bytes31")
        elif kind == "arithmetic_missing":
            arithmetic["witnesses"].remove("bounded_int_sub")
        elif kind == "arithmetic_alias":
            for key in ("inventory", "witnesses"):
                rows = arithmetic[key]
                rows[rows.index("bounded_int_mul")] = "bounded_int_div_rem"
        elif kind == "arithmetic_stale":
            arithmetic["rules"] = "hc-math/bounded-arithmetic/v1"
        elif kind == "arithmetic_swap":
            for key in ("inventory", "witnesses"):
                arithmetic[key][0], bounded[key][0] = bounded[key][0], arithmetic[key][0]
        elif kind == "move_missing":
            movement["witnesses"].remove("drop")
        elif kind == "single_cell_lost":
            altered["single_cell"]["witnesses"].remove("store_temp")
        elif kind == "single_cell_extra":
            altered["single_cell"]["inventory"].append("snapshot_take")
        elif kind == "single_cell_stale":
            altered["single_cell"]["rules"] = "hc-math/move/v0"
        elif kind == "move_alias":
            for key in ("inventory", "witnesses"):
                rows = movement[key]
                rows[rows.index("dup")] = "snapshot_take"
        elif kind == "move_stale":
            movement["rules"] = "hc-math/move/v1"
        elif kind == "bounded_missing":
            bounded["witnesses"].remove("bounded_int_is_zero")
        elif kind == "bounded_alias":
            for key in ("inventory", "witnesses"):
                rows = bounded[key]
                rows[rows.index("bounded_int_wrap_non_zero")] = "bounded_int_constrain"
        elif kind == "bounded_stale":
            bounded["rules"] = "hc-math/bounded/v0"
        elif kind == "deferred_claim":
            for key in ("inventory", "witnesses"):
                bounded[key].append("u128_to_u32_guarantees")
        elif kind == "fewer_verifiers":
            altered["settled"]["uses"] = 3
        elif kind == "wrong_verifier":
            altered["settled"]["consumer"] = "bounded_int_is_zero"
        elif kind == "wrong_producer":
            altered["settled"]["producer"] = "u128_mul_guarantee"
        elif kind == "boolean_missing":
            boolean["witnesses"].remove("bool_xor_impl")
        elif kind == "boolean_alias":
            for key in ("inventory", "witnesses"):
                rows = boolean[key]
                rows[rows.index("bool_to_felt252")] = "bool_to_u8"
        elif kind == "boolean_stale":
            boolean["rules"] = "hc-math/bool/v0"
        elif kind == "literal_missing":
            literal["witnesses"].remove("u64_const")
        elif kind == "literal_alias":
            for key in ("inventory", "witnesses"):
                rows = literal[key]
                rows[rows.index("i128_const")] = "qm31_const"
        elif kind == "unclassified":
            altered["families"].remove("qm31_const")
        elif kind == "renamed":
            # Simulate a simultaneous change of an uncovered ID in both tables.
            for rows in (index["ids"], altered["families"]):
                rows[rows.index("qm31_const")] = "renamed_uncovered"
        elif kind == "false_witness":
            unsigned["witnesses"][0] = "felt252_const"
        elif kind == "lost_witness":
            unsigned["witnesses"].remove("u8_sqrt")
        elif kind == "overstated":
            rows = unsigned["inventory"]
            rows[rows.index("u8_sqrt")] = "felt252_const"
        elif kind == "duplicate":
            unsigned["inventory"].append("u8_eq")
        elif kind == "signed_lost":
            signed["witnesses"].remove("i128_diff")
        elif kind == "signed_duplicate":
            signed["witnesses"].append("i8_eq")
        elif kind == "signed_renamed":
            for key in ("inventory", "witnesses"):
                rows = signed[key]
                rows[rows.index("i8_diff")] = "i8_const"
        elif kind == "field_lost":
            field["witnesses"].remove("felt252_div")
        elif kind == "field_alias":
            for key in ("inventory", "witnesses"):
                rows = field[key]
                rows[rows.index("felt252_add")] = "felt252_add_const"
        elif kind == "zero_alias":
            for key in ("inventory", "witnesses"):
                rows = field[key]
                rows[rows.index("felt252_is_zero")] = "felt252_const"
        elif kind == "immediate_lost":
            field["witnesses"].remove("felt252_mul_const")
        elif kind == "immediate_alias":
            for key in ("inventory", "witnesses"):
                rows = field[key]
                rows[rows.index("felt252_div_const")] = "felt252_const"
        elif kind == "immediate_duplicate":
            rows = field["witnesses"]
            rows[rows.index("felt252_sub_const")] = "felt252_add_const"
        elif kind == "field_version":
            field["rules"] = "hc-math/felt252/v0"
        elif kind == "swapped":
            for key in ("inventory", "witnesses"):
                unsigned[key][0], signed[key][0] = signed[key][0], unsigned[key][0]
        elif kind == "stale":
            signed["rules"] = "hc-math/sint/v0"
        elif kind == "dropped_family":
            altered["groups"].pop()
        elif kind == "strength_missing":
            del altered["strength"]
        elif kind == "strength_promoted":
            # A receipt-free family listed as receipt-bound.
            altered["strength"]["receipt_bound"].append("hc-math/enum-dispatch/v1")
        elif kind == "strength_demoted":
            altered["strength"]["receipt_bound"].remove("hc-math/packet-enum/v1")
        elif kind == "route_lost":
            altered["strength"]["additional"].pop()
        elif kind == "route_shared":
            # The former shared string for dispatch, typed matches and packets.
            altered["strength"]["additional"][0]["rules"] = "hc-math/enum/v1"
        elif kind == "route_alias":
            altered["strength"]["additional"][0]["names"] = ["enum_match"]
        elif kind == "site_demoted":
            altered["strength"]["receipt_bound"].remove("hc-math/short-cast/v1")
        elif kind == "site_shared":
            # A layout rule at a site must not borrow the exact rule's version.
            next(r for r in altered["strength"]["additional"]
                 if r["rules"] == "hc-math/local-cells/v1")["rules"] = "hc-math/local-store/v1"
        elif kind == "site_alias":
            next(r for r in altered["strength"]["additional"]
                 if r["rules"] == "hc-math/array-build/v1")["names"] = ["array_new", "array_get"]
        try:
            check_snapshot(report(index, altered), snapshot)
        except ValueError:
            continue
        raise ValueError(f"coverage control survived {kind}")


def lean_inventory():
    """Read the actual theorem inventory, including the constructed witness for each name."""
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../tools/check_math.lean", "--inventory"],
        cwd=ROOT / "checker", text=True, stdout=subprocess.PIPE, timeout=90, check=True,
    )
    return json.loads(result.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", action="store_true", help="emit proposed JSON for review")
    args = parser.parse_args()
    catalog = json.loads(CATALOG.read_text())
    lean = lean_inventory()
    data = report(catalog, lean)
    if args.print:
        print(json.dumps(data, indent=2))
        return
    snapshot = REPORT.read_text()
    check_snapshot(data, snapshot)
    negative_controls(catalog, lean, snapshot)
    totals = data["totals"]
    versions = ", ".join(f"{n} {version}" for version, n in data["rules"].items())
    print(f"{VERSION} ({versions}) checked {totals['exact_sierra_and_conditional_casm']}/{totals['pinned']} IDs, "
          f"{totals['also_constructive_local_execution']} with standalone CASM witnesses, "
          f"{totals['without_this_mathematical_bridge']} without this bridge.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        detail = " ".join(str(error).split())
        raise SystemExit(f"[OBL-LF-REFINE] tools/check_math_coverage.py: {detail}") from None
