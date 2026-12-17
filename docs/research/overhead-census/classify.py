"""Attribute every executed CASM step of an `hc-census` profile to an overhead class.

Usage: python3 -I classify.py <raw-dir> <raw-no-auto-gas-dir> <cairo0.json> <out census.json>

`<raw-dir>` holds one `<program>.json` per program, as printed by
`rs/target/release/hc-census <program.cairo>` (cairo-lang 2.19.6); `<raw-no-auto-gas-dir>` the
same with `--no-auto-gas` (the off-chain `#[executable]` configuration). The rules are the table in
`docs/research/overhead-census.md` section 3; each rule is a pure function of the Sierra statement
(generic libfunc, concrete libfunc debug name, enclosing function) and the CASM instruction text,
so anyone can re-run them over the raw profiles and get the same numbers.
"""

from __future__ import annotations

import json
import pathlib
import re
import sys
from collections import Counter, defaultdict

CLASSES = [
    "gas",            # withdraw_gas / redeposit / cost-table reads, GasBuiltin threading
    "range_check",    # integer overflow/underflow checks, trim checks, RangeCheck threading (non-gas)
    "panic",          # PanicResult tags, padding, matches, panic data construction
    "copies_align",   # store_temp/rename/dup/store_local pure copies + constants, ap alignment
    "frame",          # call / ret (including loops lowered to recursion)
    "u256_limbs",     # arithmetic and control inside corelib u256/u512 routines and limb libfuncs
    "array_box",      # array/span/box/snapshot protocol: array_new, pop_front tests, fat pointers
    "bounds_check",   # array_get / array_slice index-vs-length checks
    "enum_encoding",  # enum tags (non-panic), enum_match dispatch on user/Option enums
    "bounded_int",    # felt252 <-> bounded int conversions: downcast, try_from_felt252, constrain
    "useful",         # felt arithmetic, the one arithmetic step of each integer op, branches,
                      # builtin calls, array writes/reads, dict operations
]

GAS_LIBFUNCS = {"withdraw_gas", "withdraw_gas_all", "redeposit_gas", "get_builtin_costs",
                "get_available_gas", "get_unspent_gas", "refund_gas"}
INT_ARITH = re.compile(r"^(u8|u16|u32|u64|u128|i8|i16|i32|i64|i128)_(overflowing_add|overflowing_sub|"
                       r"diff|safe_divmod|wide_mul|sqrt|guarantee_mul|lt|le)$|^bounded_int_(add|sub|mul|div_rem)$")
TRIM = re.compile(r"^bounded_int_trim_(min|max)$")
CONVERSION = re.compile(r"^(downcast|bounded_int_constrain|bounded_int_wrap_non_zero|"
                        r"(u8|u16|u32|u64|u128|i8|i16|i32|i64|i128)_try_from_felt252|u128s_from_felt252|"
                        r"felt252_div)$")
U256_LIBFUNC = re.compile(r"^(u128_mul_guarantee_verify|u512_safe_divmod_by_u256|u256_safe_divmod|"
                          r"u256_sqrt|u256_guarantee_inv_mod_n|u256_is_zero|u128_guarantee_mul|"
                          r"u128_byte_reverse)$")
U256_FUNCTION = re.compile(r"^core::(integer::(u256|u512|U256|U512)|math::u256)")
ARRAY_LIBFUNC = re.compile(r"^(array_new|array_snapshot_pop_front|array_snapshot_pop_back|"
                           r"array_pop_front|array_pop_front_consume|array_snapshot_multi_pop_front|"
                           r"array_snapshot_multi_pop_back|array_len|span_from_tuple|tuple_from_span|"
                           r"into_box|unbox|box_forward_snapshot|local_into_box)$")
BOUNDS_LIBFUNC = re.compile(r"^(array_get|array_slice)$")
COPY_GENERICS = {"store_temp", "store_local", "rename", "dup", "drop", "snapshot_take",
                 "struct_construct", "struct_deconstruct", "struct_snapshot_deconstruct"}
ALIGN_GENERICS = {"branch_align", "finalize_locals", "alloc_local", "disable_ap_tracking",
                  "enable_ap_tracking"}
ENUM_GENERICS = {"enum_init", "enum_match", "enum_snapshot_match", "enum_from_bounded_int"}
# Libfuncs whose `[[base] + k]` instructions are range-check builtin cells (others are not).
RC_USERS = re.compile(r"^(withdraw_gas|withdraw_gas_all|(u8|u16|u32|u64|u128|i8|i16|i32|i64|i128)_"
                      r"(overflowing_add|overflowing_sub|diff|safe_divmod|wide_mul|sqrt|lt|le|"
                      r"try_from_felt252)|downcast|array_get|array_slice|u128_mul_guarantee_verify|"
                      r"u512_safe_divmod_by_u256|u256_safe_divmod|u256_sqrt|u256_guarantee_inv_mod_n|"
                      r"u128s_from_felt252|bounded_int_constrain|bounded_int_div_rem)$")
# felt252_dict_squash also uses range-check cells, but its instruction text does not separate them
# from dict/arena accesses; they are left in `range_check_cells_unattributed`.
BUILTIN_PTR_TYPES = {"Pedersen", "Poseidon", "Bitwise", "SegmentArena", "EcOp", "AddMod", "MulMod",
                     "System"}
# Deferred arithmetic: `[ap + 0] = [x] + [y]`, `[x] = [ap + 0] + [y]`, `... * k` etc.
ARITH = re.compile(r"=\s*\[[^\]]+\]\s*[+*]\s*(\[|-?\d)")
DEREF = re.compile(r"\[\[")
SIZES = {"core::integer::u256": 2, "core::integer::u512": 4, "Array": 2, "Span": 2,
         "core::array::Span": 2, "core::array::SpanIter": 2, "Snapshot<Array": 2}


def concrete_type(libfunc: str) -> str:
    match = re.match(r"^[a-z_0-9]+<(.*)>$", libfunc)
    return match.group(1) if match else ""


def payload_size(panic_type: str) -> int:
    """Approximate words of the Ok payload of `core::panics::PanicResult::<(T1, T2, ...)>`."""
    inner = panic_type[panic_type.find("<(") + 2: panic_type.rfind(")>")]
    depth, parts, cur = 0, [], ""
    for ch in inner:
        if ch in "<(":
            depth += 1
        elif ch in ">)":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur.strip()); cur = ""
        else:
            cur += ch
    if cur.strip():
        parts.append(cur.strip())
    total = 0
    for part in parts:
        total += next((size for prefix, size in SIZES.items() if part.startswith(prefix)), 1)
    return total


def is_rc_write(generic: str, text: str) -> bool:
    if not RC_USERS.match(generic) or not DEREF.search(text):
        return False
    # Gas libfuncs also read the builtin cost table with `[ap + 0] = [[cost_ptr] + k], ap++`; their
    # only range-check cell is the asserting `[ap + -1] = [[rc] + 0]` (no ap++).
    return not (generic in GAS_LIBFUNCS and text.endswith("ap++"))


def classify_statement(st: dict) -> list[tuple[str, str, int]]:
    """Returns (class, subclass, steps) triples covering every step of the statement."""
    generic, libfunc, function = st["generic"], st["libfunc"], st["function"]
    ty = concrete_type(libfunc)
    inv = st["invocations"]
    in_u256 = bool(U256_FUNCTION.match(function))
    out: list[tuple[str, str, int]] = []

    def per_instr(fn):
        for ins in st["instructions"]:
            out.append((*fn(ins), ins["steps"]))

    if generic in ("function_call", "return"):
        loop = re.search(r"\[\d+-\d+\]", libfunc if generic == "function_call" else function)
        out.append(("frame", "loop_recursion" if loop else "call_return", st["steps"]))
    elif "core::panics" in libfunc or "core::panic" in function or function.startswith("core::panic_with"):
        if generic in COPY_GENERICS and "PanicResult" in libfunc:
            n = len([i for i in st["instructions"]])
            p = min(payload_size(ty), max(n - 1, 0))
            for ins in st["instructions"]:
                if ins["offset"] < n - p:
                    out.append(("panic", "result_tag_and_padding", ins["steps"]))
                elif ARITH.search(ins["text"]) or DEREF.search(ins["text"]):
                    out.append(("useful", "deferred_arith", ins["steps"]))
                else:
                    out.append(("copies_align", "copy", ins["steps"]))
        else:
            out.append(("panic", generic, st["steps"]))
    elif generic in GAS_LIBFUNCS:
        out.append(("gas", generic, st["steps"]))
    elif generic in COPY_GENERICS and ty in ("GasBuiltin", "BuiltinCosts"):
        out.append(("gas", "gas_threading", st["steps"]))
    elif generic in COPY_GENERICS and ty == "RangeCheck":
        out.append(("range_check", "rc_pointer_threading", st["steps"]))
    elif generic in COPY_GENERICS and ty in BUILTIN_PTR_TYPES:
        out.append(("copies_align", "builtin_pointer_threading", st["steps"]))
    elif generic in ALIGN_GENERICS:
        out.append(("copies_align", f"ap_alignment:{generic}", st["steps"]))
    elif U256_LIBFUNC.match(generic) or (in_u256 and generic not in COPY_GENERICS):
        out.append(("u256_limbs", generic, st["steps"]))
    elif INT_ARITH.match(generic):
        useful = min(inv, st["steps"])
        out.append(("useful", "int_op_felt_equivalent", useful))
        out.append(("range_check", "overflow_check", st["steps"] - useful))
    elif TRIM.match(generic):
        out.append(("range_check", "overflow_check_trim", st["steps"]))
    elif CONVERSION.match(generic):
        out.append(("bounded_int", generic, st["steps"]))
    elif BOUNDS_LIBFUNC.match(generic):
        out.append(("bounds_check", generic, st["steps"]))
    elif ARRAY_LIBFUNC.match(generic):
        out.append(("array_box", generic, st["steps"]))
    elif generic in ENUM_GENERICS:
        if generic == "enum_match" and ty == "core::bool":
            out.append(("useful", "branch", st["steps"]))
        else:
            out.append(("enum_encoding", generic, st["steps"]))
    elif generic in COPY_GENERICS:
        is_enum = st.get("arg_type_generic") == "Enum" and ty != "core::bool"
        def one(ins):
            if DEREF.search(ins["text"]):
                return ("useful", "load")
            if ARITH.search(ins["text"]):
                if in_u256:
                    return ("u256_limbs", "deferred_arith")
                if ty.startswith("Box<"):
                    return ("useful", "element_address")
                return ("useful", "deferred_arith")
            if is_enum and ins["offset"] == 0:
                return ("enum_encoding", "tag")
            if ty.startswith(("Array<", "core::array::Span", "Snapshot<Array", "core::array::SpanIter")):
                return ("copies_align", "fat_pointer_copy")
            return ("copies_align", "copy")
        per_instr(one)
    else:
        sub = "dict_squash" if generic == "felt252_dict_squash" else generic
        out.append(("useful", sub, st["steps"]))
    assert sum(s for _, _, s in out) == st["steps"], (st["idx"], libfunc)
    return out


def holes_class(st: dict) -> str:
    classes = classify_statement(st)
    return classes[0][0] if classes else "useful"


def census(raw: dict) -> dict:
    steps, sub = Counter(), defaultdict(Counter)
    holes, rc = Counter(), Counter()
    by_libfunc = Counter()
    for st in raw["statements"]:
        for cls, subcls, n in classify_statement(st):
            steps[cls] += n
            sub[cls][subcls] += n
        if st["holes"]:
            holes[holes_class(st)] += st["holes"]
        by_libfunc[st["libfunc"]] += st["steps"]
        for ins in st["instructions"]:
            if is_rc_write(st["generic"], ins["text"]):
                cls = "gas" if st["generic"] in GAS_LIBFUNCS else (
                    "u256_limbs" if (U256_LIBFUNC.match(st["generic"]) or U256_FUNCTION.match(st["function"])) else
                    "bounds_check" if BOUNDS_LIBFUNC.match(st["generic"]) else
                    "bounded_int" if CONVERSION.match(st["generic"]) else "range_check")
                rc[cls] += ins["steps"]
    # Split RangeCheck pointer threading between gas and integer checks by range-check use.
    thread = sub["range_check"].pop("rc_pointer_threading", 0)
    if thread:
        steps["range_check"] -= thread
        total_rc = sum(rc.values()) or 1
        gas_part = round(thread * rc["gas"] / total_rc)
        steps["gas"] += gas_part
        sub["gas"]["rc_pointer_threading_for_gas"] += gas_part
        steps["range_check"] += thread - gas_part
        if thread - gas_part:
            sub["range_check"]["rc_pointer_threading"] += thread - gas_part
    total = raw["steps"]
    assert sum(steps.values()) == total, (sum(steps.values()), total)
    vm_rc = raw["builtins"].get("range_check_builtin", 0)
    return {
        "status": raw["status"],
        "steps": total,
        "memory_holes": raw["memory_holes"],
        "builtins": raw["builtins"],
        "bytecode_len": raw["bytecode_len"],
        "steps_by_class": {c: steps.get(c, 0) for c in CLASSES},
        "share_by_class": {c: round(steps.get(c, 0) / total, 4) for c in CLASSES},
        "steps_by_subclass": {c: dict(sub[c].most_common()) for c in CLASSES if sub[c]},
        "holes_by_class": {c: holes[c] for c in CLASSES if holes[c]},
        "holes_unattributed": raw["memory_holes"] - sum(holes.values()),
        "range_check_cells_by_class": {c: rc[c] for c in CLASSES if rc[c]},
        "range_check_cells_unattributed": vm_rc - sum(rc.values()),
        "top_libfuncs": dict(by_libfunc.most_common(12)),
    }


def main() -> None:
    raw_dir, nogas_dir, cairo0_path, out_path = map(pathlib.Path, sys.argv[1:5])
    cairo0 = json.loads(cairo0_path.read_text())["programs"]
    programs = {}
    for path in sorted(raw_dir.glob("*.json")):
        programs[path.stem] = census(json.loads(path.read_text()))
        nogas = nogas_dir / path.name
        if nogas.is_file():
            ng = census(json.loads(nogas.read_text()))
            programs[path.stem]["no_auto_gas"] = {
                k: ng[k] for k in ("status", "steps", "memory_holes", "builtins", "steps_by_class")}
            programs[path.stem]["no_auto_gas"]["step_ratio_vs_default"] = round(
                ng["steps"] / programs[path.stem]["steps"], 3)
    pairs = {"felt_loop": "felt_loop", "u32_loop": "u32_loop", "fib_iterative": "fib_iterative",
             "loop_sum": "loop_sum", "recursion_fib": "recursion_fib",
             "array_sum_index": "array_sum", "array_sum_span": "array_sum",
             "pedersen_chain": "pedersen_chain", "poseidon_chain": "poseidon_chain",
             "transfers": "transfers", "u256_add_loop": "u256_add_loop", "u256_mulmod": "u256_mulmod"}
    for name, c0 in pairs.items():
        if name in programs and c0 in cairo0:
            programs[name]["cairo0"] = {"program": f"cairo0/{c0}.cairo", **cairo0[c0],
                                        "step_ratio": round(programs[name]["steps"] / cairo0[c0]["steps"], 3)}
            if "no_auto_gas" in programs[name]:
                programs[name]["cairo0"]["step_ratio_no_auto_gas"] = round(
                    programs[name]["no_auto_gas"]["steps"] / cairo0[c0]["steps"], 3)
    aggregate = Counter()
    for p in programs.values():
        aggregate.update(p["steps_by_class"])
    grand = sum(aggregate.values())
    out = {
        "schema": "hairy-cairo/overhead-census/v1",
        "compiler": "cairo-lang 2.19.6 (crates.io), via rs/hc-oracle hc-census",
        "reproduce": "docs/research/overhead-census/run.sh",
        "cairo0": "cairo-lang (python) 0.14.0.1, layout starknet_with_keccak",
        "classes": CLASSES,
        "aggregate_steps_by_class": dict(aggregate),
        "aggregate_share_by_class": {c: round(aggregate[c] / grand, 4) for c in CLASSES},
        "aggregate_note": "Sum over all programs; dominated by the largest (bubble_sort).",
        "programs": programs,
    }
    out_path.write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
