#!/usr/bin/env python3
"""Exercise typed Sierra, trusted evaluation and VM execution on native Cairo output.

The input generator and this driver are outside the trusted base. Every positive
test must first pass the complete backend. Negative tests require a particular
failure class, so a build or parser failure cannot count as a refusal.
"""

import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PRIME = 2**251 + 17 * 2**192 + 1
BOOLEAN = "fn main(x: bool) -> felt252 { if x { 7 } else { 42 } }"
WIDTHS = (8, 16, 32, 64, 128)
# Keep the source and expected libfunc together. A constant fold or alternate
# lowering must not silently remove coverage of any of these ten declarations.
UNARY_WORDS = {
    **{f"root{b}": (f"u{b}_sqrt",
                     f"use core::num::traits::Sqrt;\nfn main(x: u{b}) -> u{out} {{ x.sqrt() }}")
       for b, out in [(8, 8), (16, 8), (32, 16), (64, 32), (128, 64)]},
    **{f"cast{b}": (f"u{b}_try_from_felt252",
                     f"fn main(x: felt252) -> u{b} {{ x.try_into().unwrap_or(7) }}")
       for b in (8, 16, 32, 64)},
    "limbs": ("u128s_from_felt252", "fn main(x: felt252) -> u256 { x.into() }"),
}
INT_CONSTS = (ROOT / "conformance/corpus/int_consts/program.cairo").read_text()
ADDRESSES = (ROOT / "conformance/corpus/sn_addresses/program.cairo").read_text()
PROGRAMS = {
    "field": "fn main(x: felt252, y: felt252) -> felt252 { x * y }",
    "call": """#[inline(never)]
fn square(x: felt252) -> felt252 { x * x }
fn main(x: felt252, y: felt252) -> felt252 { square(x) + square(y) }""",
    "branch": "fn main(x: felt252) -> felt252 { if x == 0 { 7 } else { x + 1 } }",
    "boolean": BOOLEAN,
    "negate": "fn main(x: bool) -> bool { !x }",
    "as_field": "fn main(x: bool) -> felt252 { x.into() }",
    "not_equals": "fn main(x: u16, y: u16) -> bool { x != y }",
    "booleans": "fn main(x: bool, y: bool) -> (bool, bool, bool) { (x & y, x | y, x ^ y) }",
    "legacy": BOOLEAN,
    "pair": "fn main(x: u8, y: u8) -> (u8, u8) { (x, y) }",
    "unsigned": "fn main(x: u8, y: u8) -> u8 { x.wrapping_add(y) }",
    "subtract": "fn main(x: u32, y: u32) -> u32 { x.wrapping_sub(y) }",
    "large": "fn main(x: u128, y: u128) -> u128 { x.wrapping_add(y) }",
    "wide": "fn main(x: u8, y: u8) -> u16 { x.wide_mul(y) }",
    "zero": "fn main(x: u8) -> felt252 { if x == 0 { 5 } else { 9 } }",
    "tofield": "fn main(x: u8) -> felt252 { x.into() }",
    "divide": "fn main(x: u8) -> u8 { x / 3 }",
    "divide128": "fn main(x: u128) -> u128 { x % 3 }",
    **{name + suffix: source for name, (_, source) in UNARY_WORDS.items()
       for suffix in ("", "_legacy")},
    "literal": "fn main() -> u8 { 42 }",
    "literal_signed": "fn main() -> i8 { -128 }",
    **{f"signed_i{w}": f"fn main(x: i{w}) -> (i{w}, felt252) {{ (x, x.into()) }}" for w in WIDTHS},
    "field_div": "fn main(x: felt252, y: NonZero<felt252>) -> felt252 { core::felt252_div(x, y) }",
    "nonzero": "fn main(x: felt252) -> felt252 { core::felt252_div(x, 5) }",
    "int_consts_legacy": INT_CONSTS,
    "int_consts": INT_CONSTS.replace("\nextern fn", "\n#[allow(extern_outside_corelib)]\nextern fn"),
    "sn_addresses_legacy": ADDRESSES,
    "sn_addresses": ADDRESSES,
    "gas_balance": (ROOT / "conformance/corpus/gas_balance/program.cairo").read_text(),
    "linear_pair": "fn main(x: ((u64,u64),u64)) -> (u64,(u64,u64)) { let (a,b) = x; (b,a) }",
    "swap_pair": "fn main(x: (u64,u64)) -> (u64,u64) { let (a,b) = x; (b,a) }",
    "dup_one": "fn main(x: u64) -> (u64,u64) { (x,x) }",
    "dup_pair": "fn main(x: (u64,u64)) -> ((u64,u64),(u64,u64)) { (x,x) }",
    "drop_one": "fn main(x: u64) -> felt252 { 0 }",
    "drop_pair": "fn main(x: (u64,u64)) -> felt252 { 0 }",
    "literal_pair": "fn main() -> (u64,u64) { (1,2) }",
    **{t: f"use starknet::{t};\nfn main(x: {t}) -> felt252 {{ x.into() }}"
       for t in ("ContractAddress", "ClassHash")},
    "bytes31": "fn main(x: bytes31) -> felt252 { x.into() }",
    "outside": "fn main(x: u8) -> Box<u8> { BoxTrait::new(x) }",
}


def run(*args, refusal=None, cwd=ROOT):
    proc = subprocess.run(args, cwd=cwd, text=True, capture_output=True, timeout=90)
    if refusal is not None:
        if proc.returncode != 1 or refusal not in proc.stderr:
            raise SystemExit(f"expected {refusal!r} from {args}\n{proc.stdout}\n{proc.stderr}")
    elif proc.returncode:
        raise SystemExit(f"failed {args}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout


def ensure(test, message):
    if not test:
        raise SystemExit(message)


def write_json(path, obj):
    path.write_text(json.dumps(obj, separators=(",", ":")) + "\n")
    return path


def change_constant(data, value, operation=None):
    """Edit the original integer in either spelling, independently of debug names."""
    decls = data["libfunc_declarations" if operation else "type_declarations"]
    ints = [a for d in decls if not operation or d["long_id"]["generic_id"] == operation
            for a in d["long_id"]["generic_args"] if "Value" in a]
    ensure(len(ints) == 1, "constant test no longer has exactly one literal")
    sign = (value > 0) - (value < 0)
    limbs = [(abs(value) >> b) % 2**32 for b in range(0, abs(value).bit_length(), 32)]
    ints[0]["Value"] = [sign, limbs]


def exercise(hs, checker, rust, work):
    def paths(name):
        return tuple(work / f"{name}.{ext}.json" for ext in ("sierra", "casm", "cert"))

    def compile_sierra(name, version="2.22.0"):
        s, c, cert = paths(name)
        run(hs, "compile-sierra", s, "-o", c, "--cert-v1", cert, "--claims", "registry",
            "--no-gas", "--target-cairo", version)

    def check(mode, files, *more, refusal=None):
        text = run(checker, "sierra-casm-" + mode, *files, *more, "--no-gas", "--json",
                   refusal=refusal)
        if refusal is not None:
            return
        receipt = json.loads(text)
        backend = receipt.get("backend", receipt)
        ensure(backend["scope"] == "complete" and backend["kernel"] is True,
               f"complete backend receipt missing for {files}")
        if mode != "complete":
            ensure(receipt["format"] == f"hc-check/sierra-casm-{mode}/v1"
                   and receipt["production"] is False, "unexpected receipt format or promotion")
        return receipt

    for name, source in PROGRAMS.items():
        version = "2.19.6" if name.endswith("legacy") else "2.22.0"
        src = work / f"{name}.cairo"
        src.write_text(source + "\n")
        s, _, _ = paths(name)
        run(hs, "compile-cairo", src, "-o", s, "--frontend", "native",
            "--target-cairo", version, "--no-gas")
        compile_sierra(name, version)
        if name == "outside":
            check("complete", paths(name))
            check("typed", paths(name), refusal="OBL-AUTO-TYPE")
            continue
        receipt = check("typed", paths(name))
        count = 4 if name.startswith(("int_consts", "sn_addresses")) else (2 if name == "call" else 1)
        ensure(receipt["functions"] == count
               and receipt["scope"] == "all-functions-typed", f"incomplete scope for {name}")
        if name == "call":
            ensure(any(d["long_id"]["generic_id"] == "function_call"
                       for d in json.loads(s.read_text())["libfunc_declarations"]),
                   "call fixture was inlined")
        probe = UNARY_WORDS.get(name.removesuffix("_legacy"))
        if probe:
            op = probe[0]
            doc = json.loads(s.read_text())
            invocation = doc["statements"][0]["Invocation"]["libfunc_id"]["id"]
            decl, = (d for d in doc["libfunc_declarations"] if d["id"]["id"] == invocation)
            ensure(decl["long_id"] == {"generic_id": op, "generic_args": []},
                   f"{name} no longer executes {op}")
            other = work / "rust.casm.json"
            run(rust, "compile", s, "-o", other, "--no-gas", "--target-cairo", version)
            ensure(json.loads(paths(name)[1].read_text())["bytecode"] == json.loads(other.read_text())["bytecode"],
                   f"{name} differs between native compilers")

    # Replay the stock Sierra and CASM as well. The newer stock corpus is generated
    # by make corpus and is optional on a clean checkout.
    for version, corpus in [("2.19.6", ROOT / "conformance/corpus"),
                            ("2.22.0", ROOT / "build/targets/2.22.0/corpus")]:
        if version == "2.22.0" and not corpus.exists():
            continue
        # Test both spellings before field reduction. The top 256 storage
        # addresses cannot be used as bases for an arbitrary u8 offset.
        storage = json.loads((corpus / "sn_storage/program.sierra.json").read_text())
        base_id, = [d["id"] for d in storage["type_declarations"]
                    if d["long_id"]["generic_id"] == "StorageBaseAddress"]
        limit = 2**251 - 256
        for value in (0, limit - 1, -1, limit, 2**251 - 1, PRIME):
            direct = copy.deepcopy(storage)
            op = "storage_base_address_const"
            change_constant(direct, value, op)
            raw, = [d["long_id"]["generic_args"][0] for d in direct["libfunc_declarations"]
                    if d["long_id"]["generic_id"] == op]
            wrapped = copy.deepcopy(storage)
            types = wrapped["type_declarations"]
            types.append({"id": {"id": max(d["id"]["id"] for d in types) + 1},
                          "long_id": {"generic_id": "Const", "generic_args": [{"Type": base_id}, raw]},
                          "declared_type_info": None})
            reason = None if 0 <= value < limit else "OBL-SIERRA-CONST: constant outside type range"
            for data in (direct, wrapped):
                run(checker, "type-sizes", write_json(work / "storage.json", data), refusal=reason)
            if reason:
                for compiler, verb in [(hs, "compile-sierra"), (rust, "compile")]:
                    run(compiler, verb, write_json(work / "storage.json", direct),
                        "-o", work / "storage.casm", "--no-gas", "--target-cairo", version,
                        refusal="constant outside type range")
        for program, count in [("int_consts", 4), ("sn_addresses", 4), ("legacy_constants", 1),
                               ("conversions", 2)]:
            name = f"stock-{program}-{version}"
            s, _, cert = paths(name)
            s.write_bytes((corpus / program / "program.sierra.json").read_bytes())
            compile_sierra(name, version)
            receipt = check("typed", (s, corpus / program / "program.casm.json", cert))
            ensure(receipt["functions"] == count, f"stock {program} is missing a function")

    # The same constant producer can carry another declared type. Exercise
    # nested Const<T, k> at the largest permitted k for each admitted type.
    for t, bits in [("ContractAddress", 251), ("ClassHash", 251), ("bytes31", 248)]:
        name = t + "_literal"
        data = json.loads(paths("literal")[0].read_text())
        byte, = (d for d in data["type_declarations"] if d["long_id"]["generic_id"] == "u8")
        byte["long_id"]["generic_id"] = t
        change_constant(data, 2**bits - 1)
        write_json(paths(name)[0], data)
        compile_sierra(name)
        check("typed", paths(name))

    # Reducing the divisor P+5 gives 5. This is permitted for felt252, while
    # integers require their literal itself to be in the declared range.
    for name, base, operation, value in [
            ("equivalent_div", "int_consts", "felt252_div_const", PRIME + 5),
            ("equivalent_nonzero", "nonzero", None, 5 - PRIME)]:
        data = json.loads(paths(base)[0].read_text())
        change_constant(data, value, operation)
        s, c, cert = paths(name)
        write_json(s, data)
        compile_sierra(name)
        rust_casm = work / "rust.casm.json"
        run(rust, "compile", s, "-o", rust_casm, "--no-gas", "--target-cairo", "2.22.0")
        ensure(json.loads(c.read_text())["bytecode"] == json.loads(rust_casm.read_text())["bytecode"],
               "native compilers disagree on valid field representatives")
        check("typed", (s, c, cert))

    # Turn the literal divisor into an explicit NonZero<u8> parameter, preserving
    # the emitted division and both return stores. Compile and check this open variant.
    division = json.loads(paths("divide")[0].read_text())
    nz, = (d["id"] for d in division["type_declarations"]
           if d["long_id"]["generic_id"] == "NonZero")
    variable, = division["statements"].pop(0)["Invocation"]["branches"][0]["results"]
    (function,) = division["funcs"]
    function["params"].append({"id": variable, "ty": nz})
    function["signature"]["param_types"].append(nz)
    write_json(paths("parameter")[0], division)
    compile_sierra("parameter")
    check("typed", paths("parameter"))

    # Assemble a direct Const<Tuple<u64,u64>,Const<u64,1>,Const<u64,2>> producer.
    # Its whole aggregate must pass before changing the element type.
    aggregate = json.loads(paths("literal_pair")[0].read_text())
    types = aggregate["type_declarations"]
    pair, = (d for d in types if d["long_id"]["generic_id"] == "Struct")
    first, second, _, _ = aggregate["libfunc_declarations"]
    nested = copy.deepcopy(next(d for d in types if d["long_id"]["generic_id"] == "Const"))
    nested["id"] = {"id": max(d["id"]["id"] for d in types) + 1, "debug_name": "aggregate"}
    nested["long_id"]["generic_args"] = [{"Type": pair["id"]},
        *(d["long_id"]["generic_args"][0] for d in (first, second))]
    types.append(nested)
    first["long_id"]["generic_args"] = [{"Type": nested["id"]}]
    stmts = aggregate["statements"]
    stmts[0]["Invocation"]["branches"] = stmts[2]["Invocation"]["branches"]
    del stmts[1:3]
    write_json(paths("aggregate")[0], aggregate)
    compile_sierra("aggregate")
    check("typed", paths("aggregate"))

    def linear(name):
        data = json.loads(paths(name)[0].read_text())
        word, = (d for d in data["type_declarations"] if d["long_id"]["generic_id"] in ("u8", "u64"))
        word["long_id"]["generic_id"] = "GasBuiltin"
        return data

    # Rearranging tokens without losing or creating one is permitted.
    _, casm, proof = paths("linear_pair")
    tokens = linear("linear_pair")
    for row in tokens["type_declarations"]:
        # This fixture contains only GasBuiltin and products of those tokens.
        ensure(row["long_id"]["generic_id"] in ("GasBuiltin", "Struct"), "token fixture changed")
        row["declared_type_info"].update(droppable=False, duplicatable=False)
    linear_program = write_json(paths("linear_gas")[0], tokens)
    check("typed", (linear_program, casm, proof))

    print(run(os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true", "--run",
              "../tools/check_automatic.lean", work, cwd=ROOT / "checker").strip())

    # Keep the actual CASM and certificate fixed. These edits preserve all cell counts
    # and the implementation selected by the old relation-level backend checker.
    def mutate(name, data, reason):
        _, c, cert = paths(name)
        forged = write_json(work / "changed.sierra.json", data)
        files = (forged, c, cert)
        check("complete", files)
        check("typed", files, refusal="OBL-AUTO-TYPE: " + reason)

    # Exercise every flag even on a nested token product and on a Const that
    # never appears as a runtime argument. The complete proof remains valid.
    properties = "inconsistent or unsupported properties for "
    for name, doc in [("linear_pair", tokens), ("literal", json.loads(paths("literal")[0].read_bytes())),
                      ("gas_balance", json.loads(paths("gas_balance")[0].read_bytes())),
                      ("parameter", division)]:
        for row in doc["type_declarations"]:
            flags = row["declared_type_info"]
            reason = properties + row["long_id"]["generic_id"] + " at " + str(row["id"]["id"])
            for key, value in flags.items():
                flags[key] = not value
                mutate(name, doc, reason)
                flags[key] = value
    # A null vector requests inference, including for nested linearity.
    for row in tokens["type_declarations"]:
        row["declared_type_info"] = None
    check("typed", (write_json(work / "inferred.json", tokens), casm, proof))
    unused = copy.deepcopy(tokens["type_declarations"][0])
    unused["id"]["id"] = 2**63 + 10
    unused["long_id"] = {"generic_id": "Unknown", "generic_args": []}
    tokens["type_declarations"].append(unused)
    mutate("linear_pair", tokens, properties + "Unknown at " + str(unused["id"]["id"]))
    unused["long_id"]["generic_id"] = "Const"
    unused["declared_type_info"] = dict(storable=False, droppable=False, duplicatable=False, zero_sized=False)
    mutate("linear_pair", tokens, properties + "Const at " + str(unused["id"]["id"]))

    # Shared implementations do not give declarations interchangeable signatures.
    # In each case the unchanged complete backend actually accepts the new name.
    for name, original, other in [("drop_one", "drop", "coupon_refund"),
                                  ("swap_pair", "struct_deconstruct", "ec_point_unwrap")]:
        data = json.loads(paths(name)[0].read_bytes())
        first = data["libfunc_declarations"][0]["long_id"]
        ensure(first["generic_id"] == original, "shared implementation control changed")
        first["generic_id"] = other
        mutate(name, data, "statement 0: no typing rule for " + other)
    # Ordinary deconstruction consumes a product of linear tokens. A snapshot
    # needs different input and output types, even with identical cell counts.
    pointers = json.loads(linear_program.read_bytes())
    for row in pointers["type_declarations"]:
        if row["long_id"]["generic_id"] == "GasBuiltin":
            row["long_id"]["generic_id"] = "RangeCheck"
    check("typed", (write_json(work / "pointers.json", pointers), casm, proof))
    pointers["libfunc_declarations"][0]["long_id"]["generic_id"] = "struct_snapshot_deconstruct"
    mutate("linear_pair", pointers, "statement 0: no typing rule for struct_snapshot_deconstruct")

    # A counter is still linear inside a product, regardless of the declared
    # dup/drop flags. None of these mutations changes cell counts or bytecode.
    for name in ("dup_one", "dup_pair", "drop_one", "drop_pair", "literal", "aggregate", "linear_pair"):
        data = linear(name)
        op = data["libfunc_declarations"][0]["long_id"]
        if name == "linear_pair":
            op["generic_id"] = "struct_snapshot_deconstruct"
        mutate(name, data, "statement 0: no typing rule for " + op["generic_id"])
        if name.startswith("dup_"):
            op["generic_id"] = "snapshot_take"
            mutate(name, data, "statement 0: no typing rule for snapshot_take")

    # A gas read aliases an observation, but the latter cannot act as a token.
    for index, consumer in enumerate(("get_unspent_gas", "struct_construct")):
        data = json.loads(paths("gas_balance")[0].read_text())
        data["statements"][index]["Invocation"]["branches"][0]["results"].reverse()
        mutate("gas_balance", data, f"statement {index+1}: incorrect inputs for {consumer}")
        data = json.loads(paths("gas_balance")[0].read_text())
        op = data["libfunc_declarations"][index]["long_id"]
        op["generic_args"] = [{"Type": data["type_declarations"][1]["id"]}]
        mutate("gas_balance", data, f"statement {index}: no typing rule for " + op["generic_id"])

    for ty, wrong in (("GasBuiltin", "u64"), ("u128", "felt252")):
        data = json.loads(paths("gas_balance")[0].read_text())
        decl, = (d for d in data["type_declarations"] if d["long_id"]["generic_id"] == ty)
        decl["long_id"]["generic_id"] = wrong
        mutate("gas_balance", data, "statement 0: no typing rule for get_available_gas")

    data = json.loads(paths("unsigned")[0].read_text())
    u8, = (d for d in data["type_declarations"] if d["long_id"]["generic_id"] == "u8")
    byte = copy.deepcopy(u8)
    u8["long_id"]["generic_id"] = "felt252"
    mutate("unsigned", data, "statement 0: incorrect inputs for u8_overflowing_add")

    for suffix in ("", "_legacy"):
        # u8 and u16 square roots have the same instructions and result type.
        # Also replace same-size operand and result types independently.
        for base, old, new, step, consumer in [
                ("root8", "u8_sqrt", "u16_sqrt", 0, "u16_sqrt"),
                ("root16", "u8", "u32", 2, "store_temp"),
                ("cast16", "felt252", "u32", 0, "u16_try_from_felt252"),
                ("cast16", "u16", "u32", 3, "store_temp"),
                ("limbs", "felt252", "u8", 0, "u128s_from_felt252"),
                ("limbs", "u128", "u64", 4, "store_temp")]:
            name = base + suffix
            data = json.loads(paths(name)[0].read_text())
            row, = (d for d in data["type_declarations"] + data["libfunc_declarations"]
                    if d["long_id"]["generic_id"] == old)
            row["long_id"]["generic_id"] = new
            mutate(name, data, f"statement {step}: incorrect inputs for {consumer}")

        # Independently require the failure-arm pointer and both high and low
        # limbs by replacing a single store_temp with a wrong one-cell store.
        for base, step, wrong in [("cast16", 7, 3), ("limbs", 8, 4), ("limbs", 9, 3), ("limbs", 10, 3)]:
            name = base + suffix
            data = json.loads(paths(name)[0].read_text())
            rows = data["statements"]
            rows[step]["Invocation"]["libfunc_id"] = rows[wrong]["Invocation"]["libfunc_id"]
            mutate(name, data, f"statement {step}: incorrect inputs for store_temp")

        for base in ("root8", "cast16", "limbs"):
            name = base + suffix
            data = json.loads(paths(name)[0].read_text())
            op = UNARY_WORDS[base][0]
            row, = (d for d in data["libfunc_declarations"] if d["long_id"]["generic_id"] == op)
            row["long_id"]["generic_args"] = [{"Value": [1, [1]]}]
            mutate(name, data, f"statement 0: no typing rule for {op} or its arguments")

    for op in ("u8_to_felt252", "i16_to_felt252"):
        data = json.loads(paths("signed_i8")[0].read_text())
        cast, = (d for d in data["libfunc_declarations"]
                 if d["long_id"]["generic_id"] == "i8_to_felt252")
        cast["long_id"]["generic_id"] = op
        mutate("signed_i8", data, "statement 1: incorrect inputs for " + op)

    # Both address types have the same numerical interval and identical lowering.
    # Successful and failed checked casts must still preserve the correct type.
    for old, new, step, consumer in [
            ("contract_address_try_from_felt252", "class_hash_try_from_felt252",
             2, "contract_address_to_felt252"),
            ("class_hash_try_from_felt252", "contract_address_try_from_felt252",
             13, "class_hash_to_felt252"),
            ("class_hash_to_felt252", "contract_address_to_felt252",
             13, "contract_address_to_felt252"),
            ("contract_address_const", "class_hash_const", 23, "contract_address_to_felt252"),
            ("class_hash_const", "contract_address_const", 25, "class_hash_to_felt252"),
            ("felt252_add", "storage_address_from_base_and_offset", 27, None),
            ("contract_address_try_from_felt252", "storage_address_try_from_felt252", 0, None)]:
        data = json.loads(paths("sn_addresses")[0].read_text())
        op, = (d["long_id"] for d in data["libfunc_declarations"] if d["long_id"]["generic_id"] == old)
        op["generic_id"] = new
        reason = f"incorrect inputs for {consumer}" if consumer else f"no typing rule for {new}"
        mutate("sn_addresses", data, f"statement {step}: {reason}")

    for t, op, step in [("ContractAddress", "contract_address", 0), ("ClassHash", "class_hash", 11)]:
        data = json.loads(paths("sn_addresses")[0].read_text())
        data["type_declarations"] = [d for d in data["type_declarations"] if d["long_id"]["generic_id"] != t]
        mutate("sn_addresses", data, f"statement {step}: no typing rule for {op}_try_from_felt252")

    # A one-cell field result cannot be relabelled as a byte on a callee,
    # even when the bytecode, stack layout and caller are unchanged.
    data = json.loads(paths("call")[0].read_text())
    byte["id"]["id"] = max(d["id"]["id"] for d in data["type_declarations"]) + 1
    data["type_declarations"].append(byte)
    callee, = (f for f in data["funcs"] if len(f["params"]) == 1)
    callee["signature"]["ret_types"] = [byte["id"]]
    ret = next(i for i, stmt in enumerate(data["statements"])
               if i >= callee["entry_point"] and "Return" in stmt)
    mutate("call", data, f"statement {ret}: incorrect return types")

    data = json.loads(paths("negate")[0].read_text())
    tag, = (d for d in data["type_declarations"] if d["long_id"]["generic_id"] == "Enum")
    tag["long_id"]["generic_args"][0]["UserType"]["id"][0] += 1
    mutate("negate", data, "statement 0: no typing rule for bool_not_impl")

    # Only the second branch uses the wrong type. Following one concrete execution
    # of a false input would miss the error.
    data = json.loads(paths("boolean")[0].read_text())
    enum, = (d for d in data["type_declarations"] if d["long_id"]["generic_id"] == "Enum")
    declarations = data["libfunc_declarations"]
    store, = (d for d in declarations if d["long_id"]["generic_id"] == "store_temp")
    uses = [i for i, stmt in enumerate(data["statements"])
            if stmt.get("Invocation", {}).get("libfunc_id", {}).get("id") == store["id"]["id"]]
    ensure(len(uses) == 2, "boolean probe no longer has separate branch stores")
    other = copy.deepcopy(store)
    other["id"]["id"] = max(d["id"]["id"] for d in declarations) + 1
    other["long_id"]["generic_args"] = [{"Type": enum["id"]}]
    declarations.append(other)
    data["statements"][uses[-1]]["Invocation"]["libfunc_id"] = other["id"]
    mutate("boolean", data, f"statement {uses[-1]}: incorrect inputs for store_temp")

    # Require refusal by all three registries. Keep CASM and certificate fixed
    # so a later mismatch cannot be mistaken for rejection at the declaration.
    # The compilers refuse the first bad declaration, which can be an inner constant.
    def refused_constant(name, value, reason="integer constant outside type range", operation=None, first=None):
        s, c, cert = paths(name)
        data = json.loads(s.read_text())
        change_constant(data, value, operation)
        forged = write_json(work / "bad_literal.sierra.json", data)
        for compiler, subcommand in [(hs, "compile-sierra"), (rust, "compile")]:
            output = work / "refused.casm.json"
            run(compiler, subcommand, forged, "-o", output, "--no-gas", "--target-cairo", "2.22.0",
                refusal=first or reason)
            ensure(not output.exists(), "a rejected constant produced a CASM artifact")
        for mode in ("complete", "typed"):
            check(mode, (forged, c, cert), refusal="OBL-SIERRA-CONST: " + reason)

    for value in (-1, 256, PRIME + 42):
        refused_constant("literal", value)
    for value in (-129, 128, PRIME - 128):
        refused_constant("literal_signed", value)
    for w in WIDTHS:
        for signed, lo, hi in [("i", -(2**(w-1)), 2**(w-1)), ("u", 0, 2**w)]:
            for value in (lo - 1, hi, PRIME + lo):
                refused_constant("int_consts", value, operation=f"{signed}{w}_const")
    for value in (0, PRIME, -PRIME, 2*PRIME):
        refused_constant("int_consts", value, "division by the zero constant", "felt252_div_const")
        refused_constant("nonzero", value, "invalid NonZero felt252 constant",
                         first="constant outside type range" if value else None)
    for value in (-1, 2**248, PRIME + 42):
        refused_constant("bytes31_literal", value, "constant outside type range")
        refused_constant("stock-legacy_constants-2.19.6", value, "constant outside type range", "bytes31_const")
    for value in (-1, 2**251, PRIME + 42):
        for t, op in [("ContractAddress", "contract_address_const"), ("ClassHash", "class_hash_const")]:
            refused_constant(t + "_literal", value, "constant outside type range")
            refused_constant("sn_addresses", value, "constant outside type range", op)

    s, c, cert = paths("literal")
    partial = json.loads(cert.read_text())
    partial["scope"] = "partial"
    check("typed", (s, c, write_json(work / "partial.json", partial)), refusal="OBL-COMPLETE")

    # Our only independent VM witness is the two-instruction program
    # [ap] = 42, ap++ followed by RET. The evaluator checks the actual bytecode.
    code = json.loads(c.read_text())["bytecode"]
    ensure(len(code) == 3, "literal probe layout changed")
    image = ["0", *code, "7", "7", "42"]

    def witness(memory, steps=1, refusal=None):
        obj = {"format": "hc-execution/closed/v1",
               "casm_sha256": hashlib.sha256(c.read_bytes()).hexdigest(),
               "steps": steps, "memory": memory}
        return check("run", paths("literal"), write_json(work / "run.json", obj), refusal=refusal)

    receipt = witness(image)
    ensure(receipt["scope"] == "closed-backend" and receipt["values"] == ["42"]
           and receipt["steps_including_ret"] == 2, "unexpected replay result")
    for index, value in ((1, "0"), (2, "41"), (3, "0"), (4, "6"), (5, "6"), (6, "41")):
        bad = image.copy()
        bad[index] = value
        witness(bad, refusal="OBL-AUTO-RUN")
    for wrong_count in (0, 2):
        witness(image, steps=wrong_count, refusal="OBL-AUTO-RUN")
    witness(image + ["0"], refusal="OBL-AUTO-RUN")
    witness(["1", *image[1:]], refusal="OBL-AUTO-RUN")
    # Exactly at the size limits the reader must still reach the semantic checks.
    witness(image, steps=4096, refusal="OBL-AUTO-RUN: invalid machine execution or step count")
    witness(image, steps=4097, refusal="OBL-AUTO-RUN: replay limit")
    witness(image + ["0"] * (65536 - len(image)), refusal="OBL-AUTO-RUN: noncanonical relocated image")
    witness(image + ["0"] * (65537 - len(image)), refusal="OBL-AUTO-RUN: replay limit")
    witness(image)
    malformed = work / "malformed.sierra.json"

    # A zero sign with nonzero limbs previously had two meanings. Exercise the
    # no-LIR artifact path too, holding the actual 42 bytecode and proof fixed.
    for value, reason in [([0, [42]], "noncanonical sign"), ([2, [42]], "noncanonical sign"),
                          ([1, []], "noncanonical sign"), ([1, [42, 0]], "redundant high limb"),
                          ([1, [2**32 + 42]], "oversized limb"), ([1, [42], 1], "invalid constant")]:
        literal = json.loads(s.read_text())
        arg, = [a for d in literal["type_declarations"] for a in d["long_id"]["generic_args"] if "Value" in a]
        arg["Value"] = value
        write_json(malformed, literal)
        for mode, extra in [("typed", []), ("run", [work / "run.json"])]:
            check(mode, (malformed, c, cert), *extra, refusal="OBL-SIERRA-FORMAT: " + reason)
        check("complete", (malformed, c, cert), refusal="OBL-SIERRA-FORMAT: " + reason)

    for mutation in ("id", "tag", "return", "target", "nominal"):
        doc = json.loads(paths("boolean")[0].read_text())
        if mutation == "id":
            doc["funcs"][0]["id"]["id"] = 2**64
        elif mutation == "tag":
            first = next(a for d in doc["type_declarations"] for a in d["long_id"]["generic_args"])
            first["Value"] = [1, [8]]
        elif mutation == "return":
            next(row for row in doc["statements"] if "Return" in row)["Invocation"] = {}
        elif mutation == "target":
            target = next(b["target"] for row in doc["statements"]
                          for b in row.get("Invocation", {}).get("branches", [])
                          if isinstance(b["target"], dict))
            target["Fallthrough"] = None
        else:
            label = next(a["UserType"] for d in doc["type_declarations"]
                         for a in d["long_id"]["generic_args"] if "UserType" in a)
            label["id"].append(0)
        check("typed", (write_json(malformed, doc), *paths("boolean")[1:]), refusal="OBL-SIERRA-FORMAT")

    for length, reason in ((0, "invalid code length"), (65533, "incomplete instruction list"),
                           (65534, "invalid code length")):
        changed = json.loads(c.read_text())
        changed.update(bytecode=[code[-1]] * length, instructions=[])
        bad = write_json(work / "length.casm.json", changed)
        check("run", (s, bad, cert), work / "run.json", refusal="OBL-AUTO-CASM: " + reason)
    for mutation in ("size", "empty", "word"):
        changed = json.loads(c.read_text())
        if mutation == "size":
            changed["instructions"][0]["size"] = 1
        elif mutation == "empty":
            changed["instructions"] = []
        else:
            changed["bytecode"][1] = "042"
        bad = write_json(work / "partition.casm.json", changed)
        check("run", (s, bad, cert), work / "run.json", refusal="OBL-AUTO-CASM")
    print(f"{len(PROGRAMS) - 1} typed native fixtures passed. Incorrect permissions, shared builder aliases, "
          "same-size and nominal type errors, unsupported "
          "types, out-of-range integers, zero field divisors, malformed integer and sum encodings, "
          "partial coverage, 6 bad CASM layouts and "
          "14 invalid VM witnesses were rejected.")


def main():
    if len(sys.argv) not in (3, 4):
        raise SystemExit("usage: python3 -I tools/check_automatic.py <hc-hs> <hc-check> [<hc>]")
    rust = Path(sys.argv[3]).resolve() if len(sys.argv) == 4 else ROOT / "rs/target/release/hc"
    with tempfile.TemporaryDirectory(prefix="hc-automatic-") as directory:
        exercise(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), rust, Path(directory))


if __name__ == "__main__":
    main()
