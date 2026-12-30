"""Compare the selected CPU's seven periodic column programs with cairo-lang constants.

Only the compiler's observed Yul form and Cairo's straight-line form are supported.
This checks public constants and sample outputs. No proof or builtin semantics are assumed.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_os_binding import (BINDING, CPU_SLOTS, P, compare_runtime, digest, packed,  # noqa: E402
                              require, rpc, same, words)

SOURCE = "src/starkware/cairo/stark_verifier/air/layouts/recursive_with_poseidon/periodic_columns.cairo"
COLUMNS = {
    "pedersenPointsX": ("pedersen_x", 512),
    "pedersenPointsY": ("pedersen_y", 512),
    "poseidonPoseidonFullRoundKey0": ("poseidon__poseidon__full_round_key0", 8),
    "poseidonPoseidonFullRoundKey1": ("poseidon__poseidon__full_round_key1", 8),
    "poseidonPoseidonFullRoundKey2": ("poseidon__poseidon__full_round_key2", 8),
    "poseidonPoseidonPartialRoundKey0": ("poseidon__poseidon__partial_round_key0", 64),
    "poseidonPoseidonPartialRoundKey1": ("poseidon__poseidon__partial_round_key1", 32),
}
POINTS = (0, 1, 2, P-1)


def cairo_coefficients(source, name):
    header = "func eval_" + name + "(point: felt) -> (res: felt) {"
    same(name + " definition count", source.count(header), 1)
    body, close, _ = source.split(header)[1].partition("\n}")
    lines = [line.strip() for line in body.splitlines() if line.strip()]
    require(close and len(lines) >= 3 and lines[0] == "let res = 0;" and lines[-1] == "return (res=res);",
            "unrecognized Cairo column")
    terms = []
    for line in lines[1:-1]:
        step = re.fullmatch(r"tempvar res = res \* point \+ \((0x[0-9a-f]+)\);", line)
        require(step is not None, "unexpected Cairo step")
        terms.append(int(step[1], 16))
    return terms


def yul_coefficients(node):
    """Read nested add(c, mulmod(previous, x, PRIME)) in execution order."""
    def args(call, name, arity):
        require(call["nodeType"] == "YulFunctionCall" and call["functionName"]["name"] == name and
                len(call["arguments"]) == arity, "unexpected Yul operation")
        return call["arguments"]

    def identifier(ref, name):
        require(ref["nodeType"] == "YulIdentifier" and ref["name"] == name, "unexpected Yul operand")

    terms = []
    for row in node["statements"]:
        require(row["nodeType"] == "YulAssignment" and len(row["variableNames"]) == 1, "Yul statement")
        identifier(row["variableNames"][0], "result")
        expr, group = row["value"], []
        while expr["nodeType"] != "YulIdentifier":
            term, mul = args(expr, "add", 2)
            require(term["nodeType"] == "YulLiteral" and term["kind"] == "number", "nonliteral coefficient")
            group.append(int(term["value"], 0))
            expr, x, prime = args(mul, "mulmod", 3)
            identifier(x, "x")
            identifier(prime, "PRIME")
        identifier(expr, "result")
        require(group, "empty Yul group")
        terms.extend(reversed(group))
    return terms


def solc_coefficients(tree, name):
    contract, = [d for d in tree["nodes"] if d["nodeType"] == "ContractDefinition" and d["name"] == name]
    compute, = [f for f in contract["nodes"] if f["nodeType"] == "FunctionDefinition" and f["name"] == "compute"]
    same("argument", [v["name"] for v in compute["parameters"]["parameters"]], ["x"])
    same("output", [v["name"] for v in compute["returnParameters"]["parameters"]], ["result"])
    same("mutability", compute["stateMutability"], "pure")
    initial, asm, ret = compute["body"]["statements"]
    same("compute body", [s["nodeType"] for s in (initial, asm, ret)],
         ["VariableDeclarationStatement", "InlineAssembly", "Return"])
    same("modulus variable", [v["name"] for v in initial["declarations"]], ["PRIME"])
    same("modulus", int(initial["initialValue"]["value"], 0), P)
    result = ret["expression"]
    same("reduction", (result["operator"], result["leftExpression"]["name"], result["rightExpression"]["name"]),
         ("%", "result", "PRIME"))
    return yul_coefficients(asm["AST"])


def recompile(directory, link):
    record = json.loads((directory / (link["address"] + ".json")).read_text())
    same("address", record["address"].lower(), link["address"])
    same("Sourcify match", record["matchId"], link["column"]["match"])
    chain = bytes.fromhex(record["runtimeBytecode"]["onchainBytecode"][2:])
    same("deployed runtime", digest(chain), link["keccak_runtime"])
    source = record["stdJsonInput"]
    same("source", digest(json.dumps(source, sort_keys=True).encode()), link["column"]["solidity_input"])
    file, name = record["compilation"]["fullyQualifiedName"].split(":")
    source["settings"]["outputSelection"] = {file: {name: ["evm.deployedBytecode"], "": ["ast"]}}
    with tempfile.TemporaryDirectory() as tmp:
        result = json.loads(subprocess.check_output([directory.resolve() / "0.6.12", "--standard-json"],
                                                    cwd=tmp, input=json.dumps(source).encode()))
    compare_runtime(result["contracts"][file][name]["evm"]["deployedBytecode"], chain, {})
    return solc_coefficients(result["sources"][file]["ast"], name)


def evaluate(terms, point):
    result = 0
    for c in terms:
        result = (result * point + c) % P
    return result


def check_rpc(url, pin, tables):
    block = {"blockHash": pin["registration"]["blockHash"], "requireCanonical": True}
    same("Ethereum mainnet", int(rpc(url, "eth_chainId", []), 16), 1)
    selector = digest(b"compute(uint256)")[:10]

    def column(key):
        link = pin["cpu_contracts"][key]
        address = link["address"]
        target = rpc(url, "eth_getStorageAt", [pin["addresses"]["cpu"], hex(CPU_SLOTS.index(key)), block])
        same(key + " address", int(target, 16), int(address, 16))
        code = rpc(url, "eth_getCode", [address, block])
        same(key + " runtime", digest(bytes.fromhex(code[2:])), link["keccak_runtime"])
        for point in POINTS:
            call = {"to": address, "data": selector + packed([point]).hex()}
            actual = words(rpc(url, "eth_call", [call, block]))
            same(f"{key} compute({point})", actual, [evaluate(tables[key], point)])

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(column, COLUMNS))
    print(f"Matched {len(COLUMNS)*len(POINTS)} public column evaluations at registration.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cairo-lang", required=True, type=Path, help="repository containing the loader revision")
    parser.add_argument("--solc-dir", type=Path, help="local solc 0.6.12 and seven Sourcify JSON records")
    parser.add_argument("--rpc", action="append", help="Ethereum archive endpoint")
    args = parser.parse_args()
    pin = json.loads(BINDING.read_text())
    source = subprocess.check_output(["git", "--no-replace-objects", "-C", args.cairo_lang, "cat-file", "blob",
                                      pin["loader_source"] + ":" + SOURCE], text=True)
    same("CPU periodic slots", tuple(COLUMNS), CPU_SLOTS[1:8])
    tables = {}
    for key, (name, size) in COLUMNS.items():
        link = pin["cpu_contracts"][key]
        terms = tables[key] = cairo_coefficients(source, name)
        same(key + " count", len(terms), size)
        same(key + " pinned count", link["column"]["terms"], size)
        # Each Yul add combines a coefficient with a reduced product, so it fits in 256 bits.
        require(2*P < 2**256 and all(0 <= c < P for c in terms), "column coefficient bound")
        same(key + " coefficient digest", digest(packed(terms)), link["column"]["keccak_terms"])
        if args.solc_dir:
            require(recompile(args.solc_dir, link) == terms, key + " compiled coefficient mismatch")
    print(f"Matched {sum(map(len, tables.values()))} Cairo coefficients with the pin" +
          (" and seven recompiled Solidity programs." if args.solc_dir else "."))
    for url in args.rpc or []:
        check_rpc(url, pin, tables)
    print("Periodic columns only. The CPU constraints and Lean builtin functions need separate justification.")


if __name__ == "__main__":
    main()
