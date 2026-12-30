"""Reproduce the #163 historical hash comparison. Never grants a claim or changes the release policy.

--sequencer uses an existing Git object and a separate Python environment with the pinned cairo-lang.
--rpc uses read-only Ethereum JSON-RPC, with each call bound to one canonical block hash.
--finalized also checks for changes since the observation. See docs/spec/os-assumptions.md.
"""
import argparse
import ast
from importlib.metadata import version
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

SNAPSHOT = Path(__file__).resolve().parents[1] / "conformance/starknet-host/os-snapshot.json"
# Core proxy getters: implementation(), programHash(), aggregatorProgramHash().
GETTERS = {"implementation": "0x5c60da1b", "os": "0x8a9bf090", "aggregator_with_prefix": "0xeb27feeb"}
SOURCE = "crates/apollo_starknet_os_program/src"
PROVER = "crates/starknet_transaction_prover/resources"


def same(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label} differs ({actual} vs {expected}). Reopen the OS review.")


def rpc(url, method, params):
    data = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params)).encode()
    req = urllib.request.Request(url, data, {"Content-Type": "application/json", "User-Agent": "hairy-cairo-os-check/1"})
    with urllib.request.urlopen(req, timeout=35) as res:
        reply = json.load(res)
    if reply.get("id") != 1 or reply.get("result") is None or "error" in reply:
        raise ValueError(f"{method} failed. Need an archive endpoint with EIP-1898 support.")
    return reply["result"]


def compare_core(pin, call, *, finalized=False):
    same("chain", int(call("eth_chainId", []), 16), pin["chain_id"])
    tag = "finalized" if finalized else hex(pin["block"])
    block = call("eth_getBlockByNumber", [tag, False])
    height = int(block["number"], 16)
    if not finalized:
        same("height", height, pin["block"])
        same("block hash", block["hash"], pin["block_hash"])
        same("time", int(block["timestamp"], 16), pin["timestamp"])
    elif height < pin["block"]:
        raise ValueError("finalized height predates the snapshot")
    ref = {"blockHash": block["hash"], "requireCanonical": True}
    for key, selector in GETTERS.items():
        value = call("eth_call", [{"to": pin["proxy"], "data": selector}, ref])
        if not isinstance(value, str) or len(value) != 66 or not value.startswith("0x"):
            raise ValueError(f"invalid ABI word for {key}")
        same(key, value.lower(), f"{int(pin[key], 16):#066x}")
    print(f"Core getters match at Ethereum block {height} ({block['hash']})")
    return {"height": height, "hash": block["hash"]}


# Exact, program-relative, half-open slices. The name of a call site covers just
# the instructions at that site. It does not imply control-flow coverage.
SITES = {
    "get_ap": (0, 6),
    "assert_not_equal": (14, 20),
    "relocate_segment": (284, 286),
    "select_builtins": (1347, 1382),
    "validate_builtins": (1382, 1409),
    "names": (1454, 1474),
    "widths": (1474, 1494),
    "update_builtin_ptrs": (1501, 1529),
    "select_input_builtins": (2404, 2420),
    "cairo1": (6905, 6935),
    "cairo0_context": (8889, 8906),
    "cairo0": (8906, 8923),
    "main_exit": (16148, 16170),
}


def fragments():
    words = json.loads(SNAPSHOT.with_name("os-words.json").read_text())
    same("OS fragments", sorted(words), sorted(SITES))
    for name, (start, stop) in SITES.items():
        same(name + " length", len(words[name]), stop - start)
        yield name, start, [int(x, 16) for x in words[name]]


PRIME = 2**251 + 17 * 2**192 + 1
TRUST = Path(__file__).resolve().parents[1] / "spec/HairyCairoSpec/Trust"


def lean_words(module, name):
    source = (TRUST / f"{module}.lean").read_text()
    matches = re.findall(rf"^def {name} : List Int :=\s*(\[[^\]]+\])\s*$", source, re.M)
    same(f"{module}.{name} declaration count", len(matches), 1)
    return [word % PRIME for word in ast.literal_eval(matches[0])]


def check_lean_fragments():
    pinned = {key: words for key, _, words in fragments()}
    same("OsSelect.prefixWords", lean_words("OsSelect", "prefixWords"), pinned["update_builtin_ptrs"][:11])
    same("OsSelect.siteWords", lean_words("OsSelect", "siteWords"), pinned["cairo1"][:8])
    for key, module, name, start in [
        ("assert_not_equal", "OsExit", "neqWords", 0),
        ("relocate_segment", "OsExit", "relocateWords", 0),
        ("main_exit", "OsExit", "exitWords", 0),
        ("select_builtins", "OsSelect", "words", 0),
        ("select_input_builtins", "OsSelect", "inputWords", 0),
        ("names", "OsNames", "nameWords", 0),
        ("validate_builtins", "OsValidate", "words", 0),
        ("update_builtin_ptrs", "OsValidate", "updateWords", 11),
        ("widths", "OsValidate", "widthWords", 0),
        ("get_ap", "OsValidateFrame", "apWords", 0),
        ("cairo1", "OsValidateFrame", "frameWords", 8),
        ("cairo0_context", "OsLegacy", "contextWords", 0),
        ("cairo0", "OsValidateFrame", "legacyWords", 0),
    ]:
        same(f"{module}.{name}", lean_words(module, name), pinned[key][start:])


def check_words(data):
    check_lean_fragments()
    for name, start, words in fragments():
        for i, value in enumerate(words, start):
            same(f"{name} word {i}", data[i], value)


# Header order at main. The validation vector has a different order and length.
MAIN_BUILTINS = ["output", "pedersen", "range_check", "ecdsa", "bitwise", "ec_op",
                 "keccak", "poseidon", "range_check96", "add_mod", "mul_mod"]


def check_sites(program):
    same("main builtin slots", list(program.builtins), MAIN_BUILTINS)
    check_words(program.data)
    # Word offsets before relocation. These are spot checks, not proofs of control flow.
    for pc, target in [(1518, 1388), (6911, 2404), (6933, 1501), (8899, 1373),
                       (8921, 1501), (16150, 284), (16154, 14)]:
        same(f"call rel at {pc}", program.data[pc], 0x1104800180018000)
        same(f"destination at {pc}", (pc + program.data[pc + 1]) % program.prime, target)
    for pc, file, line in [(1384, "validate_builtins", 18), (6918, "execute_entry_point", 246),
                           (8906, "deprecated_execute_entry_point", 171), (16157, "os", 165)]:
        site = program.debug_info.instruction_locations[pc].inst
        same(f"source at {pc}", (Path(site.input_file.filename).name, site.start_line), (file + ".cairo", line))


def check_pie(resources, pin):
    """Negative control. The tag's ten-transfer prover example has a different program."""
    from starkware.cairo.bootloaders.hash_program import HashFunction, compute_program_hash_chain
    from starkware.cairo.lang.vm.cairo_pie import CairoPie
    from starkware.cairo.lang.vm.relocatable import RelocatableValue

    with (resources / "cairo_pie_10_transfers.zip").open("rb") as stream:
        pie = CairoPie.from_file(stream)
        pie.run_validity_checks()
    facts = json.loads((resources / "proof_facts_10_transfers.json").read_text())
    program = compute_program_hash_chain(pie.metadata.program, HashFunction.BLAKE)
    same("prover fixture", program, int(facts[2], 16))
    output = pie.metadata.builtin_segments["output"]
    same("prover output length", output.size, len(facts) - 3)
    for i, word in enumerate(facts[3:]):
        same(f"output {i}", pie.memory[RelocatableValue(output.index, i)], int(word, 16))
    if program == int(pin["os"], 16):
        raise ValueError("expected the prover fixture to have a different OS program")
    print(f"Excluded ten-transfer fixture: {program:#066x} differs from the pinned OS")


def rebuild(pin, repo):
    # Optional upstream tools live outside the gate's Python environment.
    same("cairo-lang", version("cairo-lang"), pin["cairo_lang"])
    from starkware.cairo.bootloaders.aggregator_utils import add_aggregator_prefix
    from starkware.cairo.bootloaders.hash_program import HashFunction, compute_program_hash_chain
    from starkware.cairo.lang.compiler.program import Program

    # Compile a fresh export, so untracked files in the caller's checkout cannot supply imports.
    tree = subprocess.check_output(["git", "--no-replace-objects", "-C", repo, "archive", pin["sequencer"], SOURCE, PROVER])
    with tempfile.TemporaryDirectory() as tmp:
        with tarfile.open(fileobj=io.BytesIO(tree)) as archive:
            archive.extractall(tmp, filter="data")
        check_pie(Path(tmp) / PROVER, pin)
        src = Path(tmp) / SOURCE
        hashes = json.loads((src / "program_hash.json").read_text())
        root = src / "cairo"
        for key, entry in [("os", "os/os.cairo"), ("aggregator", "aggregator/main.cairo")]:
            main = root / "starkware/starknet/core" / entry
            raw = subprocess.check_output([sys.executable, "-I", "-m", "starkware.cairo.lang.compiler.cairo_compile",
                                           main, "--debug_info_with_source", "--cairo_path", root],
                                          cwd=tmp, env={**os.environ, "CAIRO_PATH": ""})
            program = Program.Schema().loads(raw.decode())
            digest = compute_program_hash_chain(program, HashFunction.BLAKE)
            same(key, digest, int(pin[key], 16))
            same(f"upstream {key}", digest, int(hashes[key], 16))
            print(f"{key}: {len(program.data)} words, main {program.main}, {digest:#066x}")
            if key == "os":
                check_sites(program)
            else:
                prefixed = add_aggregator_prefix(digest, HashFunction.BLAKE)
                same("aggregator with prefix", prefixed, int(pin["aggregator_with_prefix"], 16))
                same("upstream aggregator with prefix", prefixed, int(hashes["aggregator_with_prefix"], 16))
                print(f"aggregator with prefix: {prefixed:#066x}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sequencer", type=Path, help="local sequencer Git repository")
    parser.add_argument("--rpc", action="append", help="Ethereum archive URL, repeat for another source")
    parser.add_argument("--finalized", action="store_true", help="also compare the latest finalized Core getters")
    args = parser.parse_args()
    if not (args.sequencer or args.rpc) or (args.finalized and not args.rpc):
        parser.error("give --sequencer or --rpc, and use --finalized only with --rpc")
    pin = json.loads(SNAPSHOT.read_text())
    if args.sequencer:
        rebuild(pin, args.sequencer)
    for url in args.rpc or []:
        def call(method, params):
            return rpc(url, method, params)
        compare_core(pin, call)
        if args.finalized:
            compare_core(pin, call, finalized=True)
    print("Hash comparison only. OS behavior, bootloader and proof system remain unverified.")


if __name__ == "__main__":
    main()
