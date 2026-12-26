"""Test the answers about class files that somebody else made.

`hc verify --class` says whether a contract class is the original one with the verified program in it.
`hc certify --casm` says whether a compiled class is the code that was certified. Each forgery changes
one part of such a file, and the command has to refuse it and to name that part. Run after building hc,
hc-oracle, hc-hs and hc-check.
"""

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import ERROR, FINDING, UNKNOWN, envelope  # noqa: E402
from check_sierra_traces import require  # noqa: E402

SOURCE = """
#[feature("corelib-internal-use")]
use core::starknet::SyscallResultTrait;
#[feature("corelib-internal-use")]
use core::starknet::syscalls::{storage_read_syscall, storage_write_syscall};
fn number(ref data: Span<felt252>) -> u256 { Serde::deserialize(ref data).expect('bad input') }
fn fee(amount: u256) -> u256 { amount * 30 / 10000 }

fn quote(mut data: Span<felt252>) -> Span<felt252> {
    core::gas::withdraw_gas().expect('Out of gas');
    let amount = number(ref data);
    assert(data.is_empty(), 'too long');
    let rest = amount - fee(amount);
    let bonus = storage_read_syscall(0, 2.try_into().unwrap()).unwrap_syscall();
    array![rest.low.into() + bonus, rest.high.into()].span()
}
fn pay(mut data: Span<felt252>) -> Span<felt252> {
    core::gas::withdraw_gas().expect('Out of gas');
    let taken = fee(number(ref data));
    let key = 1.try_into().unwrap();
    let old = storage_read_syscall(0, key).unwrap_syscall();
    storage_write_syscall(0, key, old + taken.low.into()).unwrap_syscall();
    array![].span()
}
"""
ABI = [{"type": "function", "name": "quote", "inputs": [{"name": "amount", "type": "core::integer::u256"}],
        "outputs": [{"type": "core::integer::u256"}], "state_mutability": "view"},
       {"type": "function", "name": "pay", "inputs": [{"name": "amount", "type": "core::integer::u256"}],
        "outputs": [], "state_mutability": "external"}]


class Tools:
    def __init__(self, args, tmp):
        self.args, self.tmp = args, tmp
        self.env = {**os.environ, "HC_ORACLE": str(args.oracle), "HC_CHECK": str(args.hc_check), "HC_HS": str(args.hs)}

    def run(self, *command, expect=0):
        done = subprocess.run([str(part) for part in command], capture_output=True, text=True, env=self.env,
                              timeout=1200, check=False)
        require(done.returncode == expect, f"{command[1]}: exit code {done.returncode}: {done.stderr}{done.stdout[-2000:]}")
        return done

    def save(self, name, value):
        path = self.tmp / name
        path.write_text(json.dumps(value))
        return path

    def original(self):
        """A class from a Cairo program with two entry points."""
        source, sierra = self.tmp / "c.cairo", self.tmp / "c.json"
        source.write_text(SOURCE)
        self.run(self.args.oracle, "compile", source, "-o", sierra)
        return self.pack(sierra, self.tmp / "old.contract_class.json")

    def pack(self, sierra, out):
        # In the order of their selectors, as the official library wants them.
        self.run(self.args.oracle, "class-pack", sierra, "--entry", "external:c::c::pay", "--entry",
                 "external:c::c::quote", "--abi", self.save("abi.json", ABI), "-o", out)
        return out


def check_versions(tools):
    """A class of an older Scarb goes through all steps and keeps its versions. A too old one stops at the first step."""
    # Cairo 2.18 writes `enum_match` for the operation that is `enum_match_v2` since Sierra 1.10.
    sierra = tools.tmp / "c18.json"
    sierra.write_text((tools.tmp / "c.json").read_text().replace("enum_match_v2", "enum_match"))
    source = json.loads(tools.pack(sierra, tools.tmp / "c18.contract_class.json").read_text())

    def versioned(name, *words):
        source["sierra_program"][:6] = words
        return tools.save(f"{name}.contract_class.json", source)

    words = ["0x1", "0x8", "0x0", "0x2", "0x12", "0x0"]
    older, bundle, new = versioned("older", *words), tools.tmp / "older", tools.tmp / "newer.contract_class.json"
    tools.run(tools.args.hc, "optimize", older, "--contract", "-o", bundle, "--require-rewrite")
    tools.run(tools.args.oracle, "class-repack", older, bundle / "program.sierra.json", "--pass-gas", "--compute", "-o", new)
    require(json.loads(new.read_text())["sierra_program"][:6] == words, "the new class names other versions")
    tools.run(tools.args.hc, "verify", bundle, "--against", older, "--contract", "--class", new)
    early = versioned("early", "0x1", "0x4", "0x0", "0x2", "0x5", "0x0")
    done = tools.run(tools.args.hc, "optimize", early, "--contract", "--json", "-o", tools.tmp / "early", expect=UNKNOWN)
    error = envelope(done.stdout, "error", UNKNOWN)
    require(error["code"] == "unsupported" and "Sierra 1.4.0 from Cairo 2.5.0" in error["reason"], f"{error}")
    require(not (tools.tmp / "early").exists(), "a bundle for a class that is too old")


def check_declared(tools, old):
    """The class that will be declared, against the bundle."""
    hc, bundle, new = tools.args.hc, tools.tmp / "bundle", tools.tmp / "new.contract_class.json"
    report = json.loads(tools.run(hc, "optimize", "--json", old, "--contract", "-o", bundle, "--require-rewrite").stdout)
    require(report["never_dearer"]["entries"] and "class" not in report, f"unexpected report {report}")
    tools.run(tools.args.oracle, "class-repack", old, bundle / "program.sierra.json", "--pass-gas", "--compute", "-o", new)
    verify = [hc, "verify", bundle, "--against", old, "--contract"]
    # Without the class file the answer says that nobody looked at it.
    require(json.loads(tools.run(*verify, "--json").stdout)["class"] == "not compared", "a class that was not given")
    found = json.loads(tools.run(*verify, "--json", "--class", new).stdout)["class"]
    require(found["basis"] == "compared" and "entry points" in found["equal"], f"unexpected answer {found}")
    require(found["file_sha256"] == hashlib.sha256(new.read_bytes()).hexdigest(), f"another file: {found}")
    require(found["class_hash"] == tools.run(tools.args.oracle, "class-hash", new).stdout.strip(), f"class hash: {found}")

    good, before = json.loads(new.read_text()), json.loads(old.read_text())

    def swapped(value):
        first, second = value["entry_points_by_type"]["EXTERNAL"]
        first["function_idx"], second["function_idx"] = second["function_idx"], first["function_idx"]

    def moved(value):
        points = value["entry_points_by_type"]
        points["L1_HANDLER"].append(points["EXTERNAL"].pop())

    edits = {
        "another program than the bundle": lambda v: v.update(sierra_program=before["sierra_program"]),
        "other entry points than the original class": swapped,
        "class: l1-handler 0x": moved,
        "another ABI": lambda v: v["abi"][0].update(name="price"),
        "other versions": lambda v: v["sierra_program"].__setitem__(1, "0x6"),
    }
    for reason, edit in edits.items():
        value = copy.deepcopy(good)
        edit(value)
        done = tools.run(*verify, "--class", tools.save("bad.contract_class.json", value), expect=FINDING)
        require(reason in done.stderr and not done.stdout, f"expected `{reason}`: {done.stderr}{done.stdout}")
    # An entry point of an unknown kind would not be looked at, so no command works on such a class.
    value = copy.deepcopy(before)
    value["entry_points_by_type"]["VIEW"] = [value["entry_points_by_type"]["EXTERNAL"].pop()]
    view, out = tools.save("view.contract_class.json", value), tools.tmp / "view"
    optimize = [hc, "optimize", view, "--contract", "-o", out]
    against = [hc, "verify", bundle, "--against", view, "--contract"]
    repack = [tools.args.oracle, "class-repack", view, bundle / "program.sierra.json", "--pass-gas", "--compute", "-o", out]
    lower = [tools.args.oracle, "class-casm", view, "-o", out]
    for command, code in ((optimize, ERROR), (against, ERROR), (repack, 1), (lower, 1)):
        done = tools.run(*command, expect=code)
        require('unknown kind "VIEW"' in done.stderr and not out.exists(), f"an unknown kind of entry point: {done}")
    # The ABI counts as a value, and the network gives it as text.
    text = {**good, "abi": json.dumps(good["abi"])}
    tools.run(*verify, "--class", tools.save("text.contract_class.json", text))
    # A Sierra program alone has no selectors to compare with. It still verifies the bundle.
    tools.run(tools.args.oracle, "class-inputs", old, "-o", tools.tmp / "inputs")
    plain = [hc, "verify", bundle, "--against", tools.tmp / "inputs/input.sierra.json", "--contract",
             "--entry-costs", tools.tmp / "inputs/input.entries.json"]
    require(json.loads(tools.run(*plain, "--json").stdout)["class"] == "not compared", "a Sierra program has no class")
    require("needs the original contract class" in tools.run(*plain, "--class", new, expect=ERROR).stderr, "no original class")
    # Another original does not fit the bundle.
    tools.run(hc, "verify", bundle, "--against", new, "--contract", expect=FINDING)
    return new, len(edits)


def check_compiled(tools, path):
    """A compiled class, against the code that hc certified."""
    hc, code = tools.args.hc, tools.tmp / "new.compiled_contract_class.json"
    tools.run(tools.args.oracle, "class-casm", path, "-o", code)
    good = json.loads(code.read_text())
    certify = [hc, "certify", path, "--json", "--casm"]

    def answer(file, expect):
        report = json.loads(tools.run(*certify, file, expect=expect).stdout)
        return report, next(c for c in report["units"][0]["checks"] if c["id"] == "compiled-class")

    report, check = answer(code, 0)
    require(check["status"] == "accepted" and check["receipt"]["evidence"] == "compared" and not check["claims"], f"{check}")
    require("hints" in check["receipt"]["not_compared"], f"the hints are not mentioned: {check}")
    require(any("hints of the compiled class" in gap for gap in report["not_covered"]), f"{report['not_covered']}")
    out = tools.run(hc, "certify", path, "--casm", code).stdout
    require("has the certified bytecode, entry points and segment lengths" in " ".join(out.split()), out)
    # The report names the hash that the network has for this code, also without the file.
    hashes = json.loads(tools.run(tools.args.oracle, "compiled-class-hash", code).stdout)
    known = report["units"][0]["compiled_class_hash"]
    require(known["basis"] == "compared" and {k: known[k] for k in hashes} == hashes and len(set(hashes.values())) == 2
            and check["receipt"]["compiled_class_hash"] == hashes, f"compiled class hash: {known}")
    require(all(hash_ in out for hash_ in hashes.values()), out)
    require(hashlib.sha256(code.read_bytes()).hexdigest() in out, f"no digest of the file: {out}")

    def word(value):
        at = value["bytecode"].index("0x208b7fff7fff7ffe")
        value["bytecode"][at] = "0x208b7fff7fff7ffd"

    def point(value):
        return value["entry_points_by_type"]["EXTERNAL"][0]

    edits = {
        "of the bytecode is 0x208b7fff7fff7ffd, and the certified code has 0x208b7fff7fff7ffe": word,
        "and the certified code has": lambda v: v["bytecode"].append("0x0"),
        "does not have the entry point external": lambda v: point(v).update(offset=point(v)["offset"] + 1),
        "with builtins []": lambda v: point(v).update(builtins=[]),
        "lacks the entry point external": lambda v: v["entry_points_by_type"]["EXTERNAL"].pop(),
        # These have the same code, but the network has another hash for them, or they are no class.
        "entry points are in another order": lambda v: v["entry_points_by_type"]["EXTERNAL"].reverse(),
        f"and not {hashes['blake2s']}": lambda v: v.update(bytecode_segment_lengths=[len(v["bytecode"])]),
        "do not add up to its": lambda v: v.update(bytecode_segment_lengths=[1, 2, 3]),
    }
    for reason, edit in edits.items():
        value = copy.deepcopy(good)
        edit(value)
        report, check = answer(tools.save("bad.casm.json", value), 1)
        require(report["result"] == "not-certified" and check["status"] == "refused", f"`{reason}`: {report['result']}")
        require(reason in check["reason"] and reason in " ".join(report["reasons"]), f"expected `{reason}`: {check['reason']}")
    # No hash covers the hints and the version.
    report, check = answer(tools.save("hints.casm.json", {**good, "hints": [], "compiler_version": "9.9.9"}), 0)
    # Other programs read these two lists as a whole. What the class of the official compiler adds is in its own field.
    receipt = check["receipt"]
    require((receipt["equal"], receipt["not_compared"]) == (["bytecode", "entry points"], ["hints", "segment lengths"]),
            f"{receipt}")
    require(receipt["official_class"] == {"segment_lengths": "equal", "compiler_version": "not compared"}, f"{receipt}")
    # A different spelling of a field element is allowed, a different integer is not.
    first = int(good["bytecode"][0], 16)
    prime = int(good["prime"], 16)

    def replace_first(word):
        return json.dumps({**good, "bytecode": [word, *good["bytecode"][1:]]})

    other = tools.tmp / "malformed.casm.json"
    other.write_text(replace_first(f"0x00{first:X}"))
    answer(other, 0)
    original = json.dumps(good)
    external = json.dumps(point(good))
    duplicate = external.replace('"offset":', r'"o\u0066fset": 91, "offset":', 1)
    repeated = copy.deepcopy(good)
    repeated["entry_points_by_type"]["EXTERNAL"].append(repeated["entry_points_by_type"]["EXTERNAL"][-1])
    malformed = [
        ("bytecode[0]", replace_first(hex(first + prime))),
        ("bytecode[0]", replace_first(str(first - prime))),
        ("prime", json.dumps({**good, "prime": "0x5"})),
        ("prime", json.dumps({**good, "prime": "0x65"})),
        ("repeated external selector", json.dumps(repeated)),
        ("duplicate JSON key at bytecode", '{"bytecode":["0x0"],' + original[1:]),
        ("entry_points_by_type.EXTERNAL[0].offset", original.replace(external, duplicate, 1)),
    ]
    for reason, text in malformed:
        other.write_text(text)
        error = json.loads(tools.run(*certify, other, expect=ERROR).stdout)
        require(error["code"] == "usage" and reason in error["reasons"][0] and not error["claims"], f"{error}")
    # Another kind of file gives no answer at all.
    report = json.loads(tools.run(*certify, path, expect=2).stdout)
    require(report["code"] == "usage" and "not a compiled class" in report["reasons"][0], f"{report['reasons']}")
    source = tools.tmp / "main.cairo"
    source.write_text("fn main() -> felt252 { 1 }\n")
    report = json.loads(tools.run(hc, "certify", source, "--json", "--casm", code, expect=2).stdout)
    require(report["code"] == "usage" and "--casm needs a contract class" in report["reasons"][0], f"{report['reasons']}")
    # Without the file the report says that nobody compared one.
    report = json.loads(tools.run(hc, "certify", path, "--json").stdout)
    require(any("If it has the compiled class hash above" in gap for gap in report["not_covered"]), f"{report['not_covered']}")
    require(report["units"][0]["compiled_class_hash"] == known, "the hash needs a file")
    require(report["input"]["identity"]["file_sha256"] == hashlib.sha256(path.read_bytes()).hexdigest(), "another file")
    names = [p["name"] for p in report["programs"] if p["sha256"]]
    require(names == ["hc", "hc-check", "hc-oracle"], f"programs without a digest: {report['programs']}")
    require({e["name"] for e in report["units"][0]["entry_points"]} == {"quote", "pay"}, "names of entry points")
    return len(edits) + len(malformed)


def check_names(tools, path):
    """A false name in the class is not a name in the report. The ABI can be text or absent."""
    value = json.loads(path.read_text())
    lie = [[n, "c::c::view" if name.endswith("::pay") else name]
           for n, name in value["sierra_program_debug_info"]["user_func_names"]]
    for abi in (None, json.dumps(value["abi"])):
        bad = {**value, "abi": abi, "sierra_program_debug_info": {**value["sierra_program_debug_info"], "user_func_names": lie}}
        file = tools.save("lie.contract_class.json", bad)
        report = json.loads(tools.run(tools.args.hc, "certify", file, "--json").stdout)
        row = next(e for e in report["units"][0]["entry_points"] if e["false_name"])
        require(row["false_name"] == "view" and row["name"] == (None if abi is None else "pay"), f"a false name: {row}")
        hash_ = report["input"]["identity"]["class_hash"]
        require((hash_ is None) == (abi is None), f"a class hash without an ABI: {hash_}")
        out = tools.run(tools.args.hc, "certify", file).stdout
        require("the class calls it view, but that name has another selector" in " ".join(out.split()), out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("hc", "oracle", "hs", "hc_check"):
        parser.add_argument(name, type=lambda p: Path(p).resolve(strict=True))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-class-files-") as tmp:
        tools = Tools(args, Path(tmp).resolve())
        old = tools.original()
        check_versions(tools)
        new, declared = check_declared(tools, old)
        compiled = check_compiled(tools, new)
        check_names(tools, old)
    print(f"Class files: a declared and a compiled class accepted, {declared} and {compiled} forgeries refused")


if __name__ == "__main__":
    main()
