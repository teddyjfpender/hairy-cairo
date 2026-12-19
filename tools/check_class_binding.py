#!/usr/bin/env python3
"""Bind a reviewed Sierra class and a compiled class to a fresh metered Lean check.

Without class arguments, replay the entire pinned offline fixture profile and
exercise rejection controls. With explicit inputs, the caller selects an
approved class and an evidence directory independently of the submitted pair.
A previous report can only be compared after replay.
"""
from __future__ import annotations

import argparse
from copy import deepcopy
from dataclasses import dataclass, replace
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402


FORMAT = "hc-class-binding/v1"
PRIME = 2**251 + 17 * 2**192 + 1
KINDS = ("EXTERNAL", "L1_HANDLER", "CONSTRUCTOR")
BUILTINS = {
    "Pedersen": "pedersen", "RangeCheck": "range_check", "Bitwise": "bitwise",
    "EcOp": "ec_op", "Poseidon": "poseidon", "SegmentArena": "segment_arena",
    "RangeCheck96": "range_check96", "AddMod": "add_mod", "MulMod": "mul_mod",
}
ARTIFACTS = {
    "sierra": "input.sierra.json", "entries": "input.entries.json", "costs": "gas-costs.json",
    "casm": "casm.json", "meta": "gas-meta.json", "certificate": "cert.json",
}
SOURCE = {"contract_class_version", "sierra_program", "sierra_program_debug_info",
          "entry_points_by_type", "abi"}
PACKAGE = {"prime", "compiler_version", "bytecode", "bytecode_segment_lengths",
           "hints", "entry_points_by_type"}


class Rejected(ValueError):
    """A binding failure with a stable stage for the negative controls."""


class CommandFailure(Rejected):
    def __init__(self, cmd, result):
        self.command = cmd[1]
        self.status = result.returncode
        self.detail = result.stderr.decode(errors="replace")[:300]
        super().__init__(f"{Path(cmd[0]).name} {self.command} failed {self.detail}")


def require(ok, stage):
    if not ok:
        raise Rejected(stage)


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "duplicate JSON key")
        out[key] = value
    return out


def bad_number(_):
    raise Rejected("non-integral JSON number")


def decode(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique_object,
                      parse_float=bad_number, parse_constant=bad_number)


def canonical(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True, allow_nan=False).encode()


def same(left, right, stage):
    # Python's ordinary equality conflates booleans and integers.
    require(canonical(left) == canonical(right), stage)


def digest(blob):
    return sha256(blob).hexdigest()


def field(text, stage):
    require(isinstance(text, str) and re.fullmatch(r"0x(?:0|[1-9a-f][0-9a-f]{0,62})", text), stage)
    value = int(text, 16)
    require(value < PRIME, stage)
    return value


def run(*cmd):
    result = subprocess.run(cmd, capture_output=True, timeout=360)
    if result.returncode:
        raise CommandFailure(cmd, result)
    return result.stdout


def abi_selectors(oracle, work, abi):
    """Use the pinned Sierra assembler's named UserType IDs (masked Keccak)
    as a second encoding path from ABI names, independent of entry tables."""
    kinds = {"function": "EXTERNAL", "constructor": "CONSTRUCTOR", "l1_handler": "L1_HANDLER"}
    entries = []
    for row in abi:
        items = row["items"] if row["type"] == "interface" else [row]
        for item in items:
            if item["type"] in kinds:
                name = item["name"]
                require(re.fullmatch("[A-Za-z_][A-Za-z0-9_]*", name), "ABI entry name")
                entries.append((kinds[item["type"]], name))
    require(entries and len(set(entries)) == len(entries), "ABI entry set")
    source = work / "selectors.sierra"
    output = work / "selectors.json"
    source.write_text("".join(f"type Selector{i} = Struct<ut@{name}>;\n"
                              for i, (_, name) in enumerate(entries)))
    run(oracle, "assemble", source, "-o", output)
    declarations = decode(output.read_bytes())["type_declarations"]
    names = {}
    for (kind, name), declaration in zip(entries, declarations, strict=True):
        arg = declaration["long_id"]["generic_args"][0]["UserType"]
        require(arg["debug_name"] == name, "ABI selector name")
        value = sum(part << (32 * i) for i, part in enumerate(arg["id"]))
        key = (kind, hex(value))
        require(0 <= value < 2**250 and key not in names, "ABI selector uniqueness")
        names[key] = name
    return names


@dataclass
class Reference:
    approved: bytes
    selectors: dict
    wrapper: dict
    artifacts: dict[str, bytes]


def reference(args, approved, work):
    """Derive the expected wrapper, entry budgets and lowering from approved bytes only."""
    original = decode(approved)
    require(set(original) == SOURCE and original["contract_class_version"] == "0.1.0",
            "original class format")
    require(original["sierra_program"], "empty Sierra")
    for word in original["sierra_program"]:
        field(word, "Sierra field encoding")
    names = abi_selectors(args.oracle, work, original["abi"])
    source = work / "approved.contract_class.json"
    source.write_bytes(approved)
    data = work / "decoded"
    run(args.oracle, "class-inputs", source, "-o", data)
    paths = {k: data / filename for k, filename in ARTIFACTS.items()}
    repacked = work / "repacked.json"
    run(args.oracle, "class-repack", source, paths["sierra"], "-o", repacked)
    # Repacking intentionally clears debug data. The original bytes, including
    # debug positions and names, are compared in full to the candidate later.
    same(decode(repacked.read_bytes()), dict(original, sierra_program_debug_info=None),
         "Sierra round trip")
    compiled = work / "wrapper.json"
    run(args.oracle, "class-casm", source, "-o", compiled)
    wrapper = decode(compiled.read_bytes())
    require(set(wrapper) == PACKAGE, "reference wrapper format")
    for label, command in (("costs", "gas-costs"), ("casm", "casm"),
                           ("meta", "gas-meta"), ("certificate", "cert")):
        options = ["--claims", "registry"] if command == "cert" else []
        run(args.oracle, command, paths["sierra"], "--entry-costs", paths["entries"],
            *options, "-o", paths[label])
    return Reference(approved, names, wrapper, {k: p.read_bytes() for k, p in paths.items()})


def verify(checker, evidence):
    """The checker sees snapshots of the exact bytes hashed in the report."""
    with tempfile.TemporaryDirectory(prefix="hc-binding-proof-") as folder:
        files = {k: Path(folder) / name for k, name in ARTIFACTS.items()}
        for role, file in files.items():
            file.write_bytes(evidence[role])
        verdict = decode(run(checker, "sierra-casm-complete", files["sierra"], files["casm"],
                             files["certificate"], "--meta", files["meta"],
                             "--costs", files["costs"], "--json"))
    require(verdict["format"] == "hc-check/sierra-casm/v1" and verdict["kernel"] is True
            and verdict["scope"] == "complete" and verdict["mode"] == "metered",
            "fresh complete metered receipt")
    require(isinstance(verdict["proof_scopes"], dict) and
            all(type(count) is int and count >= 0 for count in verdict["proof_scopes"].values()),
            "receipt proof scopes")
    for key in ("sierra", "casm", "certificate", "meta", "costs"):
        require(verdict[key + "_sha256"] == digest(evidence[key]), "receipt " + key)
    return verdict


def rendered_hints(instructions):
    """Recover each original Python hint body, preserving multiline whitespace."""
    rows = []
    for ins in instructions:
        text = ins["text"]
        hints = []
        while text.startswith("%{"):
            body, close, text = text[2:].partition("%}\n")
            require(close, "unterminated hint")
            if body.startswith(" ") and body.endswith(" "):
                body = body[1:-1]
            hints.append(body)
        require(len(hints) == len(ins["hints"]), "instruction hint count")
        if hints:
            rows.append([ins["pc"], hints])
    return rows


def entry_bindings(source, compiled, names, evidence):
    sierra, cert = evidence["sierra"], evidence["certificate"]
    instructions = {inst["pc"] for inst in evidence["casm"]["instructions"]}
    types = {t["id"]["id"]: t["long_id"]["generic_id"] for t in sierra["type_declarations"]}
    src, dst = source["entry_points_by_type"], compiled["entry_points_by_type"]
    require(set(src) == set(dst) == set(KINDS), "entry kinds")
    rows, budgets, found = [], {}, set()
    for kind in KINDS:
        last = -1
        require(len(src[kind]) == len(dst[kind]), "entry count")
        for point, target in zip(src[kind], dst[kind], strict=True):
            require(set(point) == {"selector", "function_idx"} and
                    set(target) == {"selector", "offset", "builtins"}, "entry structure")
            selector = point["selector"]
            number = field(selector, "selector encoding")
            require(last < number and (kind, selector) in names, "ABI selector")
            last = number
            found.add((kind, selector))
            require(selector == target["selector"], "compiled selector")
            index = point["function_idx"]
            require(type(index) is int and 0 <= index < len(sierra["funcs"]), "entry function")
            function = sierra["funcs"][index]
            statement = function["entry_point"]
            require(type(statement) is int and 0 <= statement < len(sierra["statements"]), "entry statement")
            offset = target["offset"]
            require(type(offset) is int and offset in instructions, "entry instruction")
            same(offset, cert["functions"][index]["entry_pc"], "function offset")
            same(offset, cert["statements"][statement]["pc"], "statement offset")
            sig = function["signature"]
            same(sig["param_types"][:-1], sig["ret_types"][:-1], "entry builtin signature")
            implicit = [types[item["id"]] for item in sig["param_types"][:-1]]
            require(implicit[-2:] == ["GasBuiltin", "System"], "entry gas and system")
            order = [name for name in BUILTINS if name in implicit[:-2]]
            require(order == implicit[:-2], "entry builtins")
            same(target["builtins"], [BUILTINS[key] for key in order], "builtin layout")
            budgets[statement] = 10000
            rows.append({"name": names[kind, selector], "kind": kind, "selector": selector,
                         "function_idx": index, "statement": statement, "offset": offset,
                         "builtins": target["builtins"]})
    require(found == set(names), "unbound ABI entry")
    same(evidence["entries"], {str(k): v for k, v in budgets.items()}, "decoded entry costs")
    same(evidence["costs"]["entry_costs"],
         [{"statement": k, "cost": v} for k, v in sorted(budgets.items())], "metered entry costs")
    return rows


def bind(args, ref, candidate, compiled, evidence):
    """No cached success path. Check exact packaging, then require the fresh proof."""
    original, source, package = decode(ref.approved), decode(candidate), decode(compiled)
    require(set(source) == SOURCE, "source envelope")
    for key in sorted(SOURCE):
        same(source[key], original[key], "source " + key)
    require(ref.approved == candidate, "serialized source bytes")
    require(set(package) in (PACKAGE, PACKAGE | {"pythonic_hints"}), "compiled envelope")
    require(package["compiler_version"] == args.target_cairo, "compiler version")
    require(package["prime"] == hex(PRIME), "compiled prime")
    for key in sorted(PACKAGE):
        same(package[key], ref.wrapper[key], "wrapper " + key)
    require(set(evidence) == set(ARTIFACTS), "incomplete evidence")
    data = {k: decode(value) for k, value in evidence.items()}
    require(evidence["sierra"] == ref.artifacts["sierra"], "selected Sierra bytes")
    for key in ("entries", "costs"):
        same(data[key], decode(ref.artifacts[key]), "selected " + key)
    for key in ("costs", "meta", "certificate"):
        require(data[key]["upstream"] == "cairo-lang-" + args.target_cairo, "evidence version")
    casm = data["casm"]
    reference_casm = decode(ref.artifacts["casm"])
    for key in ("instructions", "bytecode"):
        same(casm[key], reference_casm[key], "selected " + key)
    signed = casm["bytecode"]
    words = [field(w, "compiled word") for w in package["bytecode"]]
    require(words and [int(w) % PRIME for w in signed] == words, "certified field words")
    lengths = package["bytecode_segment_lengths"]
    require(all(type(n) is int and n > 0 for n in lengths) and sum(lengths) == len(words),
            "segment lengths")
    hints = rendered_hints(casm["instructions"])
    same([[pc, len(items)] for pc, items in package["hints"]],
         [[pc, len(items)] for pc, items in hints], "structured hint positions")
    if "pythonic_hints" in package:
        same(package["pythonic_hints"], hints, "Python hint payloads")
    rows = entry_bindings(source, package, ref.selectors, data)
    start, boundaries = 0, set()
    for length in lengths:
        boundaries.add(start)
        start += length
    cert = data["certificate"]
    for func, claim in zip(data["sierra"]["funcs"], cert["functions"], strict=True):
        pc = claim["entry_pc"]
        require(type(pc) is int and pc in boundaries, "function segment boundary")
        same(pc, cert["statements"][func["entry_point"]]["pc"], "internal function offset")
    receipt = verify(args.checker, evidence)
    return {
        "approved_sha256": digest(ref.approved), "source_sha256": digest(candidate),
        "compiled_sha256": digest(compiled), "abi_sha256": digest(canonical(source["abi"])),
        "sierra_program_sha256": digest(canonical(source["sierra_program"])),
        "entries_sha256": digest(evidence["entries"]), "entry_points": rows,
        "field_sha256": digest(b"".join(word.to_bytes(32, "big") for word in words)),
        "segment_lengths_sha256": digest(canonical(lengths)),
        "hints_sha256": digest(canonical(package["hints"])),
        "pythonic_hints_sha256": digest(canonical(hints)) if "pythonic_hints" in package else None,
        "statements": len(data["sierra"]["statements"]), "words": len(words),
        "hint_pcs": len(hints), "entry_statements": len(data["entries"]),
        "receipt": receipt,
    }


def negative_controls(args, ref, compiled, other, other_compiled):
    """Require the intended rejection even if two upstream tables agree on a wrong value."""
    total = 0

    def reject(stage, action):
        nonlocal total
        try:
            action()
        except CommandFailure as error:
            if (stage == "verifier rejected changed statement implementation" and error.status == 1
                    and error.command == "sierra-casm-complete"
                    and "rejected: statement 0: impl `rename`, expected `revoke_ap_tracking`" in error.detail):
                total += 1
                return
            raise
        except Rejected as error:
            if stage == str(error):
                total += 1
                return
            raise ValueError(f"expected {stage}, got {error}") from error
        raise ValueError(f"survived class binding mutation {stage}")

    original = ref.approved
    evidence = ref.artifacts
    for key in ("abi", "entry_points_by_type", "sierra_program", "sierra_program_debug_info"):
        changed = decode(original)
        if key == "abi":
            changed[key][1]["items"][0]["name"] = "unapproved"
        elif key == "entry_points_by_type":
            changed[key]["EXTERNAL"][0]["function_idx"] = 1
        elif key == "sierra_program":
            changed[key][-1] = "0x1111"
        else:
            changed[key] = None
        reject("source " + key, lambda: bind(args, ref, canonical(changed), compiled, evidence))
    reject("serialized source bytes", lambda: bind(args, ref, original + b" ", compiled, evidence))
    reject("duplicate JSON key", lambda: bind(args, ref, original, b'{"prime":0,"prime":0}', evidence))
    reject("wrapper bytecode", lambda: bind(args, ref, original, other_compiled, evidence))

    def changed_package(stage, key, value):
        package = decode(compiled)
        package[key] = value
        reject(stage, lambda: bind(args, ref, original, canonical(package), evidence))

    pkg = decode(compiled)
    changed_package("compiler version", "compiler_version", "0.0.0")
    changed_package("compiled prime", "prime", hex(PRIME - 1))
    words = pkg["bytecode"].copy()
    words[0] = hex(int(words[0], 16) + 1)
    changed_package("wrapper bytecode", "bytecode", words)
    bad_wrapper = replace(ref, wrapper=dict(ref.wrapper, bytecode=words))
    reject("certified field words", lambda: bind(
        args, bad_wrapper, original, canonical(dict(pkg, bytecode=words)), evidence))
    changed_package("wrapper bytecode_segment_lengths", "bytecode_segment_lengths", [len(words)])
    hints = deepcopy(pkg["hints"])
    hints[0][1][0] = {"AllocSegment": {}}
    changed_package("wrapper hints", "hints", hints)
    python = deepcopy(pkg["pythonic_hints"])
    python[0][1][0] += " "
    changed_package("Python hint payloads", "pythonic_hints", python)
    for key, value in (("selector", "0x0"), ("offset", 1), ("builtins", [])):
        table = deepcopy(pkg["entry_points_by_type"])
        table["EXTERNAL"][0][key] = value
        changed_package("wrapper entry_points_by_type", "entry_points_by_type", table)

    # Independent checks downstream of the wrapper comparison.
    data = {k: decode(b) for k, b in evidence.items()}
    source = decode(original)
    renamed = deepcopy(source)
    renamed["entry_points_by_type"]["EXTERNAL"][0]["selector"] = "0x1"
    reject("ABI selector", lambda: entry_bindings(renamed, pkg, ref.selectors, data))
    swapped = deepcopy(source)
    swapped["entry_points_by_type"]["EXTERNAL"][0]["function_idx"] = 1
    reject("function offset", lambda: entry_bindings(swapped, pkg, ref.selectors, data))
    wrong = deepcopy(pkg)
    wrong["entry_points_by_type"]["EXTERNAL"][0]["builtins"] = []
    reject("builtin layout", lambda: entry_bindings(source, wrong, ref.selectors, data))

    def changed_evidence(stage, role, contents):
        altered = dict(evidence, **{role: contents})
        reject(stage, lambda: bind(args, ref, original, compiled, altered))

    changed_evidence("selected Sierra bytes", "sierra", other.artifacts["sierra"])
    changed_evidence("selected costs", "costs", other.artifacts["costs"])
    changed_evidence("selected instructions", "casm", other.artifacts["casm"])
    cert = deepcopy(data["certificate"])
    cert["functions"][0]["entry_pc"] += 1
    changed_evidence("function offset", "certificate", canonical(cert))
    cert = deepcopy(data["certificate"])
    cert["statements"][0]["pc"] += 1
    changed_evidence("statement offset", "certificate", canonical(cert))
    cert = deepcopy(data["certificate"])
    cert["statements"][0]["impl"] = "rename"
    changed_evidence("verifier rejected changed statement implementation", "certificate", canonical(cert))
    return total


def fixture_root(version):
    workspace = REPO / ("rs" if version == UPSTREAM_VERSION else "rs/oracle-219")
    metadata = subprocess.check_output(
        ["cargo", "metadata", "--locked", "--offline", "--format-version", "1"],
        cwd=workspace, timeout=120,
        env={k: v for k, v in os.environ.items() if k not in ("MAKEFLAGS", "MFLAGS", "CARGO_MAKEFLAGS")},
    )
    [manifest] = [item["manifest_path"] for item in json.loads(metadata)["packages"]
                  if item["name"] == "cairo-lang-starknet" and item["version"] == version]
    return Path(manifest).parent / "test_data"


def fixtures(args):
    version = args.target_cairo
    root = fixture_root(version)
    pin_file = REPO / "bench/backend"
    if version == UPSTREAM_VERSION:
        pin_file = pin_file / "profiles" / version
    pins = decode((pin_file / "starknet.json").read_bytes())
    require(pins["oracle"] == version and pins["format"] == "hc-backend-pins/v1", "fixture profile")
    hashes = decode((REPO / "docs/spec/class-binding-fixtures.json").read_bytes())[version]
    require(set(pins["programs"]) == set(hashes) and len(hashes) == 17, "fixture inventory")
    records = {}
    controls = {}
    for name, pin in pins["programs"].items():
        approved = (root / (name + ".contract_class.json")).read_bytes()
        compiled = (root / (name + ".compiled_contract_class.json")).read_bytes()
        same(hashes[name], {"original_sha256": digest(approved), "compiled_sha256": digest(compiled)},
             f"{name} pinned class bytes")
        with tempfile.TemporaryDirectory(prefix="hc-binding-reference-") as folder:
            ref = reference(args, approved, Path(folder))
        row = bind(args, ref, approved, compiled, ref.artifacts)
        expected = {k: row[k] for k in ("field_sha256", "statements", "entry_statements", "words", "hint_pcs")}
        expected["sierra_sha256"] = row["receipt"]["sierra_sha256"]
        same(pin, expected, f"{name} pinned Sierra or CASM")
        records[name] = row
        if name in ("hello_starknet__hello_starknet", "minimal_contract__minimal_contract"):
            controls[name] = (ref, compiled)
    rejected = negative_controls(args, *controls["hello_starknet__hello_starknet"],
                                 *controls["minimal_contract__minimal_contract"])
    return records, rejected


def write_report(path, report, inputs):
    require(not path.is_symlink(), "symlink report destination")
    if path.exists():
        require(not any(path.samefile(p) for p in inputs), "report aliases an input")
        require(decode(path.read_bytes()).get("format") == FORMAT, "unrelated report destination")
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent, prefix="hc-binding-report-") as folder:
        staged = Path(folder) / "report.json"
        staged.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
        staged.replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target-cairo", choices=[UPSTREAM_VERSION, LEGACY_VERSION], default=UPSTREAM_VERSION)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--approved-class", type=Path, help="independent reviewed Sierra class")
    parser.add_argument("--candidate-class", type=Path, help="submitted serialized Sierra class")
    parser.add_argument("--compiled-class", type=Path, help="submitted serialized compiled class")
    parser.add_argument("--evidence", type=Path, help="selected Sierra, entry costs, CASM, metadata and certificate")
    parser.add_argument("--replay", type=Path, help="compare an earlier report after fresh verification")
    parser.add_argument("--report", type=Path, help="write a binding report on success")
    args = parser.parse_args()
    selected = [args.approved_class, args.candidate_class, args.compiled_class, args.evidence]
    if any(selected) and not all(selected):
        parser.error("supply --approved-class, --candidate-class, --compiled-class and --evidence together")
    tools = {"oracle": sha256_file(args.oracle), "checker": sha256_file(args.checker)}
    require(run(args.oracle, "version").decode().strip() == "cairo-lang " + args.target_cairo,
            "oracle version")
    inputs = [args.oracle, args.checker]
    if all(selected):
        paths = {k: args.evidence / name for k, name in ARTIFACTS.items()}
        inputs += selected[:3] + list(paths.values())
        approved = args.approved_class.read_bytes()
        submitted = args.candidate_class.read_bytes()
        compiled = args.compiled_class.read_bytes()
        evidence = {key: p.read_bytes() for key, p in paths.items()}
        with tempfile.TemporaryDirectory(prefix="hc-binding-reference-") as folder:
            ref = reference(args, approved, Path(folder))
        rows = {"candidate": bind(args, ref, submitted, compiled, evidence)}
        rejected = 0
    else:
        rows, rejected = fixtures(args)
    require(tools == {"oracle": sha256_file(args.oracle), "checker": sha256_file(args.checker)},
            "verifier tools changed during replay")
    result = {
        "format": FORMAT, "target_cairo": args.target_cairo, "tool_sha256": tools,
        "scope": "Serialized class comparison and conditional metered Sierra lowering",
        "classes": rows,
    }
    if args.replay:
        inputs.append(args.replay)
        same(decode(args.replay.read_bytes()), result, "stale or mismatched class binding")
    if args.report:
        write_report(args.report, result, inputs)
    entries = sum(len(r["entry_points"]) for r in rows.values())
    words = sum(r["words"] for r in rows.values())
    hints = sum(r["hint_pcs"] for r in rows.values())
    summary = "class" if len(rows) == 1 else "classes"
    outcome = f" Rejected {rejected} negative controls." if rejected else ""
    print(f"Cairo {args.target_cairo} bound {len(rows)} {summary}, {entries} entries, {words} words, "
          f"{hints} hint PCs.{outcome}")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, TypeError, AttributeError, ValueError, IndexError, OSError,
            RecursionError, subprocess.SubprocessError) as error:
        detail = " ".join(str(error).split())
        raise SystemExit(f"[OBL-GLUE-INSTANCE] tools/check_class_binding.py: {detail}") from None
