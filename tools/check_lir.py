"""Replay native post-placement witnesses against Lean and pinned Cairo.

Use --suite add for the first pair, --suite focused for the six specific
control-flow and range cases, or --suite corpus for the full inventory.
The accepted bytes are checked before any negative control. Structural
forgeries get fresh SHA-256 fields and a positive reserialization control.
"""

from __future__ import annotations

import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, UPSTREAM_VERSION, upstream_crate  # noqa: E402
from release_corpus import HISTORICAL, PROFILE, sources  # noqa: E402


FOCUS = ("field_add", "felt_arith", "match_enum", "loop_sum", "recursion_fib",
         "panic_path", "bounded_guarantees")
# Both documents will agree on each of these illegal layout arguments.
INVALID_LAYOUTS = {
    "array_ops": ("Array", "Struct"),
    "dict_felt": ("Felt252Dict", "RangeCheck"),
    "range_iterator": ("IntRange", "felt252"),
}
ADD = b"fn main(a: felt252, b: felt252) -> felt252 { a + b }\n"
# Explicit off-chain tests. The all.json gate must identify these and
# reject them from the restricted set, independent of a successful replay.
OFFCHAIN = {
    "boxes_spans": {"get_unspent_gas"}, "debug_branch": {"print"},
    "gas_balance": {"get_available_gas", "get_unspent_gas"},
    "gas_with_builtins": {"get_available_gas", "get_unspent_gas"},
    "sn_cheatcode": {"cheatcode"},
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*cmd, reject=False, native=False):
    env = os.environ.copy()
    if native:
        env["HC_ORACLE"] = "/nonexistent/hc-oracle"
        env.pop("HC_CORELIB", None)
    result = subprocess.run(cmd, capture_output=True, timeout=120, env=env)
    if result.returncode != (1 if reject else 0):
        error = (result.stderr or result.stdout).decode(errors="replace").strip()
        raise ValueError(f"{Path(cmd[0]).name} {cmd[1]} exit {result.returncode} {error[:800]}")
    return result.stderr if reject else result.stdout


def sha(raw):
    return sha256(raw).hexdigest()


def data(doc):
    return json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode() + b"\n"


def inventory(target):
    """Exercise the pinned source bytes even without a pre-existing build directory."""
    if target == LEGACY_VERSION:
        files = {x.parent.name: x.read_bytes() for x in HISTORICAL.glob("*/program.cairo")}
        root = HISTORICAL
    else:
        files = dict(sources())
        root = PROFILE
    manifest = dict(line.split("  ", 1)[::-1] for line in (root / "MANIFEST.sha256").read_text().splitlines())
    require(len(files) == sum(x.endswith("/program.cairo") for x in manifest), "wrong source inventory")
    for name, raw in files.items():
        require(sha(raw) == manifest[f"{name}/program.cairo"], f"{name}: changed source")
    return {"field_add": ADD, **files}


def receipt(args, paths, mode):
    lir, sierra, cert = (p.read_bytes() for p in paths)
    l, s, c = map(json.loads, (lir, sierra, cert))
    pinned = "cairo-lang-" + args.target_cairo
    require(l["format"] == "hc-lir/placed/v1" and c["format"] == "hc-cert/lir-sierra/v1", "format")
    for row in (l, c):
        require(row["upstream"] == pinned and row["metered"] is mode, "wrong profile")
    require((c["lir_sha256"], c["sierra_sha256"]) == (sha(lir), sha(sierra)), "producer digest")
    expected = {
        "format": "hc-check/lir-sierra/v1", "upstream": pinned, "metered": mode,
        "lir_sha256": sha(lir), "sierra_sha256": sha(sierra), "certificate_sha256": sha(cert),
        "functions": len(l["functions"]), "blocks": sum(len(f["blocks"]) for f in l["functions"]),
        "statements": len(s["statements"]), "fragment": "linear-blocks-v1",
        "theorem": "HairyCairoChecker.LirSierra.backward",
        "composition": "HairyCairoChecker.LirSierra.check_sound_typed",
    }
    actual = json.loads(run(args.checker, "lir-sierra", *paths, "--json"))
    require(data(actual) == data(expected), f"receipt mismatch {actual}")
    return l, s, c


def mutate(doc, keys, value):
    result = deepcopy(doc)
    here = result
    for key in keys[:-1]:
        here = here[key]
    require(here[keys[-1]] != value, f"ineffective mutation {keys}")
    here[keys[-1]] = value
    return result


def mutations(case, l, s, c):
    """(label, artifact index, path, replacement) with fresh enclosing byte bindings."""
    # Every sampled program must reject a changed source operand or edge.
    arm = next(((fi, bi, b) for fi, f in enumerate(l["functions"]) for bi, b in enumerate(f["blocks"])
                if len(b["end"].get("arms", ())) >= 2), None)
    if arm:
        fi, bi, block = arm
        arms = block["end"]["arms"]
        yield "edge", 0, ("functions", fi, "blocks", bi, "end", "arms", 1, "to"), block["id"]
        if arms[0] != arms[1]:
            yield "arm-order", 0, ("functions", fi, "blocks", bi, "end", "arms"), [arms[1], arms[0], *arms[2:]]
    else:
        operand = next(((fi, bi, si, row) for fi, f in enumerate(l["functions"])
                        for bi, b in enumerate(f["blocks"])
                        for si, row in enumerate(b["statements"]) if row["inputs"]), None)
        if operand is None:
            end = l["functions"][0]["blocks"][-1]["end"]
            require(end["kind"] == "return", f"no mutation for {case}")
            yield "return-operands", 0, ("functions", 0, "blocks", -1, "end", "inputs"), end["inputs"] + [0]
        else:
            fi, bi, si, row = operand
            inputs = row["inputs"]
            changed = inputs[::-1] if len(inputs) > 1 else [inputs[0], inputs[0]]
            yield "operand", 0, ("functions", fi, "blocks", bi, "statements", si, "inputs"), changed

    if case not in FOCUS:
        return
    yield "function-entry", 1, ("funcs", 0, "entry_point"), 1
    yield "omit-row", 1, ("statements",), s["statements"][:-1]
    yield "block-range", 2, ("functions", 0, "blocks", 0, "stop"), len(s["statements"]) + 1
    yield "missing-map", 2, ("functions", 0, "variables"), []
    yield "scope", 2, ("functions",), []
    seen = set()
    for fi, f in enumerate(c["functions"]):
        for bi, b in enumerate(f["blocks"]):
            if b["decisions"] and "placement" not in seen:
                yield "placement", 2, ("functions", fi, "blocks", bi, "decisions"), b["decisions"][1:]
                seen.add("placement")
            for di, decision in enumerate(b["decisions"]):
                name = decision["op"]
                if name not in seen:
                    seen.add(name)
                    yield ("false-" + name, 2, ("functions", fi, "blocks", bi, "decisions", di, "at"),
                           decision["at"] + 1)
    for fi, f in enumerate(l["functions"]):
        for bi, b in enumerate(f["blocks"]):
            block = ("functions", fi, "blocks", bi)
            for si, row in enumerate(b["statements"]):
                op = row["op"]["name"]
                label = "inputs-" + op
                if op in {"dup", "drop", "store_local", "function_call", "bounded_int_guarantee_verify"} and (
                        label not in seen and row["inputs"]):
                    seen.add(label)
                    yield label, 0, block + ("statements", si, "inputs"), row["inputs"][1:]
            end = b["end"]
            if end["kind"] == "goto" and "goto" not in seen:
                seen.add("goto")
                yield "goto", 0, block + ("end", "to"), b["id"]
            for ai, edge in enumerate(end.get("arms", ())):
                if edge["outputs"] and "edge-result" not in seen:
                    seen.add("edge-result")
                    yield "edge-result", 0, block + ("end", "arms", ai, "outputs"), edge["outputs"][1:]
    if case == "field_add":
        yield "digest-lir", 2, ("lir_sha256",), "0" * 64
        yield "digest-sierra", 2, ("sierra_sha256",), "0" * 64
        yield "target", 2, ("upstream",), "cairo-lang-" + (
            LEGACY_VERSION if c["upstream"].endswith(UPSTREAM_VERSION) else UPSTREAM_VERSION)
        yield "mode", 2, ("metered",), not c["metered"]
        yield "duplicate-slot", 2, ("functions", 0, "variables", 1, 1), 0
        yield "duplicate-source", 0, ("functions", 0, "variables", 1, "id"), 0
        yield "layout", 0, ("types", 0, "repr"), {"kind": "Opaque"}
        yield "reason", 2, ("functions", 0, "blocks", 0, "decisions", 0, "reason"), "release"
        yield "opcode", 0, ("functions", 0, "blocks", 0, "statements", 0, "op", "name"), "felt252_mul"
        yield "alias", 1, ("statements", 0, "Invocation", "args", 1, "id"), 0
        yield "result", 1, ("statements", -1, "Return", 0, "id"), 0
        yield "duplicate-tag", 1, ("statements", 0), {"Return": [], **s["statements"][0]}
    if case == "bounded_guarantees":
        i, t = next((i, t) for i, t in enumerate(l["types"]) if t["repr"]["kind"] == "Bounded")
        yield "interval", 0, ("types", i, "repr", "hi"), t["repr"]["hi"] - 1
    if case == "felt_arith":
        i, op = next((i, d) for i, d in enumerate(s["libfunc_declarations"])
                     if d["long_id"]["generic_id"] == "function_call")
        fid = op["long_id"]["generic_args"][0]["UserFunc"]["id"]
        yield "callee", 1, ("libfunc_declarations", i, "long_id", "generic_args", 0, "UserFunc", "id"), (
            fid + 1) % len(s["funcs"])


def join_mutation(lir, sierra, cert):
    """Retain a predecessor's old name instead of binding the shared continuation's input."""
    for fi, f in enumerate(lir["functions"]):
        incoming = set()
        for bi, b in enumerate(f["blocks"]):
            end = b["end"]
            if end["kind"] != "goto":
                incoming.update(a["to"] for a in end.get("arms", ()))
                continue
            if end["to"] in incoming and b["statements"]:
                row = b["statements"][-1]
                if row["op"]["name"] in {"store_temp", "rename"} and row["inputs"] != row["outputs"]:
                    block = cert["functions"][fi]["blocks"][bi]
                    jumped = any(d["op"] == "jump" for d in block["decisions"])
                    pc = block["stop"] - 1 - int(jumped)
                    inv = sierra["statements"][pc]["Invocation"]
                    source = mutate(lir, ["functions", fi, "blocks", bi, "statements", -1, "outputs"], row["inputs"])
                    target = mutate(sierra, ["statements", pc, "Invocation", "branches", 0, "results"], inv["args"])
                    yield "wrong-join", source, target, b"incoming bindings differ"
                    return
            incoming.add(end["to"])


def joint_mutations(case, lir, sierra, cert):
    """Change both endpoints consistently. Require rejection by the named semantic check."""
    if case in {"panic_path", "match_enum"}:
        # Preserve each nominal enum and its permissions while exchanging
        # payload layouts. The panic variant now carries a success value.
        width = 3 if case == "panic_path" else 4
        ty = next(d for d in lir["types"] if d["name"] == "Enum" and len(d["args"]) == width)
        i = ty["id"]
        src = ty["args"]
        dst = sierra["type_declarations"][i]["long_id"]["generic_args"]
        source = mutate(lir, ["types", i, "args"], [src[0], src[2], src[1], *src[3:]])
        target = mutate(sierra, ["type_declarations", i, "long_id", "generic_args"],
                        [dst[0], dst[2], dst[1], *dst[3:]])
        first = next(d["long_id"]["generic_id"] for d in sierra["libfunc_declarations"]
                     if d["long_id"]["generic_id"].startswith("enum_")
                     and d["long_id"]["generic_args"][0]["Type"]["id"] == i)
        yield f"wrong-layout-{case}", source, target, f"{first} signature mismatch".encode()
    if case == "match_enum":
        fi, bi, arms = next((fi, bi, b["end"]["arms"]) for fi, f in enumerate(lir["functions"])
                            for bi, b in enumerate(f["blocks"]) if len(b["end"].get("arms", ())) == 3)
        fallthrough = cert["functions"][fi]["blocks"][bi]["stop"]
        source = mutate(lir, ["functions", fi, "blocks", bi, "end", "arms", 1, "to"], arms[0]["to"])
        target = mutate(sierra, ["statements", fallthrough - 1, "Invocation", "branches", 1, "target"],
                        {"Statement": fallthrough})
        yield "shared-alignment", source, target, b"shared branch-alignment target"
    if case in {"match_enum", "felt_arith"}:
        # Change both signatures. A forward call must fail at the call
        # site. A callee emitted first must fail at its own return.
        forward = case == "match_enum"
        i = next((row["op"]["args"][0][1] for fn in lir["functions"] for block in fn["blocks"]
                  for row in block["statements"] if row["op"]["name"] == "function_call"
                  and (row["op"]["args"][0][1] > fn["id"] if forward else
                       row["op"]["args"][0][1] < fn["id"])), None)
        require(i is not None, f"{case}: missing {'forward' if forward else 'backward'} call")
        src = lir["functions"][i]["returns"]
        dst = sierra["funcs"][i]["signature"]["ret_types"]
        source = mutate(lir, ["functions", i, "returns"], [*src, src[0]])
        target = mutate(sierra, ["funcs", i, "signature", "ret_types"], [*dst, dst[0]])
        if forward:
            yield "wrong-call-arity", source, target, b"function_call signature mismatch"
        else:
            yield "wrong-return-arity", source, target, b"return type mismatch"
    if case == "recursion_fib":
        fi, bi, si, row = next((fi, bi, si, row)
                               for fi, fn in enumerate(lir["functions"])
                               for bi, block in enumerate(fn["blocks"])
                               for si, row in enumerate(block["statements"])
                               if row["op"]["name"] == "store_local")
        block = cert["functions"][fi]["blocks"][bi]
        pc = next(d["at"] for d in block["decisions"] if d["op"] == "store_local")
        operands = sierra["statements"][pc]["Invocation"]["args"]
        source = mutate(lir, ["functions", fi, "blocks", bi, "statements", si, "inputs"],
                        row["inputs"][::-1])
        target = mutate(sierra, ["statements", pc, "Invocation", "args"], operands[::-1])
        yield "misbound-local-slot", source, target, b"missing local store"
    if case in INVALID_LAYOUTS:
        wrapper, replacement = INVALID_LAYOUTS[case]
        i = next(d["id"] for d in lir["types"] if d["name"] == wrapper)
        j = next(d["id"] for d in lir["types"] if d["name"] == replacement
                 and (replacement != "Struct" or d["properties"][3]))
        source = mutate(lir, ["types", i, "args", 0, 1], j)
        target = mutate(sierra, ["type_declarations", i, "long_id", "generic_args", 0, "Type"],
                        sierra["type_declarations"][j]["id"])
        yield f"invalid-{wrapper}-argument", source, target, f"unsupported concrete layout {wrapper}".encode()
    if case == "dict_felt":
        # The dictionary key uses division by 5_u256. Select the existing
        # zero high limb for both positions, preserving all field types.
        ts = lir["types"]
        wrapper = next(d for d in ts if d["name"] == "Const"
                       and ts[d["args"][0][1]]["name"] == "NonZero")
        i = wrapper["args"][1][1]
        _, (_, lo), (_, hi) = ts[i]["args"]
        require(ts[lo]["args"][-1] == ["value", 5] and ts[hi]["args"][-1] == ["value", 0],
                "expected a canonical two-limb nonzero divisor")
        source = mutate(lir, ["types", i, "args", 1, 1], hi)
        target = mutate(sierra, ["type_declarations", i, "long_id", "generic_args", 1, "Type"],
                        sierra["type_declarations"][hi]["id"])
        yield "zero-divisor", source, target, b"invalid nonzero constant"
    if case == "field_add":
        args = ["functions", 0, "blocks", 0, "statements", 0, "inputs"]
        yield ("alias-both", mutate(lir, args, [0, 0]),
               mutate(sierra, ["statements", 0, "Invocation", "args", 1, "id"], 0), b"dead or undefined")
        yield ("leak-both", mutate(lir, ["functions", 0, "blocks", 0, "end", "inputs"], []),
               mutate(sierra, ["statements", -1, "Return"], []), b"undropped")
    protected = {
        "field_add": ("felt252", 0, "storable"),
        "bounded_guarantees": ("BoundedIntGuarantee", 1, "droppable"),
        "recursion_fib": ("RangeCheck", 2, "duplicatable"),
        "loop_sum": ("RangeCheck", 1, "droppable"),
        "panic_path": ("Array", 2, "duplicatable"),
    }
    if case in protected:
        name, offset, property_name = protected[case]
        for i, t in enumerate(lir["types"]):
            if t["name"] == name:
                old = t["properties"][offset]
                yield (f"forge-{name}-{property_name}", mutate(lir, ["types", i, "properties", offset], not old),
                       mutate(sierra, ["type_declarations", i, "declared_type_info", property_name], not old),
                       b"invalid concrete properties")
                break
    if case == "bounded_guarantees":
        i = next(i for i, t in enumerate(lir["types"]) if t["name"] == "BoundedIntGuarantee")
        yield ("wrong-token-range", mutate(lir, ["types", i, "args", 0, 1], 1),
               mutate(sierra, ["type_declarations", i, "long_id", "generic_args", 0, "Value"], [1, [1]]),
               b"invalid bounded guarantee")
    if case == "loop_sum":
        # Leave both range annotations internally consistent and retain
        # all variable/type IDs. The only invalid fact is that increment
        # by one would always produce an integer at least two.
        i = next(i for i, t in enumerate(lir["types"])
                 if t["repr"] == {"kind": "Bounded", "lo": 1, "hi": 2**64 - 1})
        source = mutate(lir, ["types", i, "args", 0, 1], 2)
        source["types"][i]["repr"]["lo"] = 2
        target = mutate(sierra, ["type_declarations", i, "long_id", "generic_args", 0, "Value"], [1, [2]])
        yield "narrow-inferred-range", source, target, b"missing type BoundedInt"
        fi, bi, end = next((fi, bi, b["end"]) for fi, f in enumerate(lir["functions"])
                           for bi, b in enumerate(f["blocks"])
                           if b["end"].get("op", {}).get("name") == "downcast")
        pc = cert["functions"][fi]["blocks"][bi]["stop"] - 1
        inv = sierra["statements"][pc]["Invocation"]
        source = mutate(lir, ["functions", fi, "blocks", bi, "end", "inputs"], end["inputs"][::-1])
        target = mutate(sierra, ["statements", pc, "Invocation", "args"], inv["args"][::-1])
        yield "checked-range-token", source, target, b"downcast signature mismatch"
    if case in FOCUS:
        yield from join_mutation(lir, sierra, cert)


def placement_mutation(case, lir, sierra, cert):
    """Forge source, target, placement reasons and digests consistently."""
    if case == "field_add":
        old, new, reason = "store_temp", "rename", "rebind"
        diagnosis = b"return values are not packed"
    elif case == "recursion_fib":
        old, new, reason = "disable_ap_tracking", "enable_ap_tracking", "resume-ap"
        diagnosis = b"AP tracking already enabled"
    else:
        return
    source, target, witness = deepcopy((lir, sierra, cert))
    declarations = [d["long_id"]["generic_id"] for d in target["libfunc_declarations"]]
    require(declarations.count(old) == 1 and new not in declarations, f"expected one {old} declaration")
    index = declarations.index(old)
    entry = target["libfunc_declarations"][index]
    entry["long_id"]["generic_id"] = new
    affected = []
    for f in source["functions"]:
        for b in f["blocks"]:
            for stmt in b["statements"]:
                if stmt["op"]["name"] == old:
                    stmt["op"]["name"] = new
                    affected.append(stmt)
    refs = [stmt["Invocation"]["libfunc_id"] for stmt in target["statements"]
            if "Invocation" in stmt and stmt["Invocation"]["libfunc_id"]["id"] == index]
    for ref in [entry["id"], *refs]:
        if ref["debug_name"] is not None:
            ref["debug_name"] = ref["debug_name"].replace(old, new, 1)
    marks = [d for f in witness["functions"] for b in f["blocks"] for d in b["decisions"] if d["op"] == old]
    require(0 < len(marks) == len(affected) == len(refs), f"wrong {old} occurrence count")
    for mark in marks:
        mark.update(op=new, reason=reason)
    witness.update(lir_sha256=sha(data(source)), sierra_sha256=sha(data(target)))
    yield f"forge-{new}", source, target, witness, diagnosis


def negative(args, case, mode, paths, docs, counts):
    l, s, cert = docs
    baseline = (data(l), data(s))
    bound = dict(cert, lir_sha256=sha(baseline[0]), sierra_sha256=sha(baseline[1]))
    for p, raw in zip(paths, (*baseline, data(bound))):
        p.write_bytes(raw)
    receipt(args, paths, mode)

    def check(label, source, target, witness=None, obligation=None):
        raw = [data(source), data(target)]
        if witness is None:
            witness = dict(bound, lir_sha256=sha(raw[0]), sierra_sha256=sha(raw[1]))
        for p, b in zip(paths, (*raw, data(witness))):
            p.write_bytes(b)
        try:
            error = run(args.checker, "lir-sierra", *paths, "--json", reject=True)
        except ValueError as exc:
            raise ValueError(f"{label}: {exc}") from exc
        require(b"rejected:" in error and (b"digest mismatch" in error) == label.startswith("digest-")
                and (obligation is None or obligation in error),
                f"{label}: unexpected rejection {error[:300]!r}")
        counts["negative"] += 1

    for label, index, keys, value in mutations(case, l, s, bound):
        bad = [l, s, bound]
        bad[index] = mutate(bad[index], keys, value)
        check(label, *bad[:2], witness=bad[2] if index == 2 else None)
    for label, source, target, obligation in joint_mutations(case, l, s, bound):
        check(label, source, target, obligation=obligation)
        counts["of_which_joint"] += 1
    for label, source, target, witness, obligation in placement_mutation(case, l, s, bound):
        check(label, source, target, witness, obligation)
        counts["of_which_joint"] += 1


def exercise(args, case, source, mode, allowed, folder, counts):
    folder.mkdir()
    path = folder / "program.cairo"
    path.write_bytes(source)
    paths = tuple(folder / f"{k}.json" for k in ("lir", "sierra", "cert"))
    lir, sierra, cert = paths
    flags = [] if mode else ["--no-gas"]
    cmd = [args.hs, "compile-cairo", path, "-o", sierra, "--frontend", "native",
           "--lir", lir, "--lir-cert", cert, "--target-cairo", args.target_cairo, *flags]
    if case == "boxed_enum_gas" and not mode:
        error = run(*cmd, reject=True, native=True)
        require(b"gas_reserve_create is unavailable with gas disabled" in error
                and not any(p.exists() for p in paths), "native refusal or output suppression differs")
        reference = folder / "upstream.sierra.json"
        ref = run(args.oracle, "compile", path, "-o", reference, *flags, reject=True)
        require(b"error[E0006]" in ref and b"gas_reserve_create" in ref and not reference.exists(),
                f"expected upstream's gas-disabled resolution refusal, found {ref[:400]!r}")
        counts["paired_source_refusal"] += 1
        return
    run(*cmd, native=True)
    docs = receipt(args, paths, mode)
    counts["verified"] += 1
    # Independent Sierra specialization and gas checking, on precisely the checked bytes.
    compiled = folder / "upstream.casm.json"
    run(args.oracle, "casm", sierra, "-o", compiled, *flags)
    require(bool(json.loads(compiled.read_bytes())["bytecode"]), "empty reference lowering")
    counts["reference_casm"] += 1
    used = {d["long_id"]["generic_id"] for d in docs[1]["libfunc_declarations"]}
    forbidden = used - allowed
    require(forbidden == OFFCHAIN.get(case, set()), f"unexpected off-chain primitives {sorted(forbidden)}")
    if forbidden:
        counts["outside_restricted"] += 1
        print(f"  outside all.json: {case} {sorted(forbidden)}")
    else:
        counts["restricted"] += 1
    if case == "field_add":
        # Independent upstream pre-placement IR is retained as a cross-check.
        dump = folder / "lowered.json"
        run(args.oracle, "lowered", path, "-o", dump)
        upstream = json.loads(dump.read_bytes())
        require(upstream["format"] == "hc-lir/v1" and len(upstream["roots"]) == 1, "wrong upstream IR")
        fn = upstream["functions"][upstream["roots"][0]]
        add = next(row["call"] for b in fn["blocks"] for row in b["statements"] if "call" in row)
        require(add["callee"]["extern"] == "felt252_add" and add["in"] == fn["params"]
                and any(b["end"].get("return") == add["out"] for b in fn["blocks"]), "upstream field-add path")
        originals = [p.read_bytes() for p in paths]
        run(*cmd, native=True)
        require([p.read_bytes() for p in paths] == originals, "nondeterministic emission")
    if case in FOCUS or case in INVALID_LAYOUTS or args.mutate_all:
        negative(args, case, mode, paths, docs, counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for binary in ("hs", "oracle", "checker"):
        parser.add_argument("--" + binary, required=True, type=Path)
    parser.add_argument("--target-cairo", choices=[UPSTREAM_VERSION, LEGACY_VERSION], default=UPSTREAM_VERSION)
    parser.add_argument("--suite", choices=["add", "focused", "corpus"], default="focused")
    parser.add_argument("--mode", choices=["both", "metered", "unmetered"], default="both")
    parser.add_argument("--only", action="append", metavar="PROGRAM")
    parser.add_argument("--mutate-all", action="store_true")
    args = parser.parse_args()
    version = run(args.oracle, "--version").decode().strip().split()
    require(len(version) == 2 and version[1] == args.target_cairo, f"oracle version mismatch {version}")
    crate = upstream_crate("cairo-lang-starknet-classes", args.target_cairo)
    allow_path = crate / "src/allowed_libfuncs_lists/all.json"
    allowed = set(json.loads(allow_path.read_bytes())["allowed_libfuncs"])
    inventory_map = inventory(args.target_cairo)
    names = args.only or {"add": FOCUS[:1], "focused": FOCUS,
                          "corpus": (*FOCUS, *sorted(inventory_map.keys() - set(FOCUS)))}[args.suite]
    require(len(set(names)) == len(names) and set(names) <= inventory_map.keys(), "unknown or repeated case")
    failures = []
    with tempfile.TemporaryDirectory(prefix="hc-lir-") as work:
        for mode in ("metered", "unmetered"):
            if args.mode not in ("both", mode):
                continue
            counts = Counter()
            for case in names:
                try:
                    exercise(args, case, inventory_map[case], mode == "metered", allowed,
                             Path(work) / f"{mode}-{case}", counts)
                except (ValueError, KeyError, IndexError, OSError, StopIteration, subprocess.TimeoutExpired) as exc:
                    failures.append(f"{case} {mode}: {exc!s}")
                    print(failures[-1], file=sys.stderr, flush=True)
            print(f"{args.target_cairo} {mode} {len(names)} inputs {dict(counts)}", flush=True)
    require(not failures, f"LIR failures: {len(failures)}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
        sys.exit(str(exc))
