"""Measure Sierra rewrites on classes that no setting was chosen on.

The classes come from a folder by a fixed stride, so nobody picks them. They have no recorded
calls. Each public function gets calls with synthetic arguments derived from its ABI, and any
outcome is allowed as long as both programs agree. Such calls often fail early, so the totals say
less about real use than the recorded workloads. A call that needs another contract is dropped.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reprice import ROOT, encoded, improves, known, normalized, read, require  # noqa: E402

WORDS = ["felt252", "u8", "u16", "u32", "u64", "u128", "usize", "bytes31", "i8", "i16", "i32", "i64", "i128"]
CALLER = 11


def call(*cmd, env=None):
    return subprocess.run(list(map(str, cmd)), capture_output=True, text=True, env=env, stdin=subprocess.DEVNULL)


def abi(doc):
    items = doc["abi"]
    items = json.loads(items) if isinstance(items, str) else items
    out = list(items)
    for item in items:
        out += item.get("items", []) if item["type"] == "interface" else []
    return out


class Arguments:
    """Serialized values for the types of an ABI."""

    def __init__(self, items, seed):
        self.kinds = {i["name"]: i for i in items if i["type"] in ("struct", "enum")}
        self.random = random.Random(seed)

    def value(self, kind, style, depth=0):
        inner = kind[kind.index("<") + 1:-1] if kind.endswith(">") else None
        base = kind.split("::<")[0].split("::")[-1]
        small = {"zero": 0, "one": 1, "mixed": self.random.choice([0, 1, 2, 3, 7, 12, 100])}[style]
        if kind.startswith("@"):
            return self.value(kind[1:], style, depth)
        if kind.startswith("("):
            parts, level, last = [], 0, ""
            for c in kind[1:-1]:
                level += (c in "(<") - (c in ")>")
                if c == "," and level == 0:
                    parts.append(last.strip())
                    last = ""
                else:
                    last += c
            return [x for p in [*parts, last.strip()] if p for x in self.value(p, style, depth)]
        if base in ("ContractAddress", "ClassHash", "EthAddress"):
            return [CALLER if style != "zero" else 0]
        if base in WORDS:
            return [small]
        if base == "bool":
            return [small % 2]
        if kind == "core::integer::u256":
            return [small, 0]
        if base == "ByteArray":
            return [0, 0x4142, 2]
        if base in ("Array", "Span"):
            n = {"zero": 0, "one": 1, "mixed": 2}[style] if depth < 3 else 0
            return [n, *(x for _ in range(n) for x in self.value(inner, style, depth + 1))]
        if base == "Option":
            return [1] if style == "zero" else [0, *self.value(inner, style, depth + 1)]
        shape = self.kinds.get(kind)
        if shape is None:
            return [small]
        if shape["type"] == "enum":
            pick = self.random.randrange(len(shape["variants"])) if style == "mixed" else 0
            body = shape["variants"][pick]["type"]
            return [pick, *([] if body == "()" else self.value(body, style, depth + 1))]
        return [x for m in shape["members"] for x in self.value(m["type"], style, depth + 1)]


def calls(doc, seed):
    items = abi(doc)
    args = Arguments(items, seed)
    steps = []
    for style in ("one", "zero", "mixed", "mixed", "mixed"):
        for item in items:
            if item["type"] not in ("constructor", "function") or item["type"] == "constructor" and style != "one":
                continue
            data = [x for p in item["inputs"] for x in args.value(p["type"], style)]
            steps.append({"name": item["name"], "address": 12345, "caller": CALLER, "calldata": data,
                          "probe_status": True})
    return steps


def execute(args, steps, files, work, groups=None):
    """The rows of a program for each group of steps that it can run. A group starts from an empty
    state. Without groups, a run that fails is split until each part runs or is a single step."""
    out, todo = [], list(reversed(groups or [list(range(len(steps)))]))
    scenario = work / "scenario.json"
    while todo:
        some = todo.pop()
        scenario.write_bytes(encoded({"calls": [steps[i] for i in some], "include_effects": True}))
        src, entries, stock, path = files
        proc = call(args.runner, "contract", src, "--class", path, "--stock", stock, "--entry-costs", entries,
                    "--scenario", scenario)
        if proc.returncode == 0:
            out.append((some, json.loads(proc.stdout)["calls"]))
        elif groups:
            raise ValueError(f"only the original runs: {proc.stderr[-2000:]}")
        elif len(some) > 1:
            n = len(some) // 2
            todo += [some[n:], some[:n]]
        elif args.verbose:
            print(steps[some[0]]["name"], proc.stderr.strip()[-200:])
    return out


def measure(args, path, work):
    env = dict(os.environ, HC_CHECK=str(args.checker.resolve()), HC_ORACLE=str(args.oracle.resolve()))
    old, stock = work / "old", work / "old.stock.json"
    if call(args.oracle, "class-inputs", path, "-o", old).returncode:
        return None
    src, entries = old / "input.sierra.json", old / "input.entries.json"
    if call(args.oracle, "class-casm", path, "-o", stock).returncode:
        return None
    steps = calls(read(path), path.parent.name)
    base = execute(args, steps, (src, entries, stock, path), work)
    if not base:
        return None
    bundle, new, new_stock = work / "bundle", work / "new.contract_class.json", work / "new.stock.json"
    replaced, first, prices = known(args, path, src, entries, work) if args.known_calls else ([], src, entries)
    flags = ["--contract", "--entry-costs", prices, *(["--rules", args.rules] if args.rules else []),
             *(x for file in args.pattern or [] for x in ("--pattern", file))]
    proc = call(args.rust, "optimize", "--json", first, "-o", bundle, *flags, env=env)
    require(proc.returncode == 0, f"{path}: {proc.stderr[-2000:]}")
    refused, report = proc.stderr.count("refused the call"), json.loads(proc.stdout)
    start = time.monotonic()
    proc = call(args.rust, "verify", "--json", bundle, "--against", first, *flags, env=env)
    require(proc.returncode == 0, f"{path}: {proc.stderr[-2000:]}")
    checking = time.monotonic() - start
    program, moved = bundle / "program.sierra.json", bundle / "program.entries.json"
    if replaced:
        improves(args, (src, entries), (program, moved), work)
        report["rewrites"]["known-calls"] = len(replaced)
    for tool in ([args.oracle, "class-repack", path, program, "-o", new, "--pass-gas", "--compute"],
                 [args.oracle, "class-casm", new, "-o", new_stock]):
        proc = call(*tool)
        if "repacking would change the Sierra or compiler version" in proc.stderr:
            # An older class. The checker accepted the program, but there is no new class to run.
            return {"rewrites": report["rewrites"], "refused": refused, "words": report["words"],
                    "verify_seconds": round(checking, 1), "calls": []}
        require(proc.returncode == 0, f"{path}: {proc.stderr[-2000:]}")
    after = execute(args, steps, (program, moved, new_stock, new), work, [some for some, _ in base])
    rows = []
    for a, b in zip(*([row for _, part in side for row in part] for side in (base, after)), strict=True):
        for key in ("name", "status", "values", "syscalls"):
            require(a[key] == b[key], f"{path}: {a['name']} {key} differs")
        require(normalized(a["effects"]) == normalized(b["effects"]), f"{path}: {a['name']} effects differ")
        rows.append({"name": a["name"], "status": a["status"], "gas_consumed": [a["gas_consumed"], b["gas_consumed"]],
                     "steps": [a["steps"], b["steps"]]})
    return {"rewrites": report["rewrites"], "refused": refused, "words": report["words"], "dropped": len(steps) - len(rows),
            "class_bytes": [len(json.dumps(read(p), separators=(",", ":"))) for p in (path, new)],
            "verify_seconds": round(checking, 1), "calls": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("classes", type=Path, nargs="+", help="class files")
    parser.add_argument("--stride", type=int, default=1, help="take each n-th class")
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--rust", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--rules", help="use only these rules of hc optimize --contract, or none")
    parser.add_argument("--pattern", type=Path, action="append",
                        help="also use the rules of this file (docs/optimization-lab.md)")
    parser.add_argument("--known-calls", action="store_true",
                        help="compute calls on constants first (hc-opt known-calls), and compare the result with the original")
    parser.add_argument("--opt", type=Path, default=os.environ.get("HC_OPT"))
    parser.add_argument("--work", type=Path, required=True, help="a fresh folder")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    args.work.mkdir(parents=True)
    rows = {}
    for n, path in enumerate(sorted(args.classes)[::args.stride]):
        work = args.work / str(n)
        work.mkdir()
        name = path.parent.name[:16] if path.name.startswith("input.") else path.name.split(".")[0]
        row = measure(args, path, work)
        if row is None:
            print(name, "cannot run with this compiler", flush=True)
            continue
        rows[name] = {"class_sha256": sha256(path.read_bytes()).hexdigest(), **row}
        if not row["calls"]:
            print(name, "accepted, not run: older Sierra version, words {} -> {},".format(*row["words"]),
                  row["rewrites"], flush=True)
        for status in ("success", "panic") if row["calls"] else ():
            pairs = [c["gas_consumed"] for c in row["calls"] if c["status"] == status]
            a, b = map(sum, zip(*pairs, strict=True)) if pairs else (0, 0)
            print(f"{name} {status} {len(pairs)} calls, gas {a} -> {b}, {sum(y > x for x, y in pairs)} dearer,",
                  "words {} -> {},".format(*row["words"]), row["rewrites"], row["verify_seconds"], "s", flush=True)
    args.out.write_text(json.dumps({"format": "hc-contract-heldout/exploratory", "rules": args.rules,
                                    "contracts": rows}, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
