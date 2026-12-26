"""Ask for the claim `optimized-to-original` for whole contract classes, and record what each entry point needs.

For each class: `hc optimize --contract`, then `hc-oracle class-repack`, then `hc certify NEW --original OLD`.
A row has the premises of the claim for the class, and for each entry point the statements that it can reach and
for which the checker has no rule (`open_types`). The report gives their number. This script walks the calls of the
Sierra program itself to name the operations, and requires the same number.

`changed` says whether the optimizer changed the class, and for an entry point whether it changed a function that the
entry point can reach. Without a change, the claim compares a program with itself and says nothing about the optimizer.

    python3 -I bench/contracts/original.py --work DIR --examples --class NAME=FILE ... --write
    python3 -I bench/contracts/original.py --table

HC_HS and HC_OPT name the two Haskell programs, if they are not next to `hc`. The classes are files that you have. The record keeps the SHA-256 of each one. The times are from one run on a
machine that did other work, so they show a size and are no benchmark.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from _common import UPSTREAM_VERSION  # noqa: E402

RECORD = Path(__file__).with_name("original.json")
CLAIM, CHECK = "optimized-to-original", "optimized-casm"
FORMAT = "hc-bench/optimized-to-original/v1"
# The files that `hc-check optimized-casm` reads, in its order.
FILES = ("original.sierra.json", "sierra.json", "casm.json", "cert.json", "original.costs.json", "costs.json",
         "signatures.json")
BOX, LENGTH = "get_execution_info_v3_syscall: Box", "array_len: u32"


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def run(*command, ok=(0,)) -> tuple[str, float]:
    start = time.monotonic()
    done = subprocess.run([str(part) for part in command], capture_output=True, text=True)
    if done.returncode not in ok:
        raise SystemExit(f"{' '.join(map(str, command))}: exit code {done.returncode}\n{done.stderr[-2000:]}{done.stdout[:2000]}")
    return done.stdout, round(time.monotonic() - start, 1)


def bodies(program) -> dict[int, tuple]:
    """The code of each function. Variables are numbered by their first use and jumps are relative, so that a function
    which only moved, or got other names, stays the same."""
    rows = program["statements"]
    starts = sorted(f["entry_point"] for f in program["funcs"]) + [len(rows)]
    end = dict(zip(starts, starts[1:]))
    out = {}
    for f in program["funcs"]:
        start, names = f["entry_point"], {}

        def seen(ids):
            return tuple(names.setdefault(x["id"], len(names)) for x in ids)

        code = [seen(p["id"] for p in f["params"])]
        for statement in rows[start:end[start]]:
            if call := statement.get("Invocation"):
                code.append((call["libfunc_id"]["id"], seen(call["args"]), tuple(
                    (None if b["target"] == "Fallthrough" else b["target"]["Statement"] - start, seen(b["results"]))
                    for b in call["branches"])))
            else:
                code.append(seen(statement["Return"]))
        types = [tuple(t["id"] for t in f["signature"][key]) for key in ("param_types", "ret_types")]
        out[f["id"]["id"]] = (types, code)
    return out


def rewritten(old, new) -> set[int]:
    """The entries of the functions of `new` that `old` does not have in the same form. The checker accepts only programs
    in which the declarations of the old one keep their ids."""
    before, after = bodies(old), bodies(new)
    return {f["entry_point"] for f in new["funcs"] if before.get(f["id"]["id"]) != after[f["id"]["id"]]}


def reach(program) -> dict[int, tuple[set[int], set[str]]]:
    """For each function the statements and operations of it and of all functions that it can call."""
    generics = {row["id"]["id"]: row["long_id"] for row in program["libfunc_declarations"]}
    starts = {f["id"]["id"]: f["entry_point"] for f in program["funcs"]}
    order = sorted(starts.values()) + [len(program["statements"])]
    end = dict(zip(order, order[1:]))
    names, calls = {}, {}
    for f, start in starts.items():
        names[f], calls[f] = set(), set()
        for statement in program["statements"][start:end[start]]:
            if call := statement.get("Invocation"):
                operation = generics[call["libfunc_id"]["id"]]
                names[f].add(operation["generic_id"])
                if operation["generic_id"] in ("function_call", "coupon_call"):
                    calls[f].add(operation["generic_args"][0]["UserFunc"]["id"])
    out = {}
    for f in starts:
        seen, todo = {f}, [f]
        while todo:
            for g in calls[todo.pop()] - seen:
                seen.add(g)
                todo.append(g)
        out[starts[f]] = ({i for g in seen for i in range(starts[g], end[starts[g]])},
                          set().union(*(names[g] for g in seen)))
    return out


def measure(args, name: str, old: Path) -> dict:
    work = args.work / name
    new, kept = work / "new.contract_class.json", work / "kept"
    if not (work / "program.sierra.json").exists():
        run(args.hc, "optimize", "--contract", old, "-o", work)
    new.unlink(missing_ok=True)
    run(args.oracle, "class-repack", old, work / "program.sierra.json", "--pass-gas", "--compute", "-o", new)
    shutil.rmtree(kept, ignore_errors=True)
    text, seconds = run(args.hc, "certify", new, "--original", old, "--json", "--timeout", "3600", "-o", kept, ok=(0, 1))
    report = json.loads(text)
    unit, = report["units"]
    check, = [c for c in unit["checks"] if c["id"] == CHECK]
    row = {"original_sha256": digest(old), "accepted": CLAIM in report["claims"], "seconds": seconds}
    if not row["accepted"]:
        return row | {"reason": check["reason"] or report["reasons"]}
    receipt = check["receipt"]
    answer, alone = run(args.checker, CHECK, *(kept / file for file in FILES), "--json")
    if json.loads(answer) != receipt:
        raise SystemExit(f"{name}: hc-check gave another receipt the second time")
    proved, = [p for p in unit["proved"] if p["claim"] == CLAIM]
    program = json.loads((kept / "sierra.json").read_text())
    changed = receipt["original_sierra_sha256"] != receipt["sierra_sha256"]
    fresh = rewritten(json.loads((kept / "original.sierra.json").read_text()), program)
    if fresh and not changed:
        raise SystemExit(f"{name}: a function differs, but both programs are the same")
    found, places = reach(program), {}
    for at, what in receipt["places"]:
        places.setdefault(at, []).append(what)
    entries = {}
    for point in unit["entry_points"]:
        inside, operations = found[program["funcs"][point["function"]]["entry_point"]]
        open_ = [at for at in places if at in inside]
        if len(open_) != point["open_assumptions"].get("open_types", 0):
            raise SystemExit(f"{name}: {point['selector']}: the report counts other statements")
        key = f"{point['kind']} {point['name'] or point['selector']}"
        if key in entries:
            raise SystemExit(f"{name}: two entry points {key}")
        entries[key] = {"changed": bool(fresh & inside), "open": len(open_), "types": Counter(what for at in open_ for what in places[at]),
                        "curve": "ec_state_add_mul" in operations, "squash": "felt252_dict_squash" in operations}
    print(name, seconds, alone, flush=True)
    return row | {"check_seconds": alone, "strength": proved["strength"], "premises": proved["premises"],
                  "changed": changed, "original_sierra_sha256": receipt["original_sierra_sha256"],
                  "sierra_sha256": receipt["sierra_sha256"], "statements": unit["statements"], "open": len(places),
                  "entries": entries}


def kind(entry: dict) -> str:
    """What an entry point needs besides the premises that every one needs."""
    types = set(entry["types"])
    if not types:
        return "none"
    if types <= {BOX, LENGTH}:
        return {(True, False): "reply", (False, True): "length", (True, True): "both"}[BOX in types, LENGTH in types]
    return "other"


KINDS = ("none", "reply", "length", "both", "other")


def counts(record: dict, examples: bool) -> Counter:
    rows = [row for row in record["classes"].values() if row["example"] == examples and row["accepted"]]
    return Counter(kind(entry) for row in rows for entry in row["entries"].values())


def changes(record: dict, examples: bool) -> tuple[int, int]:
    """The classes that the optimizer changed, and the entry points that can reach changed code."""
    rows = [row for row in record["classes"].values() if row["example"] == examples and row["accepted"]]
    return sum(row["changed"] for row in rows), sum(e["changed"] for row in rows for e in row["entries"].values())


def table(record: dict) -> str:
    lines = ["| Class | Entry points | With the claim | Changed code | No open type | Reply | Length | Both | Other | "
             "Other premises of the class | Seconds |", "| --- |" + " ---: |" * 8 + " --- | ---: |"]
    for name, row in sorted(record["classes"].items(), key=lambda item: (item[1]["example"], item[0])):
        if not row["accepted"]:
            lines.append(f"| {name} | refused: {row['reason']} |")
            continue
        found = Counter(kind(entry) for entry in row["entries"].values())
        extra = [f"`{p}`" for p in row["premises"] if p in ("range_bounds", "curve_points", "dictionary_refund")]
        code = sum(entry["changed"] for entry in row["entries"].values()) if row["changed"] else "same class"
        cells = [name, len(row["entries"]), len(row["entries"]), code, *(found[k] for k in KINDS), ", ".join(extra) or "-",
                 f"{row['check_seconds']:.0f}" if row["check_seconds"] >= 1 else "< 1"]
        lines.append("| " + " | ".join(map(str, cells)) + " |")
    for title, examples in (("**public**", False), ("**examples**", True)):
        found = counts(record, examples)
        total, code = sum(found.values()), changes(record, examples)[1]
        lines.append("| " + " | ".join(map(str, [title, total, total, code, *(found[k] for k in KINDS), "", ""])) + " |")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--hc", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--work", type=Path, help="a directory for the bundles. A bundle that is there is not made again")
    parser.add_argument("--class", dest="classes", action="append", default=[], metavar="NAME=FILE")
    parser.add_argument("--examples", action="store_true", help="also the pinned example classes of the Cairo release")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--write", action="store_true", help=f"replace {RECORD.name}")
    parser.add_argument("--table", action="store_true", help="print the table for the record and stop")
    args = parser.parse_args()
    if args.table:
        print(table(json.loads(RECORD.read_text())))
        return
    if not args.work:
        parser.error("--work is missing")
    jobs = [(name, Path(file).resolve(), False) for name, _, file in (text.partition("=") for text in args.classes)]
    if args.examples:
        from check_class_binding import fixture_root
        pins = json.loads((ROOT / "docs/spec/class-binding-fixtures.json").read_text())[UPSTREAM_VERSION]
        for name, pin in sorted(pins.items()):
            path = fixture_root(UPSTREAM_VERSION) / f"{name}.contract_class.json"
            if digest(path) != pin["original_sha256"]:
                raise SystemExit(f"{path} is not the pinned class")
            jobs.append((name.partition("__")[0], path, True))
    os.environ |= {"HC_CHECK": str(args.checker.resolve()), "HC_ORACLE": str(args.oracle.resolve())}
    args.work.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        rows = pool.map(lambda job: measure(args, *job[:2]) | {"example": job[2]}, jobs)
        record = {"format": FORMAT, "cairo": UPSTREAM_VERSION,
                  "classes": {job[0]: row for job, row in zip(jobs, rows)}}
    if args.write:
        RECORD.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
    print(table(record))


if __name__ == "__main__":
    main()
