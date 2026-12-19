"""Explain exactly which pinned Sierra positions lack lowering proofs.

Without arguments read the checked-in regression floor. The wallet test uses
the same code on witnesses just accepted by the checker. Neither report is
a certificate. Replaying the original proof inputs is still required.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from release_corpus import OUT as CONFORMANCE, PROFILE  # noqa: E402


def describe(source: bytes, expected: str, missing: list[int]) -> dict:
    if sha256(source).hexdigest() != expected:
        raise ValueError("Sierra SHA-256 disagrees with the registry floor")
    program = json.loads(source)
    statements = program["statements"]
    if any(type(i) is not int or not 0 <= i < len(statements) for i in missing):
        raise ValueError("invalid statement index")
    if sorted(set(missing)) != missing:
        raise ValueError("missing statement indices must be distinct and sorted")

    ids = {lf["id"]["id"]: lf["long_id"]["generic_id"] for lf in program["libfunc_declarations"]}
    if len(ids) != len(program["libfunc_declarations"]):
        raise ValueError("duplicate libfunc id")
    entries = sorted((f["entry_point"], f["id"]["id"], f["id"].get("debug_name"))
                     for f in program["funcs"])
    gaps = []
    for index in missing:
        statement = statements[index]
        # Function entry points give context only. Shared continuations
        # can be reached from more than one entry.
        prior = [e for e in entries if e[0] <= index]
        if not prior:
            raise ValueError("no function entry before a missing statement")
        entry, fn_id, name = prior[-1]
        if "Invocation" in statement:
            op = ids[statement["Invocation"]["libfunc_id"]["id"]]
        elif "Return" in statement:
            op = "return"
        else:
            raise ValueError("unknown Sierra statement")
        gaps.append({"index": index, "operation": op,
                     "preceding_entry": {"index": entry, "id": fn_id, "name": name}})
    return {"sha256": expected, "statements": len(statements), "unproved": gaps}


def report(conformance: Path = CONFORMANCE, checked: Path | None = None) -> dict:
    profile = PROFILE if conformance == CONFORMANCE else conformance
    floor = json.loads((profile / "registry-floor.json").read_bytes())
    files = sorted((conformance / "corpus").glob("*/program.sierra.json"))
    if not floor or set(floor) != {p.parent.name for p in files}:
        raise ValueError("coverage inputs must match every pinned program")
    programs = {}
    counts: Counter[str] = Counter()
    for file in files:
        name = file.parent.name
        expected = floor[name]
        missing = expected["unproved"]
        if checked is not None:
            cert = json.loads((checked / name / "cert.json").read_bytes())
            missing = [i for i, stmt in enumerate(cert["statements"]) if stmt["impl"] == "uncertified"]
            if not set(missing).issubset(expected["unproved"]):
                raise ValueError(f"{name} lost proofs relative to the floor")
        try:
            info = describe(file.read_bytes(), expected["sha256"], missing)
        except (ValueError, KeyError) as error:
            raise ValueError(f"{name} invalid coverage input ({error})") from error
        if checked is not None:
            scope = "partial" if missing else "complete"
            if len(cert["statements"]) != info["statements"] or cert["scope"] != scope:
                raise ValueError(f"{name} coverage disagrees with certificate")
        programs[name] = info
        counts.update(gap["operation"] for gap in info["unproved"])
    total = sum(p["statements"] for p in programs.values())
    unproved = sum(counts.values())
    return {"format": "hc-proof-gaps/v1", "inputs": "pinned-metered-sierra",
            "basis": "checked-certificates" if checked is not None else "registry-floor",
            "program_count": len(programs), "complete": sum(not p["unproved"] for p in programs.values()),
            "statements": total, "proved": total - unproved, "unproved": unproved,
            "by_operation": dict(sorted(counts.items())), "programs": programs}


def display(data: dict, program: str | None) -> str:
    lines = [f"{data['basis']}  {data['complete']}/{data['program_count']} complete programs, "
             f"{data['proved']:,}/{data['statements']:,} statements covered",
             "Each zero-based Sierra position counts once. Any gap makes that program partial."]
    for name, info in data["programs"].items():
        if program and name != program:
            continue
        if program and not info["unproved"]:
            lines.append(f"{name}  all {info['statements']} positions covered")
        for gap in info["unproved"]:
            e = gap["preceding_entry"]
            lines.append(f"{name}  #{gap['index']}  {gap['operation']}  "
                         f"(entry #{e['index']}  {e['name'] or e['id']})")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    view = parser.add_mutually_exclusive_group()
    view.add_argument("--program", help="show one pinned program and the overall totals")
    view.add_argument("--json", action="store_true", help="print the complete machine-readable report")
    args = parser.parse_args()
    data = report()
    if args.program is not None and args.program not in data["programs"]:
        parser.error(f"unknown program {args.program!r}")
    print(json.dumps(data, indent=2) if args.json else display(data, args.program))


if __name__ == "__main__":
    main()
