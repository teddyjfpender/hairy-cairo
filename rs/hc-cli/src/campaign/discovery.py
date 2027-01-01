"""Extract direct Foundry calls. Refuse lossy or nested traces and validate against release."""

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from history import atomic, digest, require
from measure import HC, Project, Runner, copy, run


def split(text):
    out = []
    depth = start = 0
    quote = escape = False
    for i, c in enumerate(text):
        if escape:
            escape = False
        elif c == "\\" and quote:
            escape = True
        elif c == '"':
            quote = not quote
        elif not quote:
            if c in "([{":
                depth += 1
            if c in ")]}":
                depth -= 1
            if c == "," and not depth:
                out.append(text[start:i].strip())
                start = i + 1
    require(not quote and depth == 0, "unbalanced display")
    if text[start:].strip():
        out.append(text[start:].strip())
    return out


def words(value):
    if value in ("true", "false"):
        return [int(value == "true")]
    m = re.fullmatch(
        r"(?:ContractAddress|ClassHash|EthAddress)\((0x[\da-fA-F]+)\)", value
    )
    if m:
        return [m[1]]
    if re.fullmatch(r"(?:0x[\da-fA-F]+|[0-9]+)", value):
        return [str(int(value, 0))]
    typed = re.fullmatch(r"(0x[0-9a-fA-F]+|[0-9]+)_u(8|16|32|64|128|256)", value)
    if typed:
        n, width = int(typed[1], 0), int(typed[2])
        require(n < 1 << width, "out of range integer")
        return [str(n % (1 << 128)), str(n >> 128)] if width == 256 else [str(n)]
    if value.startswith('"'):
        data = json.loads(value).encode()
        full, tail = divmod(len(data), 31)
        return [
            full,
            *[
                str(int.from_bytes(data[i : i + 31], "big"))
                for i in range(0, full * 31, 31)
            ],
            str(int.from_bytes(data[full * 31 :], "big")),
            tail,
        ]
    m = re.fullmatch(r"array!\[(.*)\](?:\.span\(\))?", value)
    if m:
        items = split(m[1])
        return [len(items), *[x for v in items for x in words(v)]]
    if value.startswith("(") and value.endswith(")"):
        return values(value[1:-1])
    raise ValueError(f"unsupported Foundry value {value[:60]}")


def values(text):
    return [word for v in split(text) for word in words(v)]


def tests(text):
    groups = {}
    for line in text.splitlines():
        match = re.fullmatch(r"([│├─└ ]*)\[([^\]]+)\] *(.*)", line)
        if not match:
            continue
        indent, key, value = match.groups()
        if key == "test name":
            name = value
            require(name not in groups, "duplicate test trace")
            groups[name] = []
        elif key == "selector" and groups:
            groups[name].append(
                {
                    "name": value,
                    "nested": len(indent) > 3,
                    "depth": len(indent) // 3 - 1,
                }
            )
        elif (
            groups
            and groups[name]
            and key
            in (
                "events",
                "call type",
                "contract name",
                "caller address",
                "contract address",
                "calldata",
                "call result",
                "L2 gas",
            )
        ):
            groups[name][-1][key] = value
    return groups


def calls(rows, contract):
    result = []
    for r in rows:
        require(
            not r["nested"]
            and r["call type"] == "Call"
            and r["contract name"] == contract,
            "nested, foreign or delegated call",
        )
        status, _, ret = r["call result"].partition(": ")
        require(status in ("success", "panic"), "unknown return status")
        if status == "panic":
            ret = re.sub(r"(0x[\da-f]+) \('[^']*'\)", r"\1", ret)
        result.append(
            {
                "name": r["name"],
                "calldata": values(r["calldata"]),
                "expect": values(ret),
                "status": status,
                "address": r["contract address"],
                "caller": r["caller address"],
            }
        )
    require(result, "no direct calls")
    return {"calls": result}


def signature(sc):
    # Numeric formatting and expected results cannot turn a training input into a holdout.
    if "foundry_test" in sc:
        return digest(
            [
                [
                    c[k]
                    for k in (
                        "contract name",
                        "name",
                        "depth",
                        "calldata",
                        "caller address",
                        "contract address",
                    )
                ]
                for c in sc["calls"]
            ]
        )
    return digest(
        [
            [
                c["name"],
                str(int(str(c.get("address", 0)), 0)),
                str(int(str(c.get("caller", 0)), 0)),
                [str(int(str(x), 0)) for x in c.get("calldata", [])],
            ]
            for c in sc["calls"]
        ]
    )


def zero_control(p, contract, path, filter_, tmp):
    report = tmp / "control.json"
    args = ["--test", filter_] if filter_ else []
    run(
        HC,
        "gas",
        "diff",
        p.member,
        "--run",
        *args,
        "--allow-unknown",
        "--replace",
        f"{contract}={path}",
        "--report",
        report,
    )
    doc = json.loads(report.read_bytes())
    pairs = [
        c
        for e in doc["entries"]
        if e["entry"].startswith(contract + ".")
        for c in e["calls"]
    ]
    require(
        doc["result"] == "complete"
        and pairs
        and not any(
            doc.get(k)
            for k in (
                "new_calls",
                "removed_calls",
                "failed_tests",
                "untraced",
                "warnings",
            )
        )
        and all(
            x["change"] == 0 and x["failed"]["old"] == x["failed"]["new"] for x in pairs
        ),
        "incomplete or nonzero control",
    )
    return {"calls": len(pairs), "delta": 0}


def discover(o):
    out = o.out.resolve()
    root = o.package.resolve()
    require(
        not out.exists() and not out.is_relative_to(root),
        "use a new directory outside workspace",
    )
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        copy(root, tmp / "workspace")
        p = Project(tmp / "workspace", o.member, offline=False)
        paths = p.build()
        stem = o.class_name or (next(iter(paths)) if len(paths) == 1 else None)
        require(stem in paths, "select --class-name from " + ", ".join(paths))
        target = paths[stem]
        raw = target.read_bytes()
        artifacts = list(p.target.glob("*.starknet_artifacts.json"))
        names = {
            c["contract_name"]
            for a in artifacts
            for c in json.loads(a.read_bytes())["contracts"]
            if c["artifacts"].get("sierra") == target.name
        }
        require(len(names) == 1, "ambiguous artifact")
        contract = names.pop()
        foundry = os.environ.get("HC_SNFORGE", "snforge")
        args = [
            foundry,
            "test",
            *([o.test] if o.test else []),
            "--trace-verbosity",
            "detailed",
            "--save-trace-data",
            "--color",
            "never",
            "--fuzzer-seed",
            "424242",
        ]
        text = run(*args, cwd=p.member).decode()
        groups = tests(text)
        runner = Runner()
        trace_paths = list(p.root.rglob("snfoundry_trace/*.json"))
        lengths = {}
        for path in trace_paths:

            def collect(obj):
                if isinstance(obj, dict):
                    if "entry_point" in obj:
                        ep = obj["entry_point"]
                        if ep.get("contract_name") == contract:
                            key = ep["function_name"], int(ep["contract_address"], 0)
                            lengths.setdefault(key, set()).add(ep["calldata_len"])
                    for child in obj.get("nested_calls", []):
                        if isinstance(child, dict):
                            collect(child.get("EntryPointCall", {}))

            collect(json.loads(path.read_bytes()))
        if o.foundry:
            from foundry import Harness

            replaced = Harness(p, contract).replay(raw, o.test, False)
            require(groups.keys() == replaced.keys(), "changed Foundry test inventory")
            for name, original in groups.items():
                require(
                    original
                    == [
                        {
                            k: v
                            for k, v in row.items()
                            if k not in ("event_sizes", "selector", "l1", "abi_words")
                        }
                        for row in replaced[name]
                    ],
                    "nonzero or changed release substitution for " + name,
                )
            groups = replaced
        accepted = {}
        excluded = {}
        seen = set()
        for name, rows in sorted(groups.items()):
            try:
                if o.foundry:
                    sc = {"foundry_test": name, "calls": rows}
                    sig = signature(sc)
                    require(sig not in seen, "duplicate scenario")
                    seen.add(sig)
                    accepted[name] = (
                        sc,
                        {
                            "sha256": digest(sc),
                            "calls": len(rows),
                            "nested": sum(r["nested"] for r in rows),
                            "origin": "Foundry native replay with original test cheatcodes",
                        },
                    )
                    continue
                sc = calls(rows, contract)
                for call in sc["calls"]:
                    valid = lengths.get((call["name"], int(call["address"], 0)), set())
                    require(
                        len(call["calldata"]) in valid,
                        "no matching calldata length in saved trace",
                    )
                sig = signature(sc)
                require(sig not in seen, "duplicate scenario")
                measured = runner.measure(raw, [sc])
                accepted[name] = (
                    sc,
                    {
                        "sha256": digest(sc),
                        "calls": len(rows),
                        "origin": "Foundry display replayed against release",
                        "runner_gas": sum(r["gas"] for r in measured["calls"]),
                        "foundry_l2": [r.get("L2 gas") for r in rows],
                    },
                )
                seen.add(sig)
            except (ValueError, KeyError, subprocess.TimeoutExpired) as e:
                excluded[name] = str(e)
        report = {
            "format": "hc-discovery/v1",
            "member": p.name,
            "artifact": stem,
            "contract": contract,
            "backend": "foundry" if o.foundry else "runner",
            "workspace": p.inputs["source"],
            "class_sha256": digest(raw),
            "scarb": p.version,
            "foundry": run(foundry, "--version").decode().strip(),
            "command": args,
            "excluded": excluded,
            "scenarios": {},
            "passed_without_trace": max(0, text.count("[PASS]") - len(groups)),
            "control": None,
            "suggestions": [
                "Add empty and maximum-length inputs",
                "Add a rejection followed by an independent state read",
                "Exercise longer stateful sequences",
            ],
        }
        if o.control:
            report["control"] = zero_control(p, contract, target, o.test, tmp)
        out.mkdir(parents=True)
        for i, (name, (sc, details)) in enumerate(accepted.items()):
            split_name = (
                "check"
                if (o.holdout and o.holdout in name) or (not o.holdout and i % 4 == 1)
                else "train"
            )
            path = f"{split_name}/{i:04d}.json"
            atomic(out / path, sc)
            report["scenarios"][path] = dict(details, test=name)
        atomic(out / "discovery.json", report)
        require(accepted, f"no replayable sequences, see {out}/discovery.json")
        return report
