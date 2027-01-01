"""Copy trusted workspaces, build through Scarb, replay with stock class compilation."""

import json
import os
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path

from history import atomic, digest, require

SCARB = os.getenv("HC_SCARB", "scarb")
HC = os.getenv("HC", "hc")
ORACLE = os.getenv("HC_ORACLE", "hc-oracle")
RUNNER = os.getenv("O2_RUN", "o2-run")
SKIP = {
    ".git",
    "target",
    ".snfoundry_cache",
    "snfoundry_trace",
    "node_modules",
    "__pycache__",
    ".ruff_cache",
}


def run(*argv, cwd=None, timeout=300):
    result = subprocess.run(
        argv, cwd=cwd, capture_output=True, timeout=timeout, check=False
    )
    if result.returncode:
        log = (result.stdout + b"\n" + result.stderr).decode(errors="replace")
        msg = next(
            (s for s in log.splitlines() if s.lower().startswith("error")), log[-800:]
        )
        raise ValueError(f"{Path(argv[0]).name} failed: {msg[:800]}")
    return result.stdout


def identity(tool):
    path = shutil.which(tool)
    require(path, f"missing {tool}")
    return digest(Path(path).read_bytes())


def files(root):
    for parent, dirs, names in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in SKIP)
        for n in sorted(names):
            p = Path(parent) / n
            if p.is_file():
                yield p


def contents(root):
    return digest(
        [(str(p.relative_to(root)), digest(p.read_bytes())) for p in files(root)]
    )


def copy(root, dest):
    require(not dest.resolve().is_relative_to(root.resolve()), "output inside project")
    shutil.copytree(root, dest, ignore=lambda _, names: SKIP.intersection(names))


class Project:
    def __init__(self, root, member=None, offline=True):
        root = root.resolve()
        self.root = root
        self.meta = json.loads(
            run(
                SCARB,
                "--quiet",
                *(["--offline"] if offline else []),
                "metadata",
                "--format-version",
                "1",
                cwd=root,
            )
        )
        ws = self.meta["workspace"]
        require(Path(ws["root"]).resolve() == root.resolve(), "use the workspace root")
        members = {
            p["name"]: p for p in self.meta["packages"] if p["id"] in ws["members"]
        }
        if not member and len(members) == 1:
            member = next(iter(members))
        require(member in members, "select --member from " + ", ".join(sorted(members)))
        self.name = member
        self.member = Path(members[member]["root"])
        require(self.member.is_relative_to(root), "member outside copied workspace")
        deps = []
        for p in self.meta["packages"]:
            path = Path(p["root"])
            if not path.is_relative_to(root):
                require(
                    not p["id"].split(" (")[-1].startswith("path+"),
                    "include local dependencies inside workspace",
                )
                deps.append((p["name"], p["version"], contents(path)))
        self.version = run(SCARB, "--version").decode().split()[1]
        self.inputs = {
            "source": contents(root),
            "deps": sorted(deps),
            "compiler": identity(SCARB),
            "environment": digest(
                {
                    k: v
                    for k, v in os.environ.items()
                    if k.startswith(("SCARB_", "CAIRO_", "HC_BUILD_"))
                }
            ),
            "version": self.version,
            "member": member,
            "profile": "release",
        }
        self.key = digest(self.inputs)
        self.target = Path(self.meta["target_dir"]) / "release"
        require(
            self.target.resolve().is_relative_to(root.resolve()),
            "external target directory",
        )
        self.builds = 0
        self.build_seconds = 0

    def build(self, stem=None, store=None, patch=""):
        key = [self.key, patch, stem]
        if store and (obj := store.get("build", key)) is not None:
            return obj.encode()
        start = time.monotonic()
        for p in self.target.glob("*.contract_class.json"):
            p.unlink()
        self.builds += 1
        try:
            run(
                SCARB, "--offline", "--release", "build", "-p", self.name, cwd=self.root
            )
        finally:
            self.build_seconds += time.monotonic() - start
        paths = {
            p.name.removesuffix(".contract_class.json"): p
            for p in sorted(self.target.glob("*.contract_class.json"))
        }
        if stem is None:
            return paths
        require(stem in paths, "select --class-name from " + ", ".join(paths))
        data = paths[stem].read_bytes()
        if store:
            store.put("build", key, data.decode())
        return data


def interface(raw):
    doc = json.loads(raw)
    points = doc["entry_points_by_type"]
    for group in points.values():
        for e in group:
            e.pop("function_idx")
    return digest([doc["contract_class_version"], doc["abi"], points])


def normalized(call):
    positions = {
        "Keccak": 3,
        "GetExecutionInfo": 2,
        "StorageWrite": 5,
        "StorageRead": 4,
        "EmitEvent": 4,
        "SendMessageToL1": 4,
        "LibraryCall": 5,
    }
    out = []
    for effect in call["effects"]:
        row = list(effect)
        require(row[0] in positions, "unknown effect " + str(row[0]))
        row[1] = int(row[1]) - int(row.pop(positions[row[0]]))
        require(row[1] >= 0, "unexpected syscall refund")
        out.append(row)
    return out


def storage(rows):
    """No cross-frame inference. Each row is one top-level invocation."""
    counts = Counter()
    sites = Counter()
    by_key = {}
    by_entry = {}
    for r in rows:
        entry = by_entry.setdefault(r["name"], Counter())
        last = {}
        seen = {}
        barrier = 0
        writes = Counter()
        prev = None
        for e in r["effects"]:
            if e[0] == "StorageRead":
                key = (str(r["address"]), str(e[2]), str(e[3]))
                stat = by_key.setdefault(key, Counter())
                stat["reads"] += 1
                if key in last:
                    previous_barrier, previous_writes = last[key]
                    if barrier != previous_barrier:
                        stat["across_barrier"] += 1
                    if writes[key] != previous_writes:
                        stat["across_write"] += 1
                    if key in seen:
                        stat["same_key"] += 1
                last[key] = (barrier, writes[key])
                entry["reads"] += 1
                counts["reads"] += 1
                if key in seen:
                    entry["repeated"] += 1
                    counts["repeated"] += 1
                    if seen[key] != e:
                        counts["different_result_or_charge"] += 1
                if prev == e and e[4] == "0":
                    entry["adjacent_successes"] += 1
                    counts["adjacent_successes"] += 1
                    sites[key] += 1
                seen[key] = e
            elif e[0] == "StorageWrite":
                entry["writes"] += 1
                counts["writes"] += 1
                key = (str(r["address"]), str(e[2]), str(e[3]))
                writes[key] += 1
                seen.pop(key, None)
            else:
                barrier += 1
                entry["barriers"] += 1
                counts["barriers"] += 1
                seen.clear()
            prev = e
    return dict(
        counts,
        by_entry=by_entry,
        repeated_keys=[
            dict(contract=a, domain=d, key=k, **v)
            for (a, d, k), v in sorted(by_key.items())
            if len(v) > 1
        ],
        sites=[
            {"contract": a, "domain": d, "key": k, "count": v}
            for (a, d, k), v in sites.most_common()
        ],
    )


def read_refinement(old, new, across_reads=False):
    # Only duplicate successful reads in the permitted read window. No inserts,
    # value substitutions, failed reads, reordered events, or deleted writes.
    if old["status"] != "success":
        return False
    i = 0
    window = []
    dropped = 0
    for e in old["effects"]:
        if i < len(new["effects"]) and e == new["effects"][i]:
            i += 1
        elif e in window:
            dropped += 1
        else:
            return False
        if e[0] == "StorageRead" and len(e) == 6 and e[4] == "0":
            if not across_reads:
                window.clear()
            window.append(e)
        else:
            window.clear()
    counts = Counter(old["syscalls"])
    counts["StorageRead"] -= dropped
    return (
        dropped > 0 and i == len(new["effects"]) and counts == Counter(new["syscalls"])
    )


def check_call(a, b, label, allow_reads=False):
    for k in ("address", "name", "status", "values", "context"):
        if a[k] != b[k]:
            raise ValueError(
                f"{label} changed {k} from {str(a[k])[:250]} to {str(b[k])[:250]}"
            )
    if a["effects"] != b["effects"] or a["syscalls"] != b["syscalls"]:
        require(
            allow_reads
            and read_refinement(
                a,
                b,
                allow_reads
                in (
                    "forward-map-read",
                    "reuse-projection",
                    "reuse-bitmap",
                    "read-window",
                ),
            ),
            label + " changed ordered effects",
        )


def compare(base, trial, allow_reads=False):
    require(base["interface"] == trial["interface"], "ABI or selectors changed")
    for i, (a, b) in enumerate(zip(base["calls"], trial["calls"], strict=True)):
        label = f"call {i} {a['name']}"
        check_call(a, b, label, allow_reads)
        require(
            b["gas"] <= a["gas"], f"{label} regressed from {a['gas']} to {b['gas']}"
        )


def regression_report(base, trial, scenarios, storage_model=False):
    """Check every frame even when the first regression is a gas-only change."""
    locations = [
        (j, i) for j, sc in enumerate(scenarios) for i in range(len(sc["calls"]))
    ]
    require(locations, "empty comparison")
    failures = []
    increases = []
    samples = []
    entries = {}
    interface_ok = base["interface"] == trial["interface"]
    policy = "read-window" if storage_model else False
    for (j, i), a, b in zip(locations, base["calls"], trial["calls"], strict=True):
        site = {"scenario": j, "call": i, "entry": a["name"], "status": a["status"]}
        row = entries.setdefault(
            a["name"],
            {
                "calls": 0,
                "before": 0,
                "after": 0,
                "cheaper": 0,
                "tied": 0,
                "dearer": 0,
                "reads_removed": 0,
            },
        )
        row["calls"] += 1
        row["before"] += a["gas"]
        row["after"] += b["gas"]
        delta = b["gas"] - a["gas"]
        row["dearer" if delta > 0 else "cheaper" if delta < 0 else "tied"] += 1
        if delta > 0:
            increases.append(
                {**site, "before": a["gas"], "after": b["gas"], "delta": delta}
            )
        sample = {
            **site,
            "before": a["gas"],
            "after": b["gas"],
            "delta": delta,
            "candidate_status": b["status"],
            "call_match": False,
        }
        samples.append(sample)
        try:
            check_call(a, b, f"scenario {j} call {i} {a['name']}", policy)
        except ValueError as e:
            failures.append({**site, "reason": str(e)})
        else:
            sample["call_match"] = True
            row["reads_removed"] += len(a["effects"]) - len(b["effects"])
    return {
        "format": "hc-class-comparison/v1",
        "policy": policy or "strict",
        "inputs": [digest(s) for s in scenarios],
        "interface_match": interface_ok,
        "effects_and_results_match": interface_ok and not failures,
        "non_regressing": not increases,
        "passed": interface_ok and not failures and not increases,
        "scope": "sampled calls at supplied gas budgets",
        "entries": entries,
        "totals": {
            k: sum(row[k] for row in entries.values())
            for k in next(iter(entries.values()))
        },
        "behavior_failures": failures,
        "gas_regressions": increases,
        "samples": samples,
    }


def budget_probes(runner, original, candidate, cases, old, new, storage_model):
    """Sample each entry per scenario from its own pre-call state."""
    groups, sites = [], []
    excluded = 0
    rows = iter(zip(old["calls"], new["calls"], strict=True))
    for j, sc in enumerate(cases):
        seen = set()
        calls = []
        for i, spec in enumerate(sc["calls"]):
            a, b = next(rows)
            key = (spec["name"], spec.get("address"), spec.get("vector"))
            if key not in seen and a["status"] == b["status"] == "success":
                seen.add(key)
                x, y = a["gas"], b["gas"]
                # A refund can make net consumption smaller than the charge
                # needed to enter the function. Such a budget cannot run.
                floor = max(a["entry_cost"], b["entry_cost"])
                ceiling = spec.get("gas", 1 << 40)
                anchors = {x - 1, x, x + 1, y - 1, y, y + 1, (x + y) // 2}
                excluded += sum(g < floor for g in anchors)
                for gas in sorted(anchors | {floor, floor + 1}):
                    if floor <= gas <= ceiling:
                        probe = dict(spec, gas=gas, probe_only=True, probe_status=True)
                        probe.pop("expect", None)
                        calls.append(probe)
                        sites.append((j, i, gas, a, b))
            calls.append(spec)
            sites.append((j, i, None, a, b))
        groups.append(dict(sc, calls=calls))
    left, right = [
        runner.measure(raw, groups, observe=True)["calls"]
        for raw in (original, candidate)
    ]
    counts = Counter()
    differences = []
    for (j, i, gas, ref_a, ref_b), a, b in zip(sites, left, right, strict=True):
        if gas is None:
            require(
                a == ref_a and b == ref_b,
                f"probe interference in scenario {j} call {i}",
            )
            continue
        label = f"scenario {j} call {i} {a['name']} budget {gas}"
        if a["status"] != b["status"]:
            kind = "lost_success" if a["status"] == "success" else "gained_success"
        else:
            try:
                check_call(a, b, label, "read-window" if storage_model else False)
            except ValueError:
                kind = "changed_" + a["status"]
            else:
                kind = "dearer_" + a["status"] if b["gas"] > a["gas"] else "matched"
        counts[kind] += 1
        if kind != "matched":
            differences.append(
                {
                    "scenario": j,
                    "call": i,
                    "entry": a["name"],
                    "budget": gas,
                    "kind": kind,
                    "before": a["gas"],
                    "after": b["gas"],
                    "incumbent_status": a["status"],
                    "candidate_status": b["status"],
                    "left": digest(a),
                    "right": digest(b),
                }
            )
    require(counts, "no successful pair for budget probes")
    return {
        "policy": "first jointly successful call per scenario, address, entry and vector; consumption +/- 1, midpoint, common entry floor and floor + 1",
        "below_entry_floor": excluded,
        "probes": sum(counts.values()),
        "counts": dict(counts),
        "differences": differences,
        "passed": not differences,
    }


class Runner:
    def __init__(self, store=None):
        self.store = store
        self.key = [
            identity(ORACLE),
            identity(RUNNER),
            digest(Path(__file__).read_bytes()),
            "stock-v3",
        ]
        self.seconds = 0

    def measure(self, raw, scenarios, *, observe=False):
        # The incumbent enforces independent expectations. For comparison only,
        # collect the candidate's actual outcomes so we can report every mismatch.
        key = [self.key, digest(raw), digest(scenarios), observe]
        if self.store and (data := self.store.get("execution", key)) is not None:
            return data
        start = time.monotonic()
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            path = d / "class.json"
            path.write_bytes(raw)
            run(ORACLE, "class-inputs", path, "-o", d / "inputs")
            entry_costs = json.loads((d / "inputs/input.entries.json").read_bytes())
            run(ORACLE, "class-casm", path, "-o", d / "stock.json")
            words = len(json.loads((d / "stock.json").read_bytes())["bytecode"])
            results = []
            for sc in scenarios:
                request = dict(sc, include_effects=True)
                if observe:
                    request["calls"] = [
                        dict(call, probe_status=True) for call in sc["calls"]
                    ]
                    for call in request["calls"]:
                        call.pop("expect", None)
                atomic(d / "calls.json", request)
                doc = json.loads(
                    run(
                        RUNNER,
                        "contract",
                        d / "inputs/input.sierra.json",
                        "--entry-costs",
                        d / "inputs/input.entries.json",
                        "--class",
                        path,
                        "--stock",
                        d / "stock.json",
                        "--scenario",
                        d / "calls.json",
                    )
                )
                require(doc["stock_words"] == words, "stock class mismatch")
                for spec, row in zip(sc["calls"], doc["calls"], strict=True):
                    name = spec["name"]
                    require(
                        row["name"] == name
                        and (observe or row["status"] == spec.get("status", "success")),
                        f"{name} status mismatch",
                    )
                    gas = row["gas_consumed"]
                    require(
                        gas >= 0
                        and row["gas_counter"] + gas == spec.get("gas", 1 << 40),
                        f"{name} accounting error",
                    )
                    if not observe and "expect" in spec:
                        require(
                            [int(str(v), 0) for v in spec["expect"]]
                            == [int(str(v), 0) for v in row["values"]],
                            f"{name} expected result mismatch",
                        )
                    results.append(
                        {
                            "context": row.get("execution_context"),
                            "entry_cost": entry_costs[str(row["statement"])],
                            "name": name,
                            "address": spec.get("address"),
                            "gas": gas,
                            "status": row["status"],
                            "values": row["values"],
                            "effects": normalized(row),
                            "syscalls": row["syscalls"],
                            "steps": row["steps"],
                        }
                    )
        data = {
            "interface": interface(raw),
            "words": words,
            "felts": len(json.loads(raw)["sierra_program"]),
            "bytes": len(raw),
            "calls": results,
        }
        self.seconds += time.monotonic() - start
        if self.store:
            self.store.put("execution", key, data)
        return data


def verify(source, folder):
    folder.mkdir()
    src = folder / "source.contract_class.json"
    dst = folder / "candidate.contract_class.json"
    bundle = folder / "bundle"
    atomic(src, source)
    run(HC, "optimize", src, "--contract", "-o", bundle, timeout=1800)
    run(
        ORACLE,
        "class-repack",
        src,
        bundle / "program.sierra.json",
        "--pass-gas",
        "--compute",
        "-o",
        dst,
    )
    return replay_proof(source, folder)


def replay_proof(source, folder):
    src = folder / "source.contract_class.json"
    dst = folder / "candidate.contract_class.json"
    bundle = folder / "bundle"
    report = json.loads(
        run(
            HC,
            "verify",
            bundle,
            "--against",
            src,
            "--contract",
            "--class",
            dst,
            "--json",
            timeout=1800,
        )
    )
    atomic(folder / "verify.json", report)
    entries = sum(map(len, json.loads(source)["entry_points_by_type"].values()))
    require(
        entries
        and report["never_dearer"]["entries"] == list(range(entries))
        and report["not_compared"] is None
        and src.read_bytes() == source
        and digest(dst.read_bytes()) == report["class"]["file_sha256"],
        "incomplete Sierra comparison",
    )
    return dst.read_bytes()


def comparison_series(reports):
    """Join ordered comparison receipts. No new execution or boundary inference."""
    require(reports, "empty comparison series")
    first = reports[0]
    previous = first["incumbent"]
    inputs = first["inputs"]
    points = []
    baseline = last = None
    for index, report in enumerate(reports):
        require(report["format"] == "hc-class-comparison/v1", "wrong report format")
        require(report["inputs"] == inputs and inputs, "scenario digest mismatch")
        require(report["policy"] == first["policy"], "comparison policy mismatch")
        require(report["incumbent"] == previous, "disconnected class chain")
        require(report["effects_and_results_match"] and report["interface_match"],
                "behavior mismatch")
        samples = report.get("samples")
        require(samples and len(samples) == report["totals"]["calls"], "missing call samples")
        sites = []
        before, after = [], []
        for s in samples:
            j, i = s["scenario"], s["call"]
            require(0 <= j < len(inputs) and i >= 0, "bad scenario or call index")
            require(s["call_match"] and s["status"] == s["candidate_status"],
                    "call behavior mismatch")
            require(s["delta"] == s["after"] - s["before"], "bad gas delta")
            sites.append((j, i, s["entry"], s["status"]))
            before.append(s["before"])
            after.append(s["after"])
        require(sum(before) == report["totals"]["before"]
                and sum(after) == report["totals"]["after"], "bad gas totals")
        if index == 0:
            order = sites
            expected = [(j, i) for j in range(len(inputs))
                        for i in range(sum(site[0] == j for site in sites))]
            require([(s[0], s[1]) for s in sites] == expected
                    and len({s[0] for s in sites}) == len(inputs), "invalid sample order")
            baseline = before
            points.append({"class": previous, "gas": sum(before), "calls": before})
        else:
            require(sites == order and before == last, "disconnected call samples")
        deltas = [x - y for x, y in zip(after, baseline, strict=True)]
        previous, last = report["candidate"], after
        points.append({
            "class": previous, "gas": sum(after), "calls": after,
            "delta_from_start": sum(deltas),
            "cheaper_from_start": sum(d < 0 for d in deltas),
            "dearer_from_start": sum(d > 0 for d in deltas),
            "step_passed": report["passed"],
            "boundary_passed": report.get("boundaries", {}).get("passed"),
            "report_digest": digest(report),
        })
    return {"format": "hc-comparison-series/v1", "inputs": inputs,
            "policy": first["policy"], "sites": order, "points": points}
