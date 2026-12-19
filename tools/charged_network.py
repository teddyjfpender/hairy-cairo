"""Witness finite paths through recursive call graphs under the installed reserve policy."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

import charged_network_image as image
from charged_runs import _digest, _same
from funded_coverage import GUARD, WALLETS
from semantic_coverage import encoded, require

ROOT = Path(__file__).resolve().parents[1]
# Entries, reference statements, calls, instructions including RET, allocations.
FLOOR = {
    "loop_sum": (8, 188, 16, 264, 12),
    "closures": (8, 253, 15, 321, 10),
    "loop_break": (12, 448, 21, 434, 14),
    "mutual_recursion": (9, 251, 17, 347, 11),
    "recursion_fib": (5, 156, 13, 486, 8),
}
# Number of metered operations and range-check sites.
SCOPES = {
    "loop_sum": (11, 6),
    "closures": (10, 6),
    "loop_break": (21, 15),
    "mutual_recursion": (16, 4),
    "recursion_fib": (6, 2),
}
PINS = {
    "2.19.6": {"reference": "61142065b5544876a2c5a2002bb5a3d0875028601fd4d17288d8519752473b60",
               "native": "5c7b4bf9d70fed169fc32c51743b15d27f5fd7967229ef366d3aecff3d908bdf"},
    "2.22.0": {"reference": "8b5c52af2c7a39070fefac4b68fa276c4f669d721024282ec719b68eeffdea68",
               "native": "55de2cfbe7d7ef9faafe5a2bfd4ac8a99d654bcd6b15076b114e8b32cfee2e33"},
}
THEOREM = "HairyCairoChecker.V1.Charged.Network."


def _selection(base, scratch, paired):
    for name in FLOOR:
        work = scratch / name
        yield name, "reference", base / name, work
        if paired:
            yield name, "native", work / "native", work / "native"


def _expected(version, name, route, program, work, row):
    where = f"{version}/{name}/{route}"
    entries, statements, runs, steps, allocations = FLOOR[name]
    require(row["status"] == "conditional" and
            _same((row["functions"], row["statements"]), (entries, statements)),
            f"{where}: guarded result must stay distinct from unrestricted typing")
    prices, ranges = SCOPES[name]
    if route == "native" and name == "closures":
        statements, prices = 239, 11
    scopes = dict(allocation=1, gas_metadata=prices, range_check=ranges)
    files = dict(sierra=program / "program.sierra.json", casm=program / "program.casm.json",
                 certificate=work / "cert.json", meta=work / "meta.json", costs=work / "costs.json")
    hashes = {key: _digest(path) for key, path in files.items()}
    backend = dict(format="hc-check/sierra-casm/v1", mode="metered", scope="complete", kernel=True,
                   proof_scopes=scopes, **{k + "_sha256": v for k, v in hashes.items()})
    require(_same(row["operations"][route]["backend"], backend), f"{where}: detached recursive backend")
    hashes.update(trials=_digest(work / "charged-network.json"))
    lir = None
    if route == "native":
        receipt = work / "lir-receipt.json"
        lir = dict(lir=_digest(work / "lir.json"), certificate=_digest(work / "lir-cert.json"),
                   receipt=_digest(receipt), theorem=THEOREM+"placed")
        bound = row["native_lir"]
        require(_same(bound, json.loads(receipt.read_bytes())) and bound["metered"] is True
                and bound["format"] == "hc-check/lir-sierra/v1" and bound["upstream"] == "cairo-lang-"+version
                and _same((bound["functions"], bound["statements"]), (entries, statements))
                and bound["sierra_sha256"] == hashes["sierra"] and bound["lir_sha256"] == lir["lir"]
                and bound["certificate_sha256"] == lir["certificate"], f"{where}: detached LIR evidence")
    return dict(case=name, profile=version, sha256=hashes, entries=entries, statements=statements,
                runs=runs, steps=steps, allocations=allocations, lir=lir, reserve=WALLETS[name],
                guard=GUARD, theorem=THEOREM+"progress", machine=THEOREM+"Realized.total",
                coverage=THEOREM+"Batch.total")


def _attach(version, base, scratch, rows, paired, reports):
    by_name = {r["case"]: r for r in rows}
    require(len(by_name) == len(rows) and FLOOR.keys() <= by_name.keys()
            and all("network_executions" not in r for r in rows), "duplicate, missing or stale recursive entry")
    selected = list(_selection(base, scratch, paired))
    require(len(reports) == len(selected), "missing or surplus recursive report")
    pending = {name: {} for name in FLOOR}
    for report, (name, route, program, work) in zip(reports, selected, strict=True):
        expected = _expected(version, name, route, program, work, by_name[name])
        require(_same(report, expected), f"{version}/{name}/{route}: changed recursive evidence")
        pending[name][route] = report
    for name, evidence in pending.items():
        by_name[name]["network_executions"] = evidence
    return review(version, rows, paired)


def review(version, rows, paired):
    """Every admissible execution must use the installed per-entry guard."""
    routes = ("reference", "native") if paired else ("reference",)
    ledgers = {route: [] for route in routes}
    names = [row["case"] for row in rows if "network_executions" in row]
    require(len(names) == len(set(names)) and set(names) == FLOOR.keys(),
            "missing, duplicate or unexpected recursive execution")
    for row in rows:
        if "network_executions" not in row:
            continue
        name = row["case"]
        evidence = row["network_executions"]
        require(row['status'] == 'conditional' and set(evidence) == set(routes),
                f"{name}: wrong recursive routes or unguarded classification")
        for route, proof in evidence.items():
            where = f"{version}/{name}/{route}"
            bound = row["funded"][route]
            require(bound.get("policy") == "entry-reserve" and bound.get("guard") == GUARD and
                    _same(bound["backend"], row["operations"][route]["backend"]) and proof["case"] == name and
                    proof["profile"] == version and proof["guard"] == bound["guard"] and
                    _same(proof["entries"], bound["functions"]) and
                    _same(proof["statements"], bound["statements"]), f"{where}: detached counter policy")
            limits = bound["limits"]
            require(_same([x["wallet"] for x in limits], proof["reserve"]) and
                    _same([x["headroom"] for x in limits], proof["reserve"]),
                    f"{where}: incorrect reserve or headroom")
            require(all(proof["sha256"][key] == bound["backend"][key+"_sha256"]
                        for key in ("sierra", "casm", "certificate", "meta", "costs")),
                    f"{where}: changed recursive artifacts")
            lir = proof["lir"]
            require((route == "reference" and lir is None) or
                    (route == "native" and lir["lir"] == bound["lir_sha256"] and
                     lir["certificate"] == bound["lir_certificate_sha256"]), f"{where}: recursive placement")
            ledgers[route].append((name, proof))
    summary = {}
    for route, ledger in ledgers.items():
        digest = sha256(encoded(sorted(ledger))).hexdigest()
        require(digest == PINS[version][route], f"{version}/{route}: unreviewed recursive assignments {digest}")
        summary[route] = dict(programs=len(ledger), **{
            key: sum(proof[key] for _, proof in ledger)
            for key in ("entries", "statements", "runs", "steps", "allocations")})
    return summary


def verify(version, base, scratch, rows, paired):
    """Run after building metered artifacts and before deleting their scratch files."""
    require(version in ("2.19.6", "2.22.0") and type(paired) is bool and
            FLOOR.keys() == image.PAID.keys() == image.INPUTS.keys() == image.HELPERS.keys() ==
            image.BOUND.keys() == SCOPES.keys() and FLOOR.keys() <= WALLETS.keys(),
            "unreviewed recursive proof selection")
    base, scratch = Path(base).resolve(), Path(scratch).resolve()
    for name, route, program, work in _selection(base, scratch, paired):
        image.propose(name, program, work, route == "native")
    check = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                            "--run", "../tools/check_charged_network.lean", version, base, scratch,
                            "--paired" if paired else "--reference", *FLOOR],
                           cwd=ROOT / "checker", text=True, capture_output=True, timeout=300)
    require(check.returncode == 0,
            f"{version}: recursive checks failed: {check.stdout[-400:]} {check.stderr[:400]}")
    return _attach(version, base, scratch, rows, paired, [json.loads(s) for s in check.stdout.splitlines()])
