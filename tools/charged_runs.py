"""Attach guarded, gas-charged proofs without changing any unconditional floor."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

import charged_image
from semantic_coverage import encoded
from stone_image import require

ROOT = Path(__file__).resolve().parents[1]

# Entries, statements, admissible calls, CPU instructions through RET,
# observed allocations, withdrawal, headroom and solved user-entry reserves.
FLOOR = {
    "felt_div": (6, 110, 20, 789, 12, 1970, 800, [3170, 3670, 1870]),
    "u16_math": (7, 146, 23, 4813, 16, 3890, 700, [3070, 3570, 1870]),
    "u256_divmod": (7, 148, 23, 5825, 15, 8560, 800, [3470, 4070, 1970]),
}
SCOPES = {
    "felt_div": dict(allocation=1, gas_metadata=4, range_check=1),
    "u16_math": dict(allocation=1, gas_metadata=8, range_check=4),
    "u256_divmod": dict(allocation=1, deferred=1, gas_metadata=8, range_check=5),
}
# Bind the complete run receipt, each trial image and all installed backend digests.
PINS = {
    "2.19.6": {"reference": "5d12c1a7fe6b0f28564801f6481da3efabb3eefe7c769109f0c4d5b35ad49517",
               "native": "9a9de33978661f6f0ac1345b99bb40068cc1df2a27da808b28e22da070f268ac"},
    "2.22.0": {"reference": "ab244a177c65cdc4f9c2a63a6ddfef0c084280308db0a24304042c63526e1b76",
               "native": "ad3fde45cfa34d72e3d7c21c93c48571d972aa16f368e04965f1314b37c2010f"},
}
THEOREM = "HairyCairoChecker.V1.Charged."


def _same(left, right):
    # Do not permit booleans, integers and floats to substitute for one another.
    return json.dumps(left, sort_keys=True) == json.dumps(right, sort_keys=True)


def _digest(path):
    return sha256(path.read_bytes()).hexdigest()


def _selection(base, scratch, paired):
    for name in FLOOR:
        work = scratch / name
        yield name, "reference", base / name, work
        if paired:
            yield name, "native", work / "native", work / "native"


def _expected(version, name, route, source, program, work, row):
    where = f"{version}/{name}/{route}"
    entries, statements, runs, steps, allocations, withdrawal, headroom, reserve = FLOOR[name]
    require(row["status"] == "conditional" and
            _same((row["functions"], row["statements"]), (entries, statements)),
            f"{where}: guarded result must stay distinct from unrestricted typing")
    files = dict(sierra=program / "program.sierra.json", casm=program / "program.casm.json",
                 certificate=work / "cert.json", meta=work / "meta.json", costs=work / "costs.json")
    hashes = {key: _digest(path) for key, path in files.items()}
    backend = dict(format="hc-check/sierra-casm/v1", mode="metered", scope="complete", kernel=True,
                   proof_scopes=SCOPES[name], **{k + "_sha256": v for k, v in hashes.items()})
    require(_same(row["operations"][route]["backend"], backend), f"{where}: detached charged backend")
    hashes.update(observation=_digest(source / "run.json"), trials=_digest(work / "charged-runs.json"))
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
                runs=runs, steps=steps, allocations=allocations, lir=lir, reserve=reserve,
                withdrawal=withdrawal, headroom=headroom, excluded=2,
                guard="entry-counter-plus-headroom-lt-2^64", theorem=THEOREM+"progress",
                machine=THEOREM+"Realized.total", coverage=THEOREM+"Batch.total",
                refusal=THEOREM+"Boundary.excluded")


def _attach(version, base, scratch, rows, paired, reports):
    by_name = {r["case"]: r for r in rows}
    require(len(by_name) == len(rows) and FLOOR.keys() <= by_name.keys()
            and all("charged_executions" not in r for r in rows), "duplicate, missing or stale charged entry")
    selected = list(_selection(base, scratch, paired))
    require(len(reports) == len(selected), "missing or surplus charged report")
    pending = {name: {} for name in FLOOR}
    for report, (name, route, program, work) in zip(reports, selected, strict=True):
        expected = _expected(version, name, route, base / name, program, work, by_name[name])
        require(_same(report, expected), f"{version}/{name}/{route}: changed charged evidence")
        pending[name][route] = report
    for name, evidence in pending.items():
        by_name[name]["charged_executions"] = evidence
    return review(version, rows, paired)


def review(version, rows, paired):
    """An admissible run or an excluded example must use the installed per-entry guard."""
    routes = ("reference", "native") if paired else ("reference",)
    ledgers = {route: [] for route in routes}
    names = [row["case"] for row in rows if "charged_executions" in row]
    require(len(names) == len(set(names)) and set(names) == FLOOR.keys(),
            "missing, duplicate or unexpected charged execution")
    for row in rows:
        if "charged_executions" not in row:
            continue
        name = row["case"]
        evidence = row["charged_executions"]
        require(set(evidence) == set(routes), f"{name}: wrong charged routes")
        for route, proof in evidence.items():
            where = f"{version}/{name}/{route}"
            bound = row["funded"][route]
            require(bound.get("policy") == "net-refund" and proof["case"] == name and
                    proof["profile"] == version and proof["guard"] == bound["guard"] and
                    _same(proof["entries"], bound["functions"]) and
                    _same(proof["statements"], bound["statements"]), f"{where}: detached counter policy")
            limits = bound["limits"]
            require(_same([x["wallet"] for x in limits[:3]], proof["reserve"]) and
                    _same([x["headroom"] for x in limits], [proof["headroom"]]*3+[0]*(len(limits)-3)),
                    f"{where}: incorrect reserve or headroom")
            require(all(proof["sha256"][key] == bound["backend"][key+"_sha256"]
                        for key in ("sierra", "casm", "certificate", "meta", "costs")),
                    f"{where}: changed charged artifacts")
            lir = proof["lir"]
            require((route == "reference" and lir is None) or
                    (route == "native" and lir["lir"] == bound["lir_sha256"] and
                     lir["certificate"] == bound["lir_certificate_sha256"]), f"{where}: charged placement")
            ledgers[route].append((name, proof))
    summary = {}
    for route, ledger in ledgers.items():
        digest = sha256(encoded(sorted(ledger))).hexdigest()
        require(digest == PINS[version][route], f"{version}/{route}: unreviewed charged assignments {digest}")
        summary[route] = dict(programs=len(ledger), **{
            key: sum(proof[key] for _, proof in ledger)
            for key in ("entries", "statements", "runs", "steps", "allocations", "excluded")})
    return summary


def verify(version, base, scratch, rows, paired):
    """Run after building metered artifacts and before deleting their scratch files."""
    require(version in ("2.19.6", "2.22.0") and type(paired) is bool and
            FLOOR.keys() == charged_image.PROGRAMS.keys() == SCOPES.keys(),
            "unreviewed charged proof selection")
    base, scratch = Path(base).resolve(), Path(scratch).resolve()
    for name, _, program, work in _selection(base, scratch, paired):
        charged_image.propose(name, program, work)
    check = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                            "--run", "../tools/check_charged.lean", version, base, scratch,
                            "--paired" if paired else "--reference", *FLOOR],
                           cwd=ROOT / "checker", text=True, capture_output=True, timeout=300)
    require(check.returncode == 0,
            f"{version}: charged checks failed: {check.stdout[-400:]} {check.stderr[:400]}")
    return _attach(version, base, scratch, rows, paired, [json.loads(s) for s in check.stdout.splitlines()])
