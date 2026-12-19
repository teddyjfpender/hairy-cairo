"""Bind sampled, fully replayed deterministic entries to metered coverage.

Each requested route uses independently parsed program and certificate bytes.
Native u512_divmod has a different return policy and is excluded from this set.
"""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

import typed_image
from stone_image import require

ROOT = Path(__file__).resolve().parents[1]

# Entries, statements, distinct calls, instructions through RET.
REFERENCE = {
    "ap_revocation": (2, 14, 3, 13),
    "conversions": (2, 81, 7, 226),
    "gas_balance": (1, 6, 3, 12),
    "i128_ops": (3, 177, 8, 442),
    "int_consts": (4, 62, 5, 56),
    "sint_ops": (6, 589, 11, 1234),
    "sn_addresses": (4, 63, 8, 157),
    "u512_divmod": (3, 120, 4, 1116),
}
NATIVE = {
    "ap_revocation": (2, 14, 3, 13),
    "conversions": (2, 81, 7, 226),
    "gas_balance": (1, 6, 3, 12),
    "i128_ops": (3, 179, 8, 442),
    "int_consts": (4, 62, 5, 56),
    "sint_ops": (6, 597, 11, 1234),
    "sn_addresses": (4, 63, 8, 157),
}
# Bind the ordered per-program digests of the complete sparse assignments.
# Native assignments currently coincide across releases. The checked LIR,
# Sierra, CASM, metadata and certificates remain bound per release below.
PINS = {
    "2.19.6": "44430fbf3be4458b2308ddd3ed5c10cccdde92871043afa40adb445b12fc89a2",
    "2.22.0": "8c09c5906096f298e9cce6c4949b7fba72a5eab2fad02463bfe45d720ae9d9b1",
    "native": "0b204550132a778f89785c5635dc693a5055702116b60acb0524b799e664130d",
}


def _same(left, right):
    # True, 1 and 1.0 are different proof fields.
    return json.dumps(left, sort_keys=True) == json.dumps(right, sort_keys=True)


def _digest(path):
    return sha256(path.read_bytes()).hexdigest()


def _selection(base, scratch, paired):
    for name in REFERENCE:
        work = scratch / name
        yield name, "reference", base / name, work
        if paired and name in NATIVE:
            yield name, "native", work / "native", work / "native"


def _expected(version, name, route, source, program, work, row):
    where = f"{version}/{name}/{route}"
    entries, statements, runs, steps = (NATIVE if route == "native" else REFERENCE)[name]
    require(row["status"] == "typed" and _same((row["functions"], row["statements"]), REFERENCE[name][:2]),
            f"{where}: missing deterministic typing or changed reference scope")
    files = dict(sierra=program / "program.sierra.json", casm=program / "program.casm.json",
                 certificate=work / "cert.json", meta=work / "meta.json", costs=work / "costs.json")
    hashes = {key: _digest(path) for key, path in files.items()}
    backend = row["operations"][route]["backend"]
    require(backend["format"] == "hc-check/sierra-casm/v1" and backend["kernel"] is True
            and backend["mode"] == "metered" and backend["scope"] == "complete"
            and all(backend[key + "_sha256"] == value for key, value in hashes.items()),
            f"{where}: typed run detached from backend")
    hashes.update(observation=_digest(source / "run.json"), trials=_digest(work / "typed-runs.json"))
    lir = None
    if route == "native":
        receipt = work / "lir-receipt.json"
        lir = dict(lir=_digest(work / "lir.json"), certificate=_digest(work / "lir-cert.json"),
                   receipt=_digest(receipt), theorem="HairyCairoChecker.V1.TypedRuns.Batch.native")
        bound = row["native_lir"]
        require(_same(bound, json.loads(receipt.read_bytes())) and bound["metered"] is True
                and bound["format"] == "hc-check/lir-sierra/v1" and bound["upstream"] == "cairo-lang-" + version
                and _same((bound["functions"], bound["statements"]), (entries, statements))
                and bound["sierra_sha256"] == hashes["sierra"] and bound["lir_sha256"] == lir["lir"]
                and bound["certificate_sha256"] == lir["certificate"], f"{where}: detached LIR evidence")
    return dict(case=name, profile=version, sha256=hashes, entries=entries, statements=statements,
                runs=runs, steps=steps, lir=lir, theorem="HairyCairoChecker.V1.TypedRuns.Realized.total",
                coverage="HairyCairoChecker.V1.TypedRuns.Batch.total")


def _attach(version, base, scratch, rows, paired, reports):
    """Validate the full suite before attaching any positive evidence."""
    by_name = {row["case"]: row for row in rows}
    require(len(by_name) == len(rows) and REFERENCE.keys() <= by_name.keys()
            and all("typed_executions" not in row for row in rows), "duplicate, missing or stale typed run row")
    selected = list(_selection(base, scratch, paired))
    require(len(reports) == len(selected), "missing or surplus typed run reports")
    pending = {name: {} for name in REFERENCE}
    for report, (name, route, program, work) in zip(reports, selected, strict=True):
        expected = _expected(version, name, route, base / name, program, work, by_name[name])
        require(_same(report, expected), f"{version}/{name}/{route}: changed typed execution evidence")
        pending[name][route] = report
    summary = {}
    for route in (("reference", "native") if paired else ("reference",)):
        proofs = [group[route] for group in pending.values() if route in group]
        assignments = [(p["case"], p["sha256"]["trials"]) for p in proofs]
        pin = sha256(json.dumps(assignments, separators=(",", ":")).encode()).hexdigest()
        require(pin == PINS[version if route == "reference" else route],
                f"{version}/{route}: unreviewed typed assignments {pin}")
        summary[route] = dict(programs=len(proofs), **{
            field: sum(p[field] for p in proofs) for field in ("entries", "statements", "runs", "steps")})
    for name, evidence in pending.items():
        by_name[name]["typed_executions"] = evidence
    return summary


def verify(version, base, scratch, rows, paired):
    """Propose and check all sampled calls while the coverage scratch files exist."""
    require(version in ("2.19.6", "2.22.0") and type(paired) is bool and
            REFERENCE.keys() == typed_image.OUTPUTS.keys() and NATIVE.keys() == REFERENCE.keys() - {"u512_divmod"},
            "unreviewed deterministic replay selection")
    base, scratch = Path(base).resolve(), Path(scratch).resolve()
    for name, _, program, work in _selection(base, scratch, paired):
        typed_image.propose(name, program, work)
    check = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                            "--run", "../tools/check_typed_runs.lean", version, base, scratch,
                            "--paired" if paired else "--reference", *REFERENCE],
                           cwd=ROOT / "checker", text=True, capture_output=True, timeout=300)
    require(check.returncode == 0, f"{version}: typed runs failed: {check.stdout[-400:]} {check.stderr[:400]}")
    return _attach(version, base, scratch, rows, paired, [json.loads(s) for s in check.stdout.splitlines()])
