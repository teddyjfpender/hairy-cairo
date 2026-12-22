"""Exercise v1 certificate schema and lexical failures independently of semantic forgeries.

Each mutation starts with a fresh, completely checked metered program. A malformed JSON
document or UTF-8 stream fails at the input boundary with exit 2. A valid JSON value with
an invalid certificate shape must fail with exit 1 before a semantic check can use defaults.
"""
from __future__ import annotations

import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_registry_forgeries import (  # noqa: E402
    CORPUS, HISTORICAL, LEGACY_VERSION, MODES, PROFILE, UPSTREAM_VERSION, Trial,
    encode, invoke, require,
)


def shapes(trial):
    """Return typed mutations grouped separately from lexical errors."""
    for label, reason, location, change in [
        ("extra-field", "unexpected or missing certificate field", (), {"extra": 0}),
        ("unrecognised-binding", "unexpected or missing input field", ("inputs",), {"gas": "unused"}),
        ("empty-input", "empty inputs.sierra", ("inputs",), {"sierra": ""}),
        ("function-extra", "unexpected or missing function field", ("functions", 0), {"entry": 0}),
        ("statement-extra", "unexpected or missing statement field", ("statements", "plain"), {"extra": 0}),
        ("misplaced-align", "unexpected or missing statement field", ("statements", "plain"), {"align": 0}),
        ("branch-extra", "unexpected or missing branch field", ("statements", "call", "branches", 0),
         {"extra": 0}),
        ("unknown-case", "expected a natural AP change or unknown", ("statements", "call", "branches", 0),
         {"ap_change": "UNKNOWN"}),
        ("null-change", "expected a natural AP change or unknown", ("statements", "call", "branches", 0),
         {"ap_change": None}),
        ("negative-change", "expected a natural AP change or unknown", ("statements", "call", "branches", 0),
         {"ap_change": -1}),
        ("hint-extra", "unexpected or missing hint field", ("statements", "hinted", "hints", 0),
         {"extra": 0}),
        ("justification-extra", "unexpected or missing hint justification field",
         ("statements", "hinted", "hints", 0, "constrained_by"), {"reason": "unverified"}),
        ("two-constructors", "expected a single expression constructor",
         ("functions", 0, "params", 0, 0), {"imm": "0"}),
        ("cell-extra", "unexpected or missing cell field",
         ("functions", 0, "params", 0, 0, "deref"), {"extra": 0}),
    ]:
        cert = deepcopy(trial.cert)
        node = cert
        for key in location:
            if key == "call":
                node = next(s for s in node if s["impl"] == "function_call"
                            and s["branches"][0]["ap_change"] == "unknown")
            elif key == "plain":
                node = next(s for s in node if "align" not in s)
            elif key == "hinted":
                node = next(s for s in node if s["hints"])
            else:
                node = node[key]
        node.update(change)
        yield label, reason, cert
    for label, reason in [("missing-align", "unexpected or missing alignment statement field"),
                          ("bad-align", "")]:
        cert = deepcopy(trial.cert)
        s = next(s for s in cert["statements"] if s.get("align") == 0)
        if label == "missing-align":
            del s["align"]
        else:
            s["align"] = []
        yield label, reason, cert
    cert = deepcopy(trial.cert)
    ref = cert["functions"][0]["params"][0][0]
    cell = ref.pop("deref")
    ref.update(double_deref=[cell, 0, 0])
    yield "long-double-deref", "double_deref: expected exactly a cell and offset", cert


def lexical(t):
    """Produce invalid raw bytes. A JSON object builder cannot encode duplicate keys."""
    raw = encode(t.cert)
    yield "certificate", "invalid-encoding", b"\xff" + raw, "invalid UTF-8"
    yield "certificate", "unexpected-character", b"?" + raw, "unexpected input"
    for key in ("scope", "entry_pc", "pc", "ap_change", "lemma", "off"):
        marker = json.dumps(key).encode() + b":"
        require(marker in raw, f"missing control for duplicate {key}")
        escaped = ('"\\u%04x' % ord(key[0]) + key[1:] + '":').encode()
        yield "certificate", "duplicate-" + key, raw.replace(marker, escaped + b"null," + marker, 1), \
            "duplicate object key"
    for field in ("sierra", "casm", "meta", "costs"):
        obj = json.loads(t.paths[field].read_bytes())
        key = next(iter(obj))
        payload = b"{" + json.dumps(key).encode() + b":null," + encode(obj)[1:]
        yield field, "duplicate-in-" + field, payload, "duplicate object key"


def check(t):
    for name, reason, cert in shapes(t):
        t.reject("F-CERT", name, "OBL-CERT-SHAPE: " + reason, certificate=cert)
    malformed = []
    for field, name, data, reason in lexical(t):
        paths = dict(t.paths)
        paths[field] = t.work / "invalid.json"
        paths[field].write_bytes(data)
        for mode in MODES:
            invoke(t.command(mode, paths), 2, reason)
            malformed.append(dict(test=name, field=field, reason=reason, status=2, mode=mode,
                                  upstream=t.version, sha256=sha256(data).hexdigest()))
    return malformed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "checker"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--legacy", type=Path, help="also check the legacy 2.19.6 profile (not a release check)")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    controls, lexical_errors, rows = [], [], []
    profiles = [(UPSTREAM_VERSION, args.oracle, CORPUS, PROFILE)]
    if args.legacy:
        profiles.insert(0, (LEGACY_VERSION, args.legacy, HISTORICAL, HISTORICAL))
    with tempfile.TemporaryDirectory(prefix="hc-cert-shape-") as tmp:
        for version, oracle, root, pins in profiles:
            manifest = {name: digest for digest, name in (s.split("  ", 1) for s in
                        (pins / "MANIFEST.sha256").read_text().splitlines())}
            t = Trial(oracle, args.checker, version, root, manifest, "recursion_fib", Path(tmp), rows, controls)
            lexical_errors.extend(check(t))
            for mode in MODES:
                for cases, count in ((rows, 17), (lexical_errors, 12)):
                    matched = {r["test"] for r in cases if r["upstream"] == version and r["mode"] == mode}
                    require(len(matched) == count, f"{version} {mode}: lost certificate controls")
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_bytes(encode(dict(format="hc-conform/cert-schema/v1", controls=controls,
                                            schema=rows, lexical=lexical_errors)))
    print(f"{len(controls) * len(MODES)} accepted controls, {len(rows)} schema rejections, "
          f"{len(lexical_errors)} parse failures, no failing input produced a receipt")


if __name__ == "__main__":
    main()
