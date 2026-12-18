"""Produce and compare the versioned inventory of generated Cairo cases."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import re

from _common import sha256_file
from check_native import canonical


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def diagnostic(run, source, native):
    """Preserve the error, exit category and reported source coordinates."""
    detail = run.stderr.decode("utf8", errors="replace").strip()
    detail = re.sub(r"\x1b\[[0-9;]*m", "", detail)
    detail = detail.replace(str(source.resolve()), "program.cairo").replace(str(source), "program.cairo")
    if native:
        match = re.search(r"(FE-[A-Z0-9-]+)(?: \(bytes (\d+)-(\d+)\))?:?\s*([^\n]*)", detail)
        require(match, f"unrecognized native diagnostic {detail[:180]}")
        code, start, end, message = match.groups()
        location = None if start is None else {"bytes": [int(start), int(end)]}
        if location:
            require(0 <= int(start) <= int(end) <= source.stat().st_size, f"invalid span {location}")
        if code.endswith("-0"):
            require(run.returncode == 3, f"unsupported exit code {run.returncode}")
        else:
            require(run.returncode == 1, f"invalid-input exit code {run.returncode}")
    else:
        match = re.search(r"((?:error|warning)(?:\[E\d+\])?):\s*([^\n]*)", detail)
        require(match and run.returncode == 1, f"unrecognized reference diagnostic {detail[:180]}")
        code, message = match.groups()
        pos = re.search(r"program\.cairo:(\d+):(\d+)", detail)
        location = None if not pos else {"line": int(pos[1]), "column": int(pos[2])}
    return {"exit": run.returncode, "code": code, "message": message, "location": location}


def program_pair(reference: Path, native: Path):
    left, right = (canonical(json.loads(p.read_bytes()), True, keep_names=True)
                   for p in (reference, native))
    return {"normalized": left == right, "exact": reference.read_bytes() == native.read_bytes(),
            "reference_sha256": sha256_file(reference), "native_sha256": sha256_file(native),
            "reference_normalized_sha256": digest(left), "native_normalized_sha256": digest(right)}


def freeze(report):
    """Reference and input pin with monotonic comparison and proof requirements."""
    rows = {}
    for key, row in report["cases"].items():
        require(row["status"] in {"executed", "rejected"}, f"{key} cannot freeze {row['status']}")
        pin = {k: row[k] for k in ["status", "source_sha256", "inputs", "mode", "budget"]}
        if row["status"] == "rejected":
            pin["diagnostics"] = row["diagnostics"]
        else:
            require("rust" in row["casm"], f"{key} missing Rust comparison")
            require(len(row["runs"]) == len(row["inputs"]) > 0, f"{key} missing executions")
            pin["reference_sha256"] = row["sierra"]["reference_sha256"]
            pin["results_sha256"] = digest([trial["reference"] for trial in row["runs"]])
            pin["required"] = [k for k in ("normalized", "exact") if row["sierra"][k]]
            if row.get("lir"):
                pin["required"].append("lir")
        rows[key] = pin
    return {"format": "hc-generated-floor/v1", "target": report["target"], "seed": report["seed"],
            "cases": rows}


def check_floor(report, floor):
    proposal = freeze(report)
    for k in ("format", "target", "seed"):
        require(floor[k] == proposal[k], f"different generated inventory {k}")
    keys, expected = proposal["cases"].keys(), floor["cases"].keys()
    require(keys == expected, f"generated inventory changed, missing {expected - keys}, new {keys - expected}")
    for key, row in proposal["cases"].items():
        pin = floor["cases"][key]
        require(row.keys() == pin.keys(), f"{key} inventory fields changed")
        for field, expected_value in pin.items():
            if field == "required":
                require(set(expected_value) <= set(row[field]), f"{key} lost {set(expected_value) - set(row[field])}")
            else:
                require(digest(row[field]) == digest(expected_value), f"{key} changed {field}")


def save(path, data):
    if path:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(data, sort_keys=True, indent=2, ensure_ascii=False) + "\n", encoding="utf8")
