#!/usr/bin/env python3
"""Pin the exact linear-cursor specializations in a paired metered operation report.

Reconstruct each store and its first consuming use from raw Sierra on each
route independently. The checked artifact digests commit to the physical
references, both signed words where present, and the metered environment.
Run after the normal operation report checks.
"""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
KINDS = {"System", "SegmentArena", "Poseidon", "Pedersen", "Bitwise", "RangeCheck96",
         "AddMod", "MulMod", "EcOp"}
FLAGS = dict(storable=True, droppable=False, duplicatable=False, zero_sized=False)
# Receipt-bound. A declaration-only store reports hc-math/store/v1, which is refused here.
RULE = "hc-math/cursor-store/v1"
# Pins include the case, input and output variable IDs, type and libfunc
# declarations, consumed slot, and the five actual artifact digests.
PINS = {
    ('2.19.6', 'reference'): (35, 693, '0d40542866d8a306221c88b1e5b0336679612bd3844f5896b226365c89e6273f'),
    ('2.19.6', 'native'): (35, 669, 'ffd443c916fbda357d20717c52985cdeafbb5048d2c1ec94b9453d47c06a4ae8'),
    ('2.22.0', 'reference'): (35, 671, 'cf3097b669bdd3fdcb0871e36b7751b9d6707dfbf7af022e17e63274431f7fab'),
    ('2.22.0', 'native'): (35, 669, 'f122136b58b0b1fbab757af7d785863ad3372acdf54fe59e231ee31751b00f61'),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def consumer(statements, start, var):
    """No skipped use, redefinition or alternate successor."""
    i = start
    while i < len(statements):
        st = statements[i]
        inv = st.get("Invocation")
        args = [x["id"] for x in (inv["args"] if inv else st["Return"])]
        if var in args:
            require(args.count(var) == 1, f"duplicate cursor at consumer {i}")
            return i, args.index(var), inv["libfunc_id"]["id"] if inv else "return"
        require(inv and len(inv["branches"]) == 1, f"lost cursor path at {i}")
        br = inv["branches"][0]
        require(var not in [x["id"] for x in br["results"]], f"cursor replaced at {i}")
        j = i+1 if br["target"] == "Fallthrough" else br["target"]["Statement"]
        require(j > i, f"backward cursor path at {i}")
        i = j
    raise ValueError("missing cursor consumer")


def contexts(raw, report):
    """Read original nominal types, independently of the Lean rule label."""
    p = json.loads(raw)
    types = {d["id"]["id"]: d for d in p["type_declarations"]}
    decls = {d["id"]["id"]: d["long_id"] for d in p["libfunc_declarations"]}
    require(len(types) == len(p["type_declarations"]) and len(decls) == len(p["libfunc_declarations"]),
            "duplicate cursor declaration")
    result = []
    for i, st in enumerate(p["statements"]):
        if "Invocation" not in st:
            continue
        inv = st["Invocation"]
        lf = inv["libfunc_id"]["id"]
        d = decls[lf]
        if d["generic_id"] != "store_temp":
            continue
        arg, = d["generic_args"]
        ty = arg["Type"]["id"]
        shape = types[ty]
        kind = shape["long_id"]["generic_id"]
        if kind not in KINDS:
            continue
        require(set(arg) == {"Type"} and not shape["long_id"]["generic_args"] and
                json.dumps(shape["declared_type_info"], sort_keys=True) == json.dumps(FLAGS, sort_keys=True),
                f"wrong cursor shape at {i}")
        source, = inv["args"]
        branch, = inv["branches"]
        out, = branch["results"]
        require(branch["target"] == "Fallthrough" and report["rows"][i] == [lf, "store_temp", RULE],
                f"cursor rule missing or changed at {i}")
        endpoint = consumer(p["statements"], i+1, out["id"])
        result.append((i, lf, ty, kind, source["id"], out["id"], endpoint))
    return result


def scope(version, route, rows, base):
    assignments = []
    for row in rows:
        case = row["case"]
        report = row["operations"][route]
        raw = (row["native_sierra"].encode() if route == "native" else
               (base / case / "program.sierra.json").read_bytes())
        proof = report["backend"]
        require(report["upstream"] == "cairo-lang-" + version and proof["mode"] == "metered" and
                proof["kernel"] is True and proof["scope"] == "complete" and
                proof["sierra_sha256"] == sha256(raw).hexdigest(), f"wrong cursor receipt for {case}")
        selected = contexts(raw, report)
        if selected:
            digests = [proof[k + "_sha256"] for k in ("sierra", "casm", "certificate", "meta", "costs")]
            assignments.append((case, digests, selected))
    total = sum(len(xs) for _, _, xs in assignments)
    data = json.dumps([version, route, sorted(assignments)], separators=(",", ":")).encode()
    return len(assignments), total, sha256(data).hexdigest()


def verify(version, rows, base, *, paired):
    for route in (("reference", "native") if paired else ("reference",)):
        actual = scope(version, route, rows, base)
        require(actual == PINS[version, route], f"{version}/{route}: changed cursor contexts {actual}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_cursor_coverage.py PAIRED_REPORT.json")
    try:
        profiles = json.loads(Path(sys.argv[1]).read_bytes())["profiles"]
        for v, root in (("2.19.6", ROOT / "conformance/corpus"), ("2.22.0", ROOT / "build/targets/2.22.0/corpus")):
            verify(v, profiles[v]["cases"], root, paired=True)
        print("Checked 2,702 linear-cursor stores and their first uses across four metered routes.")
    except (OSError, ValueError, TypeError, KeyError, IndexError) as error:
        raise SystemExit(f"cursor coverage rejected: {error}") from error
