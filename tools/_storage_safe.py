"""Downstream checks of a typed metered class, from the same source as the storage ABI test."""

import copy
import hashlib
import json
import shutil
import subprocess

from _common import REPO, UPSTREAM_VERSION
from _stand_in import require
from fetch_scarb import executable
from test_storage_layout import DIRECT, MANIFEST


def storage_safe(t):
    work = t.work / "direct-layout"
    (work / "src").mkdir(parents=True)
    (work / "Scarb.toml").write_text(MANIFEST)
    (work / "src/lib.cairo").write_text(DIRECT)
    subprocess.run([executable(UPSTREAM_VERSION), "--offline", "build"], cwd=work, check=True, capture_output=True)
    cls = work / "target/dev/sizes_Sizes.contract_class.json"
    casm = work / "target/dev/sizes_Sizes.compiled_contract_class.json"
    request = ["--require", "storage-safe"]
    pair = [cls, "--casm", casm]
    folder = work / "certificate"
    plain = t.certify(*pair, result="certified")
    require("storage-safe" not in plain["claims"], "opt-in condition became a default")
    report = t.certify(*pair, *request, "-o", folder, result="certified")
    require(set(report["claims"]) == {"sierra-to-casm", "storage-safe"}, "unexpected unconditional claim")
    unit = report["units"][0]
    checks = {row["id"]: row for row in unit["checks"]}
    receipt = checks["sierra-casm-storage-safe"]["receipt"]
    require(receipt["backend"] == checks["sierra-casm-complete"]["receipt"], "unbound backend")
    require(receipt["theorem"] == "HairyCairoChecker.V1.AutomaticSafe.soundUnder"
            and receipt["casm_theorem"] == "HairyCairoChecker.V1.AutomaticSafe.machineUnder"
            and receipt["condition"] == "HairyCairoSpec.Refine.TypedFlow.Safe.StorageGas", "wrong theorem")
    require(receipt["requires"] == "external_storage_gas", "missing gas condition")
    require(not any(receipt[k] for k in ("return_exists", "return_unique", "source_preservation")), "overclaim")
    require(any(a["external"] and a["name"] == receipt["requires"] for a in unit["assumptions"]), "host premise")
    require(any(p["claim"] == "storage-safe" and p["premises"] == [receipt["requires"]] for p in unit["proved"]),
            "missing premise at the claim")
    entries = [(e["name"], e["function_id"], e["statement"]) for e in unit["entry_points"]]
    require(entries == [("read_size", 0, 0), ("constructor", 1, 66)], f"entry table {entries}")
    require(len(receipt["entries"]) == 8 and receipt["statements"] == 301, "missing helper")
    digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    require(unit["sha256"]["input.contract_class.json"] == digest(cls), "wrong Sierra class")
    require(checks["compiled-class"]["receipt"]["file_sha256"] == digest(casm), "wrong compiled class")
    for name, expected in unit["sha256"].items():
        require(expected == digest(folder / name), name)
    # Same code and typed return shapes. Without the host condition an intermediate
    # gas word does not have the shape required by the next operation.
    subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--run",
                    "../tools/check_storage_gas.lean", folder], cwd=REPO / "checker", check=True)

    def refuse(*args, result="not-certified", **kwargs):
        bad = t.certify(*args, *request, result=result, **kwargs)
        require("storage-safe" not in bad["claims"], f"stale grant for {args}")
        return bad

    refuse(cls)
    refuse(*pair, "--reject-external")
    # A refusal that names several statements is an answer, and no failed tool. The claims without the option stay.
    example = t.work / "allowance"
    shutil.copytree(REPO / "docs/guide/examples/allowance", example, ignore=shutil.ignore_patterns("target"))
    subprocess.run([executable(UPSTREAM_VERSION), "--offline", "build"], cwd=example, check=True, capture_output=True)
    base = str(example / "target/dev/allowance_Payment")
    several = refuse(base + ".contract_class.json", "--casm", base + ".compiled_contract_class.json")
    row = next(c for c in several["units"][0]["checks"] if c["id"] == "sierra-casm-storage-safe")
    require(row["status"] == "refused" and row["reason"].startswith("OBL-") and row["reason"].count("; OBL-") > 1
            and row["help"] and "sierra-to-casm" in several["claims"], f"several refused statements: {row}")
    # A forged checker cannot replace the promised premise, outcome or table by another.
    for key, value in [("requires", None), ("return_exists", True), ("entries", receipt["entries"][1:])]:
        answer = json.dumps({**receipt, key: value}, separators=(",", ":"), sort_keys=True)
        fake = t.fake(t.args.checker, sierra_casm_storage_safe="print " + answer)
        refuse(*pair, result="error", env=t.tools(HC_CHECK=fake))

    other = work / "other.json"
    original = json.loads(casm.read_bytes())
    for change in ["word", "offset", "duplicate"]:
        changed = copy.deepcopy(original)
        points = changed["entry_points_by_type"]["EXTERNAL"]
        if change == "word":
            changed["bytecode"][0] = "0x0"
        elif change == "offset":
            points[0]["offset"] += 1
        else:
            points.append(dict(points[0], selector="0x0" + points[0]["selector"][2:]))
        other.write_text(json.dumps(changed))
        refuse(cls, "--casm", other, result="error" if change == "duplicate" else "not-certified")
    command = [t.args.checker, "sierra-casm-storage-safe", "sierra.json", "casm.json", "cert.json",
               "--meta", "gas.json", "--costs", "costs.json", "--json"]
    for name in ["sierra.json", "gas.json", "cert.json"]:
        doc = json.loads((folder / name).read_bytes())
        if name == "sierra.json":
            doc["type_declarations"][15]["long_id"]["generic_id"] = "u64"
        elif name == "gas.json":
            doc["gas"][0]["amount"] += 1
        else:
            doc["statements"][109]["branches"][0]["refs_out"].pop()
        other.write_text(json.dumps(doc))
        modified = [str(other) if part == name else part for part in command]
        result = subprocess.run(modified, cwd=folder, capture_output=True)
        require(result.returncode == 1 and not result.stdout, f"accepted a substituted {name}")
