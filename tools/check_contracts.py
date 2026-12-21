"""Blocking runtime qualification of the opt-in external contracts (issue #44).

Every 2.22.0 corpus execution the coverage file certifies (both routes:
`reference` runs the corpus CASM, `native` runs the native-frontend CASM) is
executed once by `o2-run check-contracts` (cairo-vm 3.2.0 under
cairo-lang-runner 2.22.0). The artifacts are bound by sha256 to the coverage
row. On every execution:

* the o2-run checks (bench/o2/runner/src/checks.rs) run, and the result must
  equal the corpus `run.json` (reference) or the reference result (native);
* `hc-check qualify` evaluates the proved checker
  (HairyCairoChecker.V1.Qualify.segmentValidB_sound) on the relocated image
  of every run with an AIR builtin segment;
* with `--cairo-vm-lean`, the separately pinned model evaluates its own
  builtin `validate` on the same memory (a differential against the
  restatement in spec/HairyCairoSpec/Trust/Model.lean) and executes the
  hint-free images with `Dispatch.runProgram` (secure end checkpoint);
* with `--ocaml`, the OCaml VM executes the same hint-free images with
  `--secure_run true` in layout all_cairo.

A skip has an enumerated reason (`SKIPS`). An id counts as runtime-checked
only if every execution that uses it passed every check it depends on. A
skip leaves the execution unpassed. Any failure exits 1 and, through
`load_qualification`, blocks every release view. The report
(hc-contract-qualification/v1) is bound to the coverage file and corpus
manifest by sha256 and keyed by (version, case, route, id, engine).

Usage:
  python3 -I tools/check_contracts.py COVERAGE --o2-run BIN --checker BIN \\
      [--native DIR] [--cairo-vm-lean DIR] [--ocaml BIN] [--jobs 2] [--report OUT]
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import select
import struct
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
import trust_policy  # noqa: E402

FORMAT = trust_policy.QUALIFICATION_FORMAT
VERSION = "2.22.0"
GAS = 1 << 40
PRIME = 2**251 + 17 * 2**192 + 1
CORPUS = ROOT / "build/targets/2.22.0/corpus"
NATIVE = ROOT / "build/conform/native-programs/metered/corpus"
CHECKS_SOURCE = ROOT / "bench/o2/runner/src/checks.rs"
O2 = "cairo-vm-3.2.0"
LEAN_DIFF = "cairo-vm-lean-validate"
LEAN_RUN = "cairo-vm-lean-run"
OCAML = "ocaml-vm"

# The o2-run checks each id depends on. `qualify` is hc-check's proved checker.
ID_CHECKS = {
    "model.builtin_segments": ("final_stack", "secure_runner", "builtin_recompute", "qualify"),
    "starknet_os.program_tail": ("artifact_binding", "cost_table"),
    "starknet_os.syscall_io": ("syscall_shape",),
    "runtime.ec_init_alloc": ("segments_disjoint",),
    "host.cheatcode": ("cheatcodes",),
}
# Contracts declared on other branches (docs/spec/02-trust-base.md, mirror
# files in spec/HairyCairoSpec/Trust/Qualify/). Reported, and a failure
# blocks, but they are not ids of this branch's policy.
MIRRORS = {
    "RcSegment": ("final_stack", "secure_runner", "range_check_recompute"),
    "runtime.builtin_costs": ("cost_table",),
    "STARKNET-SYSCALL-GAS-HOST": ("syscall_gas",),
    "alloc.segments": ("segments_disjoint",),
}
AIR = frozenset(c for c in ("air.pedersen", "air.poseidon", "air.bitwise", "air.ec_op",
                            "air.range_check96", "air.add_mod", "air.mul_mod"))
# Every skip names one of these reasons. Anything else is unexplained.
SKIPS = {
    "artifact-unavailable": "the coverage row's artifact is not on disk with the bound sha256",
    "image-limit": "the relocated image exceeds hc-check qualify's 65536-cell limit",
    "hints": "the image has hints; the independent VMs run hint-free images only",
    "cost-table": "the program reads the runner-installed cost table, which a CairoZero image cannot hold",
    "parameter": "main takes a parameter the independent wrapper does not supply",
    "engine-unavailable": "the engine was not given (--cairo-vm-lean / --ocaml)",
    "not-exercised": "the run never reaches the contract (e.g. no System pointer)",
}


class Failed(Exception):
    pass


def digest(path: Path) -> str:
    return sha256(Path(path).read_bytes()).hexdigest()


def ensure(ok, message):
    if not ok:
        raise Failed(message)


def locate(case, route, backend, native_dir):
    """The bound Sierra and CASM of one route, or a skip reason."""
    if route == "reference":
        base = CORPUS / case
        sierra, casm = base / "program.sierra.json", base / "program.casm.json"
        candidates = [casm]
    else:
        base = native_dir / case
        sierra = base / "native.json"
        candidates = [base / "local0.casm", base / "local1.casm"]
    if not sierra.is_file() or digest(sierra) != backend["sierra_sha256"]:
        return None
    for casm in candidates:
        if casm.is_file() and digest(casm) == backend["casm_sha256"]:
            return sierra, casm
    return None


class LeanEngine:
    """One cairo-vm-lean process (tools/cairo_vm_lean_contracts.lean)."""

    def __init__(self, process):
        self.process = process

    def ask(self, request):
        self.process.stdin.write(json.dumps(request, separators=(",", ":")) + "\n")
        self.process.stdin.flush()
        ensure(select.select([self.process.stdout], [], [], 600)[0], "cairo-vm-lean timed out")
        answer = self.process.stdout.readline(100_000_000)
        ensure(answer.endswith("\n"), "truncated cairo-vm-lean response")
        return json.loads(answer)


def ocaml_run(vm: Path, image: dict) -> dict:
    """Execute a hint-free image with the OCaml VM under --secure_run true."""
    program = {
        "prime": hex(PRIME), "data": [hex(int(w)) for w in image["words"]], "builtins": image["declared"],
        "hints": {}, "identifiers": {"__main__.main": {"pc": 0, "type": "function"}},
        "main_scope": "__main__", "reference_manager": {"references": []}, "attributes": [],
        "debug_info": None,
    }
    with tempfile.TemporaryDirectory(prefix="hc-contracts-ocaml-") as tmp:
        work = Path(tmp)
        (work / "program.json").write_text(json.dumps(program), encoding="utf-8")
        proc = subprocess.run([str(vm), "--trace_file", "trace", "--memory_file", "memory", "--layout", "all_cairo",
                               "--secure_run", "true", "program.json"],
                              cwd=work, capture_output=True, text=True, timeout=120)
        if proc.returncode != 0:
            return {"end": (proc.stderr or proc.stdout).strip()[:300] or f"exit {proc.returncode}"}
        rows = list(struct.iter_unpack("<QQQ", (work / "trace").read_bytes()))
        cells = {a: int.from_bytes(v, "little") for a, v in struct.iter_unpack("<Q32s", (work / "memory").read_bytes())}
    ensure(rows, "OCaml VM: empty trace")
    ap = rows[-1][0]
    k, n = image["pushed"], image["returns"]
    return {"end": "ok", "return_cells": [str(cells[a]) if a in cells else None for a in range(ap - k - n, ap - k)]}


def same_returns(ours, theirs):
    """Equal wherever o2-run returned a felt (pointers relocate differently)."""
    return isinstance(theirs, list) and len(ours) == len(theirs) and all(
        o is None or o == t for o, t in zip(ours, theirs))


def execute(case, route, row, args, work, reference_results):
    """Run every engine on one execution. Returns the execution record."""
    ops = row["operations"][route]
    uses = set(ops.get("assumed_contracts") or {})
    if uses & AIR:
        uses.add("model.builtin_segments")
    record = {"case": case, "route": route, "uses": sorted(uses), "checks": {}, "engines": {}, "skips": {}}
    located = locate(case, route, ops["backend"], args.native)
    if located is None:
        record["skip"] = "artifact-unavailable"
        return record
    sierra, casm = located
    record.update(sierra_sha256=digest(sierra), casm_sha256=digest(casm))
    profile = "test" if "host.cheatcode" in uses else "production"
    record["profile"] = profile
    raw, store = work / f"{case}.{route}.raw.json", work / f"{case}.{route}.store.json"
    proc = subprocess.run([str(args.o2_run), "check-contracts", str(sierra), "--artifact", str(casm),
                           "--available-gas", str(GAS), "--profile", profile, "--image", str(raw),
                           "--store", str(store)], capture_output=True, text=True, timeout=600)
    if proc.returncode != 0:
        record["error"] = proc.stderr.strip()[-400:]
        return record
    report = json.loads(proc.stdout)
    ensure(report.get("format") == "contract-checks/v1", f"{case}/{route}: o2-run report format")
    for c in report["checks"]:
        record["checks"][c["id"]] = c["status"]
        if c["status"] == "fail":
            record.setdefault("details", {})[c["id"]] = c["detail"][:300]
    record["result"] = [report["status"], report["values"]]
    if route == "reference":
        expected = json.loads((CORPUS / case / "run.json").read_text())
        record["result_ok"] = [expected["status"], expected["values"]] == record["result"]
    else:
        record["result_ok"] = reference_results.get(case) == record["result"]
    record["builtins"] = report["builtins"]
    record["cost_pointer_accessed"] = report["cost_pointer_accessed"]

    # hc-check qualify on the image of every run with an AIR segment.
    if report["segments"]:
        if report["image"] is None:
            record["skips"]["qualify"] = "image-limit"
        else:
            image = json.loads(raw.read_text())
            execution = work / f"{case}.{route}.execution.json"
            execution.write_text(json.dumps({"format": "hc-execution/closed/v1", "casm_sha256": digest(casm),
                                             "steps": image["steps"], "memory": image["memory"]}))
            segments = work / f"{case}.{route}.segments.json"
            segments.write_text(json.dumps({"format": "hc-builtin-segments/v1",
                                            "execution_sha256": digest(execution),
                                            "segments": report["segments"]}))
            q = subprocess.run([str(args.checker), "qualify", str(casm), str(execution), str(segments), "--json"],
                               capture_output=True, text=True, timeout=600)
            if q.stdout:
                field = json.loads(q.stdout)["contract_qualification"]
                ensure(field["discharges"] == [] and field["scope"] == "this-execution",
                       f"{case}/{route}: qualify receipt scope")
                record["checks"]["qualify"] = field["status"]
                record["qualify_kinds"] = {k: v["valid"] for k, v in field["segments"].items()}
            else:
                record["checks"]["qualify"] = "fail"
                record.setdefault("details", {})["qualify"] = q.stderr.strip()[:300]
    else:
        record["checks"]["qualify"] = "not-applicable"

    # Independent engines.
    image = report["independent_image"]
    lean = args.lean_engine
    if lean is None:
        record["engines"][LEAN_DIFF] = record["engines"][LEAN_RUN] = {"skip": "engine-unavailable"}
    else:
        answer = lean.ask(json.loads(store.read_text()))
        if "error" in answer:
            record["engines"][LEAN_DIFF] = {"status": "fail", "detail": answer["error"]}
        else:
            kinds = record.get("qualify_kinds", {})
            names = {"pedersen": "Pedersen", "poseidon": "Poseidon", "bitwise": "Bitwise", "ec_op": "EcOp",
                     "range_check96": "RangeCheck96", "add_mod": "AddMod", "mul_mod": "MulMod"}
            agree = all(v["valid"] for v in answer.values()) and all(
                answer[b]["valid"] == kinds[k] for b, k in names.items() if b in answer and k in kinds)
            record["engines"][LEAN_DIFF] = {"status": "pass" if agree else "fail",
                                            "valid": {b: v["valid"] for b, v in answer.items()}}
        if "skip" in image:
            record["engines"][LEAN_RUN] = {"skip": image["skip"].split(" ")[0]}
        else:
            run = lean.ask({"run": {"words": image["words"], "declared": image["declared"], "fuel": 2000000,
                                    "returns": image["returns"]}})
            ok = run.get("end") == "ok" and same_returns(report["return_cells"], run.get("return_cells"))
            record["engines"][LEAN_RUN] = {"status": "pass" if ok else "fail",
                                           "detail": run.get("end", run.get("error"))}
    if args.ocaml is None:
        record["engines"][OCAML] = {"skip": "engine-unavailable"}
    elif "skip" in image:
        record["engines"][OCAML] = {"skip": image["skip"].split(" ")[0]}
    else:
        run = ocaml_run(args.ocaml, image)
        ok = run["end"] == "ok" and same_returns(report["return_cells"], run.get("return_cells"))
        record["engines"][OCAML] = {"status": "pass" if ok else "fail", "detail": run["end"]}
    return record


def engines_failed(record):
    """An independent engine disagreement fails every id the execution uses."""
    return [e for e, v in record.get("engines", {}).items() if v.get("status") == "fail"]


def verdict(record, ident, needs):
    """(status, reason) of one id on one execution."""
    if "skip" in record:
        return "skip", record["skip"]
    if "error" in record:
        return "fail", "o2-run: " + record["error"][:200]
    if not record.get("result_ok"):
        return "fail", f"result {record.get('result')} differs"
    if ident == "host.cheatcode" and record.get("profile") != "test":
        return "fail", "cheatcode run outside the test profile"
    for check in needs:
        status = record["checks"].get(check)
        if status == "pass" or (status == "not-applicable" and check == "qualify"):
            continue
        if status is None and check in record["skips"]:
            return "skip", record["skips"][check]
        if status == "not-applicable":
            return "skip", "not-exercised"
        return "fail", f"{check}: {record.get('details', {}).get(check, status)}"
    bad = engines_failed(record)
    if bad:
        return "fail", "engine " + ",".join(bad)
    return "pass", ""


def applies(record, ident):
    """Which executions use an id. Mirrors use the run's own features."""
    if ident in ID_CHECKS:
        return ident in record["uses"]
    if "skip" in record or "error" in record:
        return True
    if ident == "RcSegment":
        return record.get("builtins", {}).get("range_check", {}).get("cells", 0) > 0
    if ident == "runtime.builtin_costs":
        return bool(record.get("cost_pointer_accessed"))
    if ident == "STARKNET-SYSCALL-GAS-HOST":
        return "starknet_os.syscall_io" in record["uses"]
    return True  # alloc.segments: every execution's segments


def aggregate(records, policy):
    production = {c["id"]: c["production"] for c in policy["contracts"]}
    contracts, rows = {}, []
    for ident, needs in [*ID_CHECKS.items(), *MIRRORS.items()]:
        entry = {"programs": 0, "passed": 0, "failed": 0, "skipped": 0, "unexplained_skips": 0,
                 "checks": list(needs), "mirror": ident in MIRRORS,
                 "production": production.get(ident, ident in MIRRORS), "failures": [], "skips": []}
        for r in records:
            if not applies(r, ident):
                continue
            entry["programs"] += 1
            status, reason = verdict(r, ident, needs)
            rows.append([VERSION, r["case"], r["route"], ident, O2, status, reason])
            if status == "pass":
                entry["passed"] += 1
            elif status == "fail":
                entry["failed"] += 1
                entry["failures"].append(f"{r['case']}/{r['route']}: {reason}")
            else:
                entry["skipped"] += 1
                entry["skips"].append(f"{r['case']}/{r['route']}: {reason}")
                if reason not in SKIPS:
                    entry["unexplained_skips"] += 1
        contracts[ident] = entry
    engines = {}
    for r in records:
        for engine, v in r.get("engines", {}).items():
            e = engines.setdefault(engine, {"executions": 0, "passed": 0, "failed": 0, "skipped": {}})
            e["executions"] += 1
            if "skip" in v:
                e["skipped"][v["skip"]] = e["skipped"].get(v["skip"], 0) + 1
                if v["skip"] not in SKIPS:
                    e.setdefault("unexplained", []).append(f"{r['case']}/{r['route']}: {v['skip']}")
            else:
                e["passed" if v["status"] == "pass" else "failed"] += 1
            rows.append([VERSION, r["case"], r["route"], "*", engine,
                         "skip" if "skip" in v else v["status"], v.get("skip", v.get("detail", "")) or ""])
    return contracts, engines, rows


def controls(args, work):
    """Negative controls: each mutation must be refused by the engine that owns it."""
    out = {}
    casm = CORPUS / "bitwise_ops/program.casm.json"
    raw, store = work / "control.raw.json", work / "control.store.json"
    proc = subprocess.run([str(args.o2_run), "check-contracts", str(CORPUS / "bitwise_ops/program.sierra.json"),
                           "--artifact", str(casm), "--available-gas", str(GAS), "--image", str(raw),
                           "--store", str(store)], capture_output=True, text=True, timeout=600, check=True)
    report = json.loads(proc.stdout)
    base = report["segments"]["Bitwise"]["base"]
    image = json.loads(raw.read_text())
    image["memory"][base + 2] = str(int(image["memory"][base + 2]) ^ 1)  # first x & y output
    execution = work / "control.execution.json"
    execution.write_text(json.dumps({"format": "hc-execution/closed/v1", "casm_sha256": digest(casm),
                                     "steps": image["steps"], "memory": image["memory"]}))
    segments = work / "control.segments.json"
    segments.write_text(json.dumps({"format": "hc-builtin-segments/v1", "execution_sha256": digest(execution),
                                    "segments": report["segments"]}))
    q = subprocess.run([str(args.checker), "qualify", str(casm), str(execution), str(segments), "--json"],
                       capture_output=True, text=True, timeout=600)
    out["qualify-refuses-wrong-bitwise"] = q.returncode == 1 and json.loads(q.stdout)[
        "contract_qualification"]["status"] == "fail"
    cheat = CORPUS / "sn_cheatcode"
    proc = subprocess.run([str(args.o2_run), "check-contracts", str(cheat / "program.sierra.json"), "--artifact",
                           str(cheat / "program.casm.json"), "--available-gas", str(GAS), "--profile", "production",
                           "--image", str(work / "cheat.raw.json")], capture_output=True, text=True, timeout=600)
    checks = {c["id"]: c["status"] for c in json.loads(proc.stdout)["checks"]}
    out["production-refuses-cheatcode"] = checks.get("cheatcodes") == "fail"
    wrapped = report["independent_image"]
    tampered = list(report["return_cells"])
    tampered[-1] = str((int(tampered[-1]) + 1) % PRIME)
    if args.lean_engine is not None:
        cells = json.loads(store.read_text())
        for cell in cells["cells"]:
            if cell[0] == report["builtins"]["bitwise"]["segment"] and cell[1] == 2:
                cell[2] = str(int(cell[2]) ^ 1)
        answer = args.lean_engine.ask(cells)
        out["cairo-vm-lean-refuses-wrong-bitwise"] = answer.get("bitwise", {}).get("valid") is False
        run = args.lean_engine.ask({"run": {"words": wrapped["words"], "declared": [], "fuel": 100000,
                                            "returns": wrapped["returns"]}})
        out["cairo-vm-lean-refuses-undeclared-builtin"] = run.get("end") != "ok"
        good = args.lean_engine.ask({"run": {"words": wrapped["words"], "declared": wrapped["declared"],
                                             "fuel": 100000, "returns": wrapped["returns"]}})
        out["cairo-vm-lean-return-mismatch-detected"] = not same_returns(tampered, good.get("return_cells"))
    if args.ocaml is not None:
        out["ocaml-refuses-undeclared-builtin"] = ocaml_run(args.ocaml, dict(wrapped, declared=[]))["end"] != "ok"
        out["ocaml-return-mismatch-detected"] = not same_returns(tampered, ocaml_run(args.ocaml, wrapped).get(
            "return_cells"))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("--o2-run", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--native", type=Path, default=NATIVE)
    parser.add_argument("--cairo-vm-lean", type=Path, default=None)
    parser.add_argument("--ocaml", type=Path, default=None)
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("HC_CHECK_JOBS", "2")))
    parser.add_argument("--report", type=Path, default=None)
    parser.add_argument("--cases", default="", help="comma-separated subset (development only; never a gate)")
    args = parser.parse_args()
    raw_coverage = args.coverage.read_bytes()
    coverage = json.loads(raw_coverage)
    profile = coverage["profiles"][VERSION]
    policy = trust_policy.load()
    rows = profile["cases"]
    if args.cases:
        wanted = set(args.cases.split(","))
        rows = [r for r in rows if r["case"] in wanted]
    report_path = args.report or args.coverage.parent / "contract-qualification.json"
    lean_ctx = None
    args.lean_engine = None
    if args.cairo_vm_lean is not None:
        import lean_execution
        lean_ctx = lean_execution.session(args.cairo_vm_lean, lean_execution.CONTRACTS_BRIDGE, LeanEngine)
        args.lean_engine = lean_ctx.__enter__()
    try:
        with tempfile.TemporaryDirectory(prefix="hc-contracts-") as tmp:
            work = Path(tmp)
            pairs = [(r["case"], route, r) for r in rows for route in ("reference", "native")
                     if route in r["operations"]]
            reference_results = {}
            records = []

            def one(item):
                case, route, row = item
                return execute(case, route, row, args, work, reference_results)

            # References first: a native result must equal its reference result.
            with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
                for rec in pool.map(one, [p for p in pairs if p[1] == "reference"]):
                    records.append(rec)
                    if "result" in rec:
                        reference_results[rec["case"]] = rec["result"]
                records.extend(pool.map(one, [p for p in pairs if p[1] == "native"]))
            control = controls(args, work)
    finally:
        if lean_ctx is not None:
            lean_ctx.__exit__(None, None, None)
    contracts, engines, keyed = aggregate(records, policy)
    report = {
        "format": FORMAT,
        "version": VERSION,
        "coverage_sha256": sha256(raw_coverage).hexdigest(),
        "corpus_manifest_sha256": profile["manifest_sha256"],
        "subset": sorted(set(args.cases.split(","))) if args.cases else None,
        "tools": {"o2_run_sha256": digest(args.o2_run), "checker_sha256": digest(args.checker),
                  "checks_source_sha256": digest(CHECKS_SOURCE)},
        "engines": engines,
        "controls": control,
        "contracts": contracts,
        "rows": keyed,
        "executions": records,
    }
    if args.cases:
        # A subset never qualifies anything: mark every id unchecked.
        for entry in contracts.values():
            entry["unexplained_skips"] += 1
    report_path.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    failed = {i: e["failed"] for i, e in contracts.items() if e["failed"]}
    bad_controls = [k for k, v in control.items() if not v]
    unexplained = {i: e["unexplained_skips"] for i, e in contracts.items() if e["unexplained_skips"]}
    for ident, e in contracts.items():
        print(f"{ident}: {e['passed']}/{e['programs']} passed, {e['failed']} failed, {e['skipped']} skipped"
              f"{' (mirror)' if e['mirror'] else ''}", file=sys.stderr)
    for engine, e in sorted(engines.items()):
        print(f"engine {engine}: {e['passed']} passed, {e['failed']} failed, skipped {e['skipped']}", file=sys.stderr)
    print(f"controls: {sum(control.values())}/{len(control)} refused as required", file=sys.stderr)
    if failed or bad_controls:
        raise SystemExit(f"contract qualification failed: {failed} controls {bad_controls}")
    print(f"contract qualification: no failures; unexplained skips {unexplained or 'none'}; report {report_path}")


if __name__ == "__main__":
    main()
