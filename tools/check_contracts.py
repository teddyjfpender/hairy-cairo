"""Blocking runtime qualification of the opt-in external contracts (issue #44).

Every 2.22.0 corpus execution the coverage file certifies (both routes:
`reference` runs the corpus CASM, `native` runs the native-frontend CASM) is
executed once by `o2-run check-contracts` (cairo-vm 3.2.0 under
cairo-lang-runner 2.22.0). The artifacts are bound by sha256 to the coverage
row. On every execution:

* the o2-run checks (bench/o2/runner/src/checks.rs) run, and the result must
  equal the corpus `run.json` (reference) or the reference result (native);
* the hc-builtin-segments/v1 table and the relocated memory o2-run writes must
  equal the ones derived here from its unrelocated store. `hc-check qualify`
  cannot see an omitted segment or row, so this comparison refuses it;
* `hc-check qualify` evaluates the proved checker
  (HairyCairoChecker.V1.Qualify.segmentValidB_sound) on that memory and table
  for every run with an AIR builtin segment;
* with `--cairo-vm-lean`, the separately pinned model evaluates its own
  builtin `validate`, the builtin clause of its `validateEnd`, on the same
  memory (a differential against segmentValidB and the restatement in
  spec/HairyCairoSpec/Trust/Model.lean). It executes the hint-free images
  with `Dispatch.runProgram`, which ends in the full `validateEnd`;
* with `--ocaml`, the OCaml VM executes the same hint-free images with
  `--secure_run true` in layout all_cairo.

SCOPE: a pass is evidence for the listed runs (`::main`, no arguments, one gas
budget), and not a proof about any other run. It is per program, not per Sierra
statement: a statement in a branch or function the run never entered was not
exercised, and nothing here records which ones were. An id it qualifies counts only
in the opt-in `qualified` release view.

A skip has an enumerated reason (`SKIPS`). An id counts as runtime-checked
only if every execution that uses it passed every check it depends on. A
skip leaves the execution unpassed. An air.* id is therefore qualified only if
every program using it reaches an instance of that builtin, and it and
`model.builtin_segments` also need the cairo-vm-lean differential. Any failure exits 1 and, through
`load_qualification`, blocks every release view. The report
(hc-contract-qualification/v1) is bound to the coverage file and corpus
manifest by sha256 and keyed by (version, case, route, id, engine). The gate
validates it again with `review`.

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
import threading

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
# Four dictionaries, three of them empty: after relocation starts and ends of
# arena slots repeat, which no corpus program shows.
EMPTY_DICTIONARIES = ROOT / "conformance/regressions/empty-dictionaries"
CHECKS_SOURCE = ROOT / "bench/o2/runner/src/checks.rs"
O2 = "cairo-vm-3.2.0"
LEAN_DIFF = "cairo-vm-lean-validate"
LEAN_RUN = "cairo-vm-lean-run"
OCAML = "ocaml-vm"

# The o2-run checks each id depends on. `qualify` is hc-check's proved checker.
ID_CHECKS = {
    "model.builtin_segments": ("final_stack", "secure_runner", "builtin_recompute", "segment_table", "qualify"),
    "starknet_os.program_tail": ("artifact_binding", "cost_table"),
    "starknet_os.syscall_io": ("syscall_shape",),
    "runtime.ec_init_alloc": ("segments_disjoint", "const_allocations"),
    "runtime.builtin_costs": ("cost_table",),
    "runtime.segment_arena": ("dictionary_arena", "segments_disjoint"),
    "runtime.dict_squash": ("dictionary_squash", "segments_disjoint"),
    "host.cheatcode": ("cheatcodes",),
    # Their rows are carried by other receipt fields than contract_discharges (receipt_ids).
    "air.range_check": ("final_stack", "secure_runner", "range_check_recompute"),
    "starknet_os.syscall_gas": ("syscall_gas",),
    "alloc.segments": ("segments_disjoint", "segment_allocations"),
}
# Policy ids no o2-run check evaluates: they are assumed on every run. Each
# execution that uses one is an enumerated skip, so it can never qualify.
# runtime.segment_arena_gas (ArenaHost) describes the arena table after its
# validation, where a segment starts one cell after the previous one. The pinned
# runner does not run that step: there it starts where the previous one ends, so
# the contract is false of a run with adjacent dictionaries and no check of this
# runner could support it. No check here follows the pointers
# derived from an allocation, which alloc.provenance is about.
# tools/check_vm_contracts.py does, for both alloc ids on the same programs'
# runs, but its result is a separate test and qualifies nothing.
# alloc.entry and arena.validated are promises of the caller. The runner calls
# an entry itself, so its runs say nothing about another caller.
UNCHECKED = frozenset({"host.returned_block", "runtime.segment_arena_gas", "alloc.provenance",
                       "alloc.entry", "arena.validated"})
# Each AIR id with its segment kind (Kind.typeName), its o2-run and
# cairo-vm-lean builtin name and the cells of one instance.
KINDS = {
    "air.pedersen": ("Pedersen", "pedersen", 3),
    "air.poseidon": ("Poseidon", "poseidon", 6),
    "air.bitwise": ("Bitwise", "bitwise", 5),
    "air.ec_op": ("EcOp", "ec_op", 7),
    "air.range_check96": ("RangeCheck96", "range_check96", 1),
    "air.add_mod": ("AddMod", "add_mod", 7),
    "air.mul_mod": ("MulMod", "mul_mod", 7),
}
AIR = frozenset(KINDS)
MODEL = "model.builtin_segments"
# Kinds whose function segmentValidB leaves uninterpreted: it accepts a wrong
# but consistent output. The recompute and cairo-vm-lean refuse it.
UNINTERPRETED = ("Pedersen", "Poseidon", "EcOp")
# An air.* id follows from the model premise, and needs runs that reach its kind.
ID_CHECKS.update({ident: ID_CHECKS[MODEL] for ident in KINDS})
SCOPE = "tested-runs"
CLAIM = ("Checked on the listed executions only. A pass is evidence for those runs, not a proof for all runs, "
         "and does not show that every listed statement of a program was executed.")
REQUIRED_CONTROLS = frozenset({
    "production-refuses-cheatcode", "empty-dictionaries-accepted", "table-refuses-omitted-kind", "table-refuses-dropped-row",
    "table-refuses-added-row", "table-refuses-shifted-base", "table-refuses-swapped-kinds",
    "memory-refuses-changed-cell", "qualify-refuses-other-execution", "qualify-refuses-unknown-kind",
    "qualify-refuses-rows-past-image", "qualify-refuses-wrong-Bitwise", "qualify-refuses-wrong-RangeCheck96",
    "qualify-refuses-wrong-AddMod", "qualify-refuses-wrong-MulMod"})
LEAN_CONTROLS = frozenset({f"cairo-vm-lean-refuses-wrong-{kind}" for kind, _, _ in KINDS.values()} | {
    "cairo-vm-lean-refuses-undeclared-builtin", "cairo-vm-lean-return-mismatch-detected"})
# Every skip names one of these reasons. Anything else is unexplained.
SKIPS = {
    "artifact-unavailable": "the coverage row's artifact is not on disk with the bound sha256",
    "image-limit": "the relocated image exceeds hc-check qualify's 65536-cell limit",
    "hints": "the image has hints; the independent VMs run hint-free images only",
    "cost-table": "the program reads the runner-installed cost table, which a CairoZero image cannot hold",
    "parameter": "main takes a parameter the independent wrapper does not supply",
    "engine-unavailable": "the engine was not given (--cairo-vm-lean / --ocaml)",
    "no-runtime-check": "no check evaluates this contract; it is assumed on every run",
    "not-exercised": "the run never reaches the contract (no System pointer, or no instance of the builtin)",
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
        # One request at a time. Interleaved workers would read the answer
        # about another run.
        self.lock = threading.Lock()

    def ask(self, request):
        with self.lock:
            return self.exchange(request)

    def exchange(self, request):
        self.process.stdin.write(json.dumps(request, separators=(",", ":")) + "\n")
        self.process.stdin.flush()
        ensure(select.select([self.process.stdout], [], [], 600)[0], "cairo-vm-lean timed out")
        answer = self.process.stdout.readline(100_000_000)
        ensure(answer.endswith("\n"), "truncated cairo-vm-lean response")
        return json.loads(answer)


def derive(store):
    """The builtin table and dense relocated memory of an unrelocated store.

    Written from the layout rule alone (segment 0 starts at 1, each next
    segment where the previous one ends, builtin segments extended to whole
    instances), independently of o2-run's table."""
    cells, sizes = {}, {}
    for seg, off, value in store["cells"]:
        ensure((seg, off) not in cells, "repeated cell")
        cells[seg, off] = value
        sizes[seg] = max(sizes.get(seg, 0), off + 1)
    names = {builtin: (kind, width) for kind, builtin, width in KINDS.values()}
    widths = {seg: names[b][1] for b, seg in store["builtins"] if b in names}
    base, at = {}, 1
    for seg in range(max([*sizes, *(s for _, s in store["builtins"])], default=-1) + 1):
        base[seg] = at
        at += -(-sizes.get(seg, 0) // widths.get(seg, 1)) * widths.get(seg, 1)
    memory = ["0"] * at
    for (seg, off), value in cells.items():
        memory[base[seg] + off] = str(base[value[0]] + value[1]) if isinstance(value, list) else value
    table = {}
    for builtin, seg in store["builtins"]:
        if builtin in names and sizes.get(seg):
            kind, width = names[builtin]
            table[kind] = {"base": base[seg], "rows": -(-sizes[seg] // width)}
    return table, memory


def table_defect(claimed, table):
    """Why a claimed segment table is not the derived one, or None."""
    if not isinstance(claimed, dict) or set(claimed) != set(table):
        return f"segment kinds {sorted(claimed) if isinstance(claimed, dict) else claimed} != {sorted(table)}"
    for kind in sorted(table):
        if claimed[kind] != table[kind]:
            return f"{kind}: {claimed[kind]} != {table[kind]}"
    return None


def memory_defect(claimed, memory):
    """Why a claimed dense memory is not the derived one, or None. A segment
    may end in reserved cells that were never written: those must be 0."""
    if claimed[:len(memory)] != memory or any(x != "0" for x in claimed[len(memory):]):
        return f"relocated memory of {len(claimed)} cells differs from the store's {len(memory)}"
    return None


def write_witness(folder, name, casm, memory, segments, execution_sha=None):
    """The two files `hc-check qualify` reads, bound by sha256."""
    execution, table = folder / f"{name}.execution.json", folder / f"{name}.segments.json"
    execution.write_text(json.dumps({"format": "hc-execution/closed/v1", "casm_sha256": digest(casm),
                                     "steps": 0, "memory": memory}))
    table.write_text(json.dumps({"format": "hc-builtin-segments/v1",
                                 "execution_sha256": execution_sha or digest(execution), "segments": segments}))
    return execution, table


def qualify(checker, casm, execution, segments):
    """(receipt field or None, stderr) of hc-check qualify."""
    run = subprocess.run([str(checker), "qualify", str(casm), str(execution), str(segments), "--json"],
                         capture_output=True, text=True, timeout=600)
    if not run.stdout:
        ensure(run.returncode != 0, "hc-check qualify accepted without a receipt")
        return None, run.stderr.strip()[:300]
    field = json.loads(run.stdout)["contract_qualification"]
    ensure(field["discharges"] == [] and field["scope"] == "this-execution", "qualify receipt scope")
    ensure((field["status"] == "pass") == (run.returncode == 0), "qualify exit status differs from its receipt")
    return field, run.stderr.strip()[:300]


def observe(o2_run, sierra, casm, profile, folder, name):
    """One o2-run check-contracts run. Returns (report or None, stderr, paths)."""
    paths = {k: folder / f"{name}.{k}.json" for k in ("execution", "segments", "store")}
    run = subprocess.run([str(o2_run), "check-contracts", str(sierra), "--artifact", str(casm),
                          "--available-gas", str(GAS), "--profile", profile,
                          *(x for k, p in paths.items() for x in (f"--{k}", str(p)))],
                         capture_output=True, text=True, timeout=600)
    if run.returncode != 0:
        return None, run.stderr.strip()[-400:] or f"exit {run.returncode}", paths
    report = json.loads(run.stdout)
    ensure(report.get("format") == "contract-checks/v1", f"{name}: o2-run report format")
    return report, "", paths


def lean_verdicts(answer, table, builtins):
    """Compare cairo-vm-lean's builtin validity with the table. It must answer
    for exactly the run's builtins and see the same number of instances."""
    if "error" in answer:
        return {"status": "fail", "detail": answer["error"]}
    valid = {b: v["valid"] for b, v in answer.items()}
    if set(answer) != set(builtins):
        return {"status": "fail", "detail": f"answer for {sorted(answer)}, run has {sorted(builtins)}"}
    rows = {kind: answer[b]["rows"] for kind, b, _ in KINDS.values() if b in answer and answer[b]["rows"]}
    if rows != {kind: seg["rows"] for kind, seg in table.items()}:
        return {"status": "fail", "detail": f"instances {rows} differ from the table", "valid": valid}
    return {"status": "pass" if all(valid.values()) else "fail", "valid": valid}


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


def used_ids(operations):
    """The ids one route's operation report depends on, with the model premise."""
    uses = set(operations.get("assumed_contracts") or {}) | receipt_ids(operations)
    return uses | {MODEL} if uses & AIR else uses


def receipt_ids(operations):
    """The ids whose rows the range-segment, ownership and gas receipts carry."""
    uses = set()
    if (operations.get("range_segment") or {}).get("discharged") is True and any(
            scope == "range_check" for _, scope in operations["obligations"]):
        uses.add("air.range_check")
        if (operations["range_segment"].get("runtime_return") or {}).get("required") is True:
            uses.add("starknet_os.program_tail")
    ownership = operations.get("ownership") or {}
    contract, append = ownership.get("contract") or {}, ownership.get("append") or {}
    if contract.get("verified") is True and contract.get("fresh"):
        uses.add("alloc.segments")
    if append.get("verified") is True and append.get("fresh"):
        uses |= {"alloc.segments", "alloc.provenance"}
    calls, arena = ownership.get("calls") or {}, ownership.get("arena") or {}
    if calls.get("verified") is True and calls.get("fresh") and append.get("verified") is not True:
        uses |= {"alloc.segments", "alloc.provenance", "alloc.entry"}
    if arena.get("verified") is True and arena.get("sites"):
        uses.add("arena.validated")
    gas = operations.get("gas_composition") or {}
    return uses | {ident for field, ident in (("host_assumption", "starknet_os.syscall_gas"),
                                              ("arena_assumption", "runtime.segment_arena_gas")) if gas.get(field)}


def execute(case, route, row, args, work, reference_results):
    """Run every engine on one execution. Returns the execution record."""
    ops = row["operations"][route]
    uses = used_ids(ops)
    record = {"case": case, "route": route, "uses": sorted(uses), "checks": {}, "engines": {}, "skips": {}}
    located = locate(case, route, ops["backend"], args.native)
    if located is None:
        record["skip"] = "artifact-unavailable"
        return record
    sierra, casm = located
    record.update(sierra_sha256=digest(sierra), casm_sha256=digest(casm))
    profile = "test" if "host.cheatcode" in uses else "production"
    record["profile"] = profile
    report, error, paths = observe(args.o2_run, sierra, casm, profile, work, f"{case}.{route}")
    if report is None:
        record["error"] = error
        return record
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

    # The table and memory against the store, then hc-check qualify on them.
    store = json.loads(paths["store"].read_text())
    table, memory = derive(store)
    record["segments"] = table
    if not report["image_written"]:
        record["skips"]["segment_table"] = record["skips"]["qualify"] = "image-limit"
    else:
        defect = table_defect(json.loads(paths["segments"].read_text())["segments"], table) or memory_defect(
            json.loads(paths["execution"].read_text())["memory"], memory)
        record["checks"]["segment_table"] = "fail" if defect else "pass"
        if defect:
            record.setdefault("details", {})["segment_table"] = defect[:300]
        if table:
            field, error = qualify(args.checker, casm, paths["execution"], paths["segments"])
            record["checks"]["qualify"] = field["status"] if field else "fail"
            if field:
                record["qualify_kinds"] = {k: v["valid"] for k, v in field["segments"].items()}
            if record["checks"]["qualify"] == "fail":
                record.setdefault("details", {})["qualify"] = error
        else:
            record["checks"]["qualify"] = "not-applicable"
    for path in paths.values():
        path.unlink(missing_ok=True)

    # Independent engines.
    image = report["independent_image"]
    lean = args.lean_engine
    if lean is None:
        record["engines"][LEAN_DIFF] = record["engines"][LEAN_RUN] = {"skip": "engine-unavailable"}
    else:
        record["engines"][LEAN_DIFF] = lean_verdicts(lean.ask(store), table, report["builtins"])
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
    if ident in UNCHECKED:
        return "skip", "no-runtime-check"
    if "skip" in record:
        return "skip", record["skip"]
    if "error" in record:
        return "fail", "o2-run: " + record["error"][:200]
    if not record.get("result_ok"):
        return "fail", f"result {record.get('result')} differs"
    if ident == "host.cheatcode" and record.get("profile") != "test":
        return "fail", "cheatcode run outside the test profile"
    bad = engines_failed(record)
    if bad:
        return "fail", "engine " + ",".join(bad)
    # An unexpected cheatcode invalidates the run for every id.
    if record["checks"].get("cheatcodes") != "pass":
        return "fail", "cheatcodes: " + str(record.get("details", {}).get("cheatcodes"))
    for check in needs:
        if record["checks"].get(check) == "fail":
            return "fail", f"{check}: {record.get('details', {}).get(check, 'fail')}"
    if ident == MODEL or ident in AIR:
        # Zero rows say nothing about a contract. The pinned model must also
        # have judged the same memory.
        if not record["segments"] or (ident in AIR and KINDS[ident][0] not in record["segments"]):
            return "skip", "not-exercised"
        if record["engines"][LEAN_DIFF].get("status") != "pass":
            return "skip", "engine-unavailable"
    for check in needs:
        status = record["checks"].get(check)
        if status == "pass":
            continue
        if status is None and check in record["skips"]:
            return "skip", record["skips"][check]
        if status == "not-applicable":
            return "skip", "not-exercised"
        return "fail", f"{check}: {record.get('details', {}).get(check, status)}"
    return "pass", ""


def applies(record, ident):
    """Which executions check an id: those that use it, and for three ids also
    every run with the feature they describe, so that a failure there blocks."""
    if ident in record["uses"]:
        return True
    if ident not in ("air.range_check", "starknet_os.syscall_gas", "alloc.segments"):
        return False
    if "skip" in record or "error" in record:
        return True
    if ident == "air.range_check":
        return record.get("builtins", {}).get("range_check", {}).get("cells", 0) > 0
    if ident == "starknet_os.syscall_gas":
        return "starknet_os.syscall_io" in record["uses"]
    return True  # alloc.segments: every execution's segments


def aggregate(records, policy):
    production = {c["id"]: c["production"] for c in policy["contracts"]}
    routes = {c["id"]: c["route"] for c in policy["contracts"]}
    contracts, rows = {}, []
    # Every declared id is either checked or listed as unchecked, never dropped.
    listed = (set(ID_CHECKS) - {MODEL}) | UNCHECKED
    if listed != set(routes):
        raise ValueError(f"contract ids without a declared run check status: {sorted(listed ^ set(routes))}")
    for ident, needs in [*ID_CHECKS.items(), *((i, ()) for i in sorted(UNCHECKED))]:
        entry = {"programs": 0, "passed": 0, "failed": 0, "skipped": 0, "unexplained_skips": 0,
                 "checks": list(needs), "production": production.get(ident, ident == MODEL),
                 "qualifiable": ident in policy["models"] or (ident in routes and ident not in trust_policy.NOT_MODELLED
                                                   and routes[ident] in trust_policy.QUALIFYING),
                 "scope": SCOPE, "failures": [], "skips": []}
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
        for engine, v in sorted(r.get("engines", {}).items()):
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


def forged_tables(table):
    """Tables that misstate a run's segments. All are well formed."""
    kind = next(k for k in sorted(table) if table[k]["rows"] > 1)
    first, second = sorted(table)[:2]

    def edit(**fields):
        return dict(table, **{kind: dict(table[kind], **fields)})
    return {
        "omitted-kind": {k: v for k, v in table.items() if k != kind},
        "dropped-row": edit(rows=table[kind]["rows"] - 1),
        "added-row": edit(rows=table[kind]["rows"] + 1),
        "shifted-base": edit(base=table[kind]["base"] + 1),
        "swapped-kinds": dict(table, **{first: table[second], second: table[first]}),
    }


def corrupt(store, kind):
    """The store with one cell of the kind's segment changed to an invalid value."""
    _, builtin, width = next(k for k in KINDS.values() if k[0] == kind)
    seg = dict(store["builtins"])[builtin]
    cells = [c for c in store["cells"] if c[0] == seg]
    size = max(c[1] for c in cells) + 1
    if kind == "RangeCheck96":
        at, value = 0, str(2**96)
    elif kind in ("AddMod", "MulMod"):
        at, value = size - 1, "2"  # the last header must have n = 1
    else:
        at = {"Pedersen": 2, "Poseidon": 3, "Bitwise": 2, "EcOp": 5}[kind]
        value = str(int(next(c[2] for c in cells if c[1] == at)) ^ 1)
    ensure(kind not in ("AddMod", "MulMod") or size % width == 0, f"{kind}: partial last row")
    return dict(store, cells=[[s, o, value] if (s, o) == (seg, at) else [s, o, v] for s, o, v in store["cells"]])


def empties_accepted(report):
    """Whether the empty-dictionary run is the intended layout and passes."""
    if report is None or [report["status"], report["values"]] != ["success", ["5"]]:
        return False
    checks = {c["id"]: c["status"] for c in report["checks"]}
    needs = {*ID_CHECKS["runtime.segment_arena"], *ID_CHECKS["runtime.dict_squash"], "artifact_binding"}
    return report["dictionaries"] == {"allocations": 4, "squashes": 4, "empty": 3, "shared_starts": 3} and all(
        checks.get(check) == "pass" for check in needs)


def controls(args, work, records):
    """Controls on real runs. The empty-dictionary run must pass. Each
    mutation must be refused by the component that owns it. Returns (results, what hc-check alone says)."""
    out, alone = {}, {}
    passed = [r for r in records if r["route"] == "reference" and r.get("segments")
              and r["checks"].get("qualify") == "pass"]

    def rerun(record):
        base = CORPUS / record["case"]
        report, error, paths = observe(args.o2_run, base / "program.sierra.json", base / "program.casm.json",
                                       record["profile"], work, "control")
        ensure(report is not None, f"control run: {error}")
        return report, base / "program.casm.json", {k: json.loads(p.read_text()) for k, p in paths.items()}

    # Wrong builtin values, per kind.
    for kind, builtin, _ in KINDS.values():
        record = next((r for r in passed if kind in r["segments"]), None)
        if record is None:
            continue
        _, casm, files = rerun(record)
        wrong = corrupt(files["store"], kind)
        table, memory = derive(wrong)
        field, _ = qualify(args.checker, casm, *write_witness(work, "wrong", casm, memory, table))
        refused = field is not None and field["status"] == "fail" and field["segments"][kind]["valid"] is False
        if kind in UNINTERPRETED:
            alone[f"wrong-{kind}"] = "refused" if refused else "accepted (hash identity not claimed)"
        else:
            out[f"qualify-refuses-wrong-{kind}"] = refused
        if args.lean_engine is not None:
            answer = args.lean_engine.ask(wrong)
            out[f"cairo-vm-lean-refuses-wrong-{kind}"] = answer.get(builtin, {}).get("valid") is False

    # Forged tables and memory.
    record = next((r for r in passed if len(r["segments"]) > 1
                   and any(s["rows"] > 1 for s in r["segments"].values())), None)
    if record is not None:
        _, casm, files = rerun(record)
        table, memory = derive(files["store"])
        for name, forged in forged_tables(table).items():
            out[f"table-refuses-{name}"] = table_defect(forged, table) is not None
            field, _ = qualify(args.checker, casm, *write_witness(work, "forged", casm, memory, forged))
            alone[f"table-{name}"] = "refused" if field is None or field["status"] == "fail" else "accepted"
        changed = list(memory)
        changed[-1] = str(int(changed[-1]) + 1)
        out["memory-refuses-changed-cell"] = memory_defect(changed, memory) is not None

        def rejected(segments, sha=None):
            return qualify(args.checker, casm, *write_witness(work, "bad", casm, memory, segments, sha))[0] is None
        out["qualify-refuses-other-execution"] = rejected(table, "0" * 64)
        out["qualify-refuses-unknown-kind"] = rejected(dict(table, Keccak={"base": 1, "rows": 1}))
        kind = sorted(table)[0]
        field, _ = qualify(args.checker, casm, *write_witness(work, "long", casm, memory, dict(
            table, **{kind: dict(table[kind], rows=len(memory))})))
        out["qualify-refuses-rows-past-image"] = field is not None and field["status"] == "fail"

    cheat = CORPUS / "sn_cheatcode"
    report, _, _ = observe(args.o2_run, cheat / "program.sierra.json", cheat / "program.casm.json", "production",
                           work, "cheat")
    out["production-refuses-cheatcode"] = report is not None and {
        c["id"]: c["status"] for c in report["checks"]}.get("cheatcodes") == "fail"

    # The dictionary contracts must hold on an ordinary run with empty dictionaries.
    report, _, _ = observe(args.o2_run, EMPTY_DICTIONARIES / "program.sierra.json",
                           EMPTY_DICTIONARIES / "program.casm.json", "production", work, "empty")
    out["empty-dictionaries-accepted"] = empties_accepted(report)

    # The independent executions of a hint-free image.
    plain = {"case": "bitwise_ops", "profile": "production"}
    report, _, _ = rerun(plain)
    wrapped = report["independent_image"]
    tampered = list(report["return_cells"])
    tampered[-1] = str((int(tampered[-1]) + 1) % PRIME)
    if args.lean_engine is not None:
        def lean_run(declared):
            return args.lean_engine.ask({"run": {"words": wrapped["words"], "declared": declared, "fuel": 100000,
                                                 "returns": wrapped["returns"]}})
        out["cairo-vm-lean-refuses-undeclared-builtin"] = lean_run([]).get("end") != "ok"
        good = lean_run(wrapped["declared"])
        out["cairo-vm-lean-return-mismatch-detected"] = same_returns(
            report["return_cells"], good.get("return_cells")) and not same_returns(tampered, good.get("return_cells"))
    if args.ocaml is not None:
        out["ocaml-refuses-undeclared-builtin"] = ocaml_run(args.ocaml, dict(wrapped, declared=[]))["end"] != "ok"
        good = ocaml_run(args.ocaml, wrapped)
        out["ocaml-return-mismatch-detected"] = same_returns(
            report["return_cells"], good.get("return_cells")) and not same_returns(tampered, good.get("return_cells"))
    return out, alone


def review(report, coverage, policy, o2_run):
    """Why this report is not evidence for this coverage file. The gate calls
    it, and any defect leaves every id unqualified. `o2_run` is the runner binary
    of this build: the report must come from that binary, and without one it is
    not evidence.

    The per-id summary is computed again from the execution records, and the
    records must be exactly the coverage file's 2.22.0 executions."""
    defects = []

    def need(ok, message):
        if not ok:
            defects.append(message)
    try:
        profile = coverage["profiles"][VERSION]
        need(report["format"] == FORMAT and report["version"] == VERSION, "format or version")
        need(report["scope"] == SCOPE and report["claim"] == CLAIM, "scope statement")
        need(report["subset"] is None, "a subset run qualifies nothing")
        need(report["corpus_manifest_sha256"] == profile["manifest_sha256"], "corpus manifest")
        need(report["tools"]["checker_sha256"] == coverage["checker_sha256"], "checked with another hc-check")
        need(report["tools"]["checks_source_sha256"] == digest(CHECKS_SOURCE), "o2-run checks source changed")
        if o2_run is None or not Path(o2_run).is_file():
            need(False, "no o2-run binary to compare with (--o2-run)")
        else:
            need(report["tools"]["o2_run_sha256"] == digest(o2_run), "checked with another o2-run")
        need(report["tools"]["driver_sha256"] == digest(Path(__file__)), "tools/check_contracts.py changed")
        records = report["executions"]
        found = {(r["case"], r["route"]): r for r in records}
        wanted = {(row["case"], route): ops for row in profile["cases"] for route, ops in row["operations"].items()}
        need(len(found) == len(records) and set(found) == set(wanted), "executions are not the coverage file's")
        for key in sorted(set(found) & set(wanted)):
            record, ops = found[key], wanted[key]
            need(record["uses"] == sorted(used_ids(ops)), f"{'/'.join(key)}: contract ids differ")
            if "skip" not in record:
                need(all(record[k] == ops["backend"][k] for k in ("sierra_sha256", "casm_sha256")),
                     f"{'/'.join(key)}: another artifact")
        contracts, engines, rows = aggregate(records, policy)

        def plain(value):
            return json.dumps(value, sort_keys=True)
        need(plain([contracts, engines, rows]) == plain([report["contracts"], report["engines"], report["rows"]]),
             "summary differs from the execution records")
        control = report["controls"]
        lean = engines.get(LEAN_DIFF, {}).get("passed", 0) > 0
        need(REQUIRED_CONTROLS | (LEAN_CONTROLS if lean else set()) <= set(control)
             and all(v is True for v in control.values()), "controls missing or not as required")
    except (KeyError, TypeError, AttributeError, ValueError) as exc:
        defects.append(f"malformed report ({type(exc).__name__}: {exc})")
    return defects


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
            control, alone = controls(args, work, records)
    finally:
        if lean_ctx is not None:
            lean_ctx.__exit__(None, None, None)
    contracts, engines, keyed = aggregate(records, policy)
    report = {
        "format": FORMAT,
        "version": VERSION,
        "scope": SCOPE,
        "claim": CLAIM,
        "coverage_sha256": sha256(raw_coverage).hexdigest(),
        "corpus_manifest_sha256": profile["manifest_sha256"],
        "subset": sorted(set(args.cases.split(","))) if args.cases else None,
        "tools": {"o2_run_sha256": digest(args.o2_run), "checker_sha256": digest(args.checker),
                  "checks_source_sha256": digest(CHECKS_SOURCE), "driver_sha256": digest(Path(__file__))},
        "engines": engines,
        "controls": control,
        "hc_check_alone": alone,
        "contracts": contracts,
        "rows": keyed,
        "executions": records,
    }
    report_path.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    failed = {i: e["failed"] for i, e in contracts.items() if e["failed"]}
    bad_controls = [k for k, v in control.items() if not v]
    wanted = REQUIRED_CONTROLS | (LEAN_CONTROLS if args.lean_engine is not None else set())
    if not args.cases:
        bad_controls += sorted(wanted - set(control))
    unexplained = {i: e["unexplained_skips"] for i, e in contracts.items() if e["unexplained_skips"]}
    for ident, e in contracts.items():
        print(f"{ident}: {e['passed']}/{e['programs']} passed, {e['failed']} failed, {e['skipped']} skipped",
              file=sys.stderr)
    for engine, e in sorted(engines.items()):
        print(f"engine {engine}: {e['passed']} passed, {e['failed']} failed, skipped {e['skipped']}", file=sys.stderr)
    print(f"controls: {sum(control.values())}/{len(control)} as required", file=sys.stderr)
    if failed or bad_controls:
        raise SystemExit(f"contract qualification failed: {failed} controls {bad_controls}")
    if not args.cases:
        for defect in review(json.loads(report_path.read_text()), coverage, policy, args.o2_run):
            raise SystemExit(f"contract qualification report is not usable: {defect}")
    print(f"contract qualification: no failures on the tested runs; unexplained skips {unexplained or 'none'}; "
          f"{CLAIM} Report {report_path}")


if __name__ == "__main__":
    main()
