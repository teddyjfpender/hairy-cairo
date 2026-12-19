"""Measure native Cairo fidelity from source. No fallback to the pinned front end.

The oracle produces the independent reference and validates the native Sierra.
Both local backends must match its CASM. All available outputs are compared
by running ::main in the pinned VM. Unmetered and metered scores are separate.

Every resource pair in the report is [native, upstream]. Strict O1 comparisons
are per input and per metric against the pinned Cairo compiler. They require no
increase in steps, holes or any builtin count, and equal metered gas usage.
Bytecode size is reported separately, following ADR 0009. These are VM
measurements, independent of the certification scope or any Cairo 0 comparison.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_sierra import CORPUS, ROOT, casm  # noqa: E402
from release_corpus import HISTORICAL  # noqa: E402
from sierra_diff import first_differences  # noqa: E402
import native_evidence  # noqa: E402

PROFILES = {UPSTREAM_VERSION: CORPUS, LEGACY_VERSION: HISTORICAL}
GAS = 1 << 40
MODES = ("unmetered", "metered")
LOOPS = {
    "fib": 1000, "felt_loop": 1000, "recurrence": 256, "u128_checked": 300,
    "div12289": 256, "pedersen_chain": 64, "poseidon_chain": 64,
}
COUNTERS = ("steps", "memory_holes", "bytecode_len")


class Failed(Exception):
    """An unexpected failure at a named stage."""


def measurement(inputs: list[str], got: dict, ref: dict, metered: bool) -> dict:
    """Validate both VM reports and compare the union of used builtins."""
    def count(n):
        if type(n) is not int or n < 0:
            raise Failed(f"invalid VM resource count {n!r}")
        return n

    def gas(result):
        if result["gas"] is not metered:
            raise Failed("VM reported the wrong metering mode")
        used = result["gas_consumed"]
        if used is None:
            return None
        if not metered or not isinstance(used, str) or not used.isascii() or not used.isdecimal():
            raise Failed(f"invalid VM gas counter {used!r}")
        return int(used)

    def pair(key):
        return [count(r[key]) for r in (got, ref)]

    if not all(isinstance(r["builtins"], dict) for r in (got, ref)):
        raise Failed("invalid VM builtin report")
    builtins = {key: [count(r["builtins"].get(key, 0)) for r in (got, ref)]
                for key in sorted(got["builtins"].keys() | ref["builtins"].keys())}
    sizes = {key: pair(key) for key in COUNTERS}
    runtime = {"steps": sizes["steps"], "memory_holes": sizes["memory_holes"],
               **{f"builtin/{key}": counts for key, counts in builtins.items()}}
    return {"inputs": inputs, "status": got["status"], "values": got["values"],
            **sizes, "builtins": builtins, "gas": [gas(got), gas(ref)],
            "regressions": {k: [a, b] for k, (a, b) in runtime.items() if a > b},
            "same_resources": all(a == b for a, b in runtime.values())}


def o1_errors(name: str, mode: str, result: dict) -> list[str]:
    errors = []
    for row in result["samples"]:
        failures = dict(row["regressions"])
        if mode == "metered" and (None in row["gas"] or row["gas"][0] != row["gas"][1]):
            failures["gas"] = row["gas"]
        if failures:
            errors.append(f"{name} {mode} {row['inputs']}: [native, upstream] {failures}")
    return errors


def invoke(*cmd: str | Path, native: bool = False) -> bytes:
    # Native compilation must work even when HC_ORACLE is unusable.
    env = dict(os.environ, HC_ORACLE="/nonexistent/hc-oracle") if native else None
    try:
        p = subprocess.run(cmd, capture_output=True, env=env, timeout=45)
    except subprocess.TimeoutExpired as error:
        raise Failed(f"{Path(cmd[0]).name}: timeout") from error
    except OSError as error:
        raise Failed(f"{Path(cmd[0]).name}: {error}") from error
    if p.returncode:
        lines = p.stderr.decode("utf-8", errors="replace").strip().splitlines()
        reason = " ".join(lines[:2])[:380] if lines else f"exit {p.returncode}"
        raise Failed(f"{Path(cmd[0]).name}: {reason}")
    return p.stdout


def validate_runner(vm: Path, target: str):
    version = invoke(vm, "--version").decode().split()
    if len(version) != 2 or version[1] != target:
        raise Failed(f"wrong VM for Cairo {target}: {version}")


def canonical(doc: dict, renumber: bool, *, keep_names: bool = False) -> dict:
    """Optionally abstract concrete declaration IDs or drop debug names.

    Keep declaration order, type flags, user type hashes, variable IDs, entry
    points, branch targets and all signatures. No string or expression folding.
    """
    maps = {kind: {row["id"]["id"]: i for i, row in enumerate(doc[key])}
            for kind, key in (("t", "type_declarations"), ("l", "libfunc_declarations"), ("f", "funcs"))}

    def walk(x, kind=None):
        if isinstance(x, list):
            return [walk(y, kind) for y in x]
        if not isinstance(x, dict):
            return x
        if isinstance(x.get("id"), int):
            num = x["id"]
            out = dict(x)
            if not keep_names:
                out.pop("debug_name", None)
            if renumber and kind:
                out["id"] = maps[kind][num]
            return out
        kinds = {"type_declarations": "t", "libfunc_declarations": "l", "funcs": "f",
                 "Type": "t", "UserFunc": "f", "Libfunc": "l", "param_types": "t",
                 "ret_types": "t", "libfunc_id": "l", "ty": "t", "id": kind}
        return {k: walk(v, kinds.get(k)) for k, v in x.items() if keep_names or k != "debug_name"}

    return walk(doc)


def gas_boundaries(vm, base, native, inputs, gas_pair):
    """Probe both observed consumption amounts. Upfront refusal is distinct from panic."""
    def run(program, budget):
        argv = [v for a in inputs for v in ("--arg", a)]
        try:
            doc = json.loads(invoke(vm, "run", program, *argv, "--available-gas", str(budget)))
        except Failed as exc:
            if str(exc) == f"{Path(vm).name}: Error: Not enough gas to call function.":
                return ["entry-refusal", [], None]
            raise
        return [doc["status"], doc["values"], doc["gas_consumed"]]

    budgets = {0} | {max(0, int(g) + d) for g in gas_pair if g is not None for d in (-1, 0, 1)}
    return [{"budget": b, "reference": run(base, b), "native": run(native, b)}
            for b in sorted(budgets)]


def sample_inputs(name: str) -> list[list[str]]:
    if name.startswith("corpus/"):
        return [[]]
    stem = name.removeprefix("o1/")
    values = [0, 1, 2, 7, 21, 63, LOOPS[stem]]
    if stem == "div12289":
        values += [255, 257]
    return [[str(value)] for value in values]


def floor_entry(name: str, mode: str, result: dict) -> list[str]:
    """An exact runtime match covers all inputs, steps, holes and builtin counts."""
    if result["status"] == "both_reject" and mode == "unmetered" and name.startswith("corpus/"):
        return ["both_reject"]
    if result["status"] != "pass":
        raise ValueError(f"{name} {mode}: cannot score {result['status']}")
    samples = result["samples"]
    if [s["inputs"] for s in samples] != sample_inputs(name):
        raise ValueError(f"{name} {mode}: missing or changed VM samples")
    matches = ["pass"]
    if result["renumbered"]:
        matches.append("renumbered")
    if all(sample["same_resources"] for sample in samples):
        matches.append("same_resources")
    return matches


def proposed_floor(rows: dict) -> str:
    """Keep each case on a separate line for reviewable diffs."""
    entries = []
    for name, row in sorted(rows.items()):
        record = {mode: floor_entry(name, mode, row[mode]) for mode in MODES}
        if name.startswith("o1/"):
            record["inputs"] = sample_inputs(name)
        entries.append(f"  {json.dumps(name)}: {json.dumps(record)}")
    return "{\n" + ",\n".join(entries) + "\n}\n"


def check_floor(rows: dict, floor: dict, cases, modes=MODES, *, selected=None) -> None:
    """Compare a whole run or an explicit subset against the complete inventory."""
    if not isinstance(floor, dict) or floor.keys() != set(cases):
        raise ValueError("changed native case set, review missing and new programs")
    required = set(cases if selected is None else selected)
    if not required or not required <= floor.keys() or rows.keys() != required:
        raise ValueError("incomplete native measurement set")
    for name, entry in floor.items():
        keys = set(MODES)
        if name.startswith("o1/"):
            keys.add("inputs")
            if not isinstance(entry, dict) or entry.get("inputs") != sample_inputs(name):
                raise ValueError(f"{name}: changed O1 input set")
        if not isinstance(entry, dict) or entry.keys() != keys:
            raise ValueError(f"{name}: malformed native floor entry")
        for mode in MODES:
            expected = entry[mode]
            allowed = [["pass"], ["pass", "renumbered"], ["pass", "same_resources"],
                       ["pass", "renumbered", "same_resources"]]
            if mode == "unmetered" and name.startswith("corpus/"):
                allowed.append(["both_reject"])
            if expected not in allowed:
                raise ValueError(f"{name} {mode}: malformed native floor criteria")
    failures = []
    for name, row in rows.items():
        for mode in modes:
            actual = floor_entry(name, mode, row[mode])
            missing = sorted(set(floor[name][mode]) - set(actual))
            if missing:
                failures.append(f"{name} {mode}: lost {', '.join(missing)}")
    if failures:
        raise ValueError("\n".join(failures))


def disabled_api(args, source, mode, target):
    """Both tools must diagnose the frozen call without leaving an artifact."""
    claim = native_evidence.refusal(source, mode)
    with tempfile.TemporaryDirectory(prefix="hc-disabled-gas-") as temp:
        directory = Path(temp)
        native = [args.hs, "compile-cairo", source, "-o", directory / "native",
                  "--frontend", "native", *target, "--lir", directory / "lowered",
                  "--lir-cert", directory / "witness"]
        stock = [args.oracle, "compile", source, "-o", directory / "upstream"]
        for label, cmd in (("native", native), ("upstream", stock)):
            env = dict(os.environ, HC_ORACLE="/nonexistent/hc-oracle") if label == "native" else None
            p = subprocess.run([*cmd, "--no-gas"],
                               env=env, capture_output=True, timeout=45)
            if p.returncode != 1 or p.stdout or list(directory.iterdir()):
                raise Failed(f"{label} invalid refusal or published output (exit {p.returncode})")
            message = p.stderr.decode("utf-8")
            if label == "native":
                start, stop = claim["source_bytes"]
                expected = (f"FE-SEM-1 (bytes {start}-{stop}): "
                            "gas_reserve_create is unavailable with gas disabled")
                if expected not in message:
                    raise Failed(f"wrong native diagnostic: {message[:290]}")
            elif "error[E0006]" not in message or "gas_reserve_create" not in message:
                raise Failed(f"wrong reference diagnostic: {message[:290]}")
    return claim


def evaluate(args, source: Path, case: str, mode: str, work: Path):
    here = work / mode / case
    here.mkdir(parents=True, exist_ok=True)
    flags = ["--no-gas"] if mode == "unmetered" else []
    base = here / "base.json"
    our = here / "native.json"
    ref_casm = here / "oracle.casm"
    target = ["--target-cairo", args.target_cairo]
    results = {"source_sha256": sha256_file(source), "upstream": args.target_cairo}
    stage = "frontend"
    try:
        if (case, mode) == ("corpus/boxed_enum_gas", "unmetered"):
            claim = disabled_api(args, source, mode, target)
            if results["source_sha256"] != sha256_file(source):
                raise Failed("source changed during refusal")
            results.update(status="both_reject", refusal=claim)
            return results
        invoke(args.hs, "compile-cairo", source, "-o", our, "--frontend", "native", *flags, *target,
               "--lir", here / "lir.json", "--lir-cert", here / "lir-cert.json", native=True)
        local = json.loads(our.read_bytes())
        stage = "validate"
        invoke(args.oracle, "casm", our, "-o", ref_casm, *flags)
        stage = "backend"
        meta = here / "meta.json"
        if mode == "metered":
            invoke(args.oracle, "gas-meta", our, "-o", meta)
        receipt = None
        for idx, binary in enumerate([args.rust, args.hs]):
            out = here / f"local{idx}.casm"
            cert = here / f"local{idx}.cert"
            local_meta = here / f"local{idx}.meta"
            extras = ["--gas-meta", local_meta] if mode == "metered" else []
            invoke(binary, "compile-sierra", our, "-o", out, "--cert-v1", cert, "--claims", "registry",
                   *flags, *extras, *target, native=True)
            if extras and meta.read_bytes() != local_meta.read_bytes():
                raise Failed(f"{binary.name} gas metadata differs on native Sierra")
            if casm(out) != casm(ref_casm):
                raise Failed(f"{binary.name} generated different CASM")
            if receipt is not None and receipt != cert.read_bytes():
                raise Failed("local registry certificates differ")
            receipt = cert.read_bytes()
        stage = "checker"
        metadata = ["--no-gas"]
        if mode == "metered":
            costs = here / "costs.json"
            invoke(args.oracle, "gas-costs", our, "-o", costs)
            metadata = ["--meta", meta, "--costs", costs]
        results["scope"] = json.loads(receipt)["scope"]
        if results["scope"] == "complete":
            checked = invoke(args.checker, "sierra-casm-complete", our, here / "local0.casm",
                             here / "local0.cert", *metadata, "--json")
            (here / "receipt.json").write_bytes(checked)
            stage = "lir-checker"
            joined = invoke(args.checker, "lir-sierra", here / "lir.json", our,
                            here / "lir-cert.json", "--json")
            (here / "lir-receipt.json").write_bytes(joined)
            results["evidence"] = native_evidence.lowering(here, args.target_cairo, mode)
        else:
            invoke(args.checker, "sierra-casm", our, ref_casm, cert, *metadata)
            if args.strict:
                raise Failed("incomplete native registry certificate")

        stage = "reference"
        if mode == "metered" and case.startswith("corpus/"):
            base = source.with_suffix(".sierra.json")
        else:
            invoke(args.oracle, "compile", source, "-o", base, *flags)
        reference = json.loads(base.read_bytes())
        results["native_sha256"] = sha256_file(our)
        results["reference_sha256"] = sha256_file(base)
        results["certificate_sha256"] = sha256_file(cert)
        if sha256_file(source) != results["source_sha256"]:
            raise Failed("source changed during compilation")
        results["exact"] = our.read_bytes() == base.read_bytes()
        results["without_debug_names"] = canonical(reference, False) == canonical(local, False)
        native_ids = canonical(local, True, keep_names=True)
        reference_ids = canonical(reference, True, keep_names=True)
        results["renumbered"] = native_ids == reference_ids
        if not results["renumbered"]:
            results["first_differences"] = first_differences(
                native_ids, reference_ids, source, native_evidence.bind_lir(here, args.target_cairo, mode))
        results["renumbered_without_names"] = canonical(reference, True) == canonical(local, True)
        stage = "execution"
        rows = []
        for inputs in sample_inputs(case):
            def execute(sierra):
                gas = ["--available-gas", str(GAS)] if mode == "metered" else []
                argv = [v for a in inputs for v in ["--arg", a]]
                output = json.loads(invoke(args.vm, "run", sierra, *argv, *gas))
                if (not isinstance(output, dict) or output.get("status") not in ("success", "panic")
                        or not isinstance(output.get("values"), list)):
                    raise Failed("invalid VM execution report")
                return output
            ref = execute(base)
            got = execute(our)
            if (got["status"], got["values"]) != (ref["status"], ref["values"]):
                stage = "mismatch"
                raise Failed(f"args {inputs}: {got['status']} {got['values']} vs {ref['status']} {ref['values']}")
            rows.append(measurement(inputs, got, ref, mode == "metered"))
            if mode == "metered" and args.gas_boundaries:
                rows[-1]["budgets"] = gas_boundaries(args.vm, base, our, inputs, rows[-1]["gas"])
        results.update(status="pass", samples=rows)
        if mode == "metered":
            if args.gas_boundaries:
                results["same_boundaries"] = all(
                    b["reference"] == b["native"] for r in rows for b in r["budgets"])
            results["measured_gas"] = all(r["gas"][1] is not None for r in rows)
            results["same_gas"] = (results["measured_gas"] and
                                   all(r["gas"][0] == r["gas"][1] for r in rows))
    except (Failed, KeyError, ValueError, OSError, subprocess.TimeoutExpired) as error:
        reason = str(error).replace(str(ROOT) + "/", "").replace(str(work), "$WORK")
        results.update(status=stage, error=reason)
    return results


def report(rows, modes):
    for family in sorted({name.split("/")[0] for name in rows}):
        rs = [row for name, row in rows.items() if name.startswith(family + "/")]
        for mode in modes:
            status = Counter(row[mode]["status"] for row in rs)
            print(f"{family} {mode}: {status['pass']}/{len(rs)} passed {dict(sorted(status.items()))}")
            samples = [s for row in rs for s in row[mode].get("samples", [])]
            n = len(samples)
            print(f"  VM samples: {sum(s['same_resources'] for s in samples)}/{n} identical resource counts, "
                  f"{sum(not s['regressions'] for s in samples)}/{n} without regressions, "
                  f"{sum(s['bytecode_len'][0] == s['bytecode_len'][1] for s in samples)}/{n} equal bytecode lengths")
        metered = [r["metered"] for r in rs if r["metered"]["status"] == "pass" and
                   r["metered"].get("measured_gas")]
        print(f"  same measured gas: {sum(r['same_gas'] for r in metered)}/{len(metered)}")
        if "unmetered" not in modes:
            continue
        print(f"  both modes: {sum(r['level'] >= 2 for r in rs)}, "
              f"renumbered: {sum(r['level'] >= 3 for r in rs)}, "
              f"renumbered without names: {sum(all(r[m].get('renumbered_without_names') for m in MODES) for r in rs)}, "
              f"byte-identical: {sum(r['level'] == 4 for r in rs)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for binary in ("oracle", "rust", "hs", "checker", "vm"):
        parser.add_argument(binary, type=Path)
    parser.add_argument("--only", action="append")
    parser.add_argument("--target-cairo", choices=sorted(PROFILES), default=UPSTREAM_VERSION)
    parser.add_argument("--jobs", type=int, default=int(os.getenv("HC_CHECK_JOBS", "4")))
    parser.add_argument("--report", type=Path)
    parser.add_argument("--strict", action="store_true",
                        help="require all executions or paired gas API rejection, O1 runtime resources "
                             "at most upstream and O1 measured gas identical")
    parser.add_argument("--gas-boundaries", action="store_true",
                        help="compare gas, return data, panic and entry refusal around each measured cost")
    parser.add_argument("--require-gas-parity", action="store_true",
                        help="enable boundary probes and fail on any metered divergence")
    parser.add_argument("--metered-corpus", action="store_true",
                        help="only run the pinned metered corpus, without recompiling reference source")
    parser.add_argument("--floor", type=Path,
                        help="require the saved normalized Sierra and VM matches per program and mode")
    parser.add_argument("--propose-floor", type=Path,
                        help="write a reviewable candidate floor after a complete strict run")
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    if args.floor or args.propose_floor:
        args.strict = True
    if args.propose_floor and (args.only or args.metered_corpus):
        parser.error("--propose-floor requires all cases in both modes")
    paths = [path.resolve() for path in (args.floor, args.propose_floor, args.report) if path]
    if len(paths) != len(set(paths)):
        parser.error("use distinct floor, proposal and report paths")
    if args.require_gas_parity:
        args.gas_boundaries = args.strict = True
    target = args.target_cairo
    if invoke(args.oracle, "version").decode().strip() != "cairo-lang " + target:
        parser.error(f"expected a Cairo {target} oracle")
    validate_runner(args.vm, target)
    print(f"native compatibility against Cairo {target}")
    cases = {"corpus/" + path.parent.name: path for path in sorted(PROFILES[target].glob("*/program.cairo"))}
    cases.update({"o1/" + name: ROOT / f"bench/o1/workloads/{name}.cairo" for name in sorted(LOOPS)})
    inventory = set(cases)
    modes = ("metered",) if args.metered_corpus else MODES
    if args.metered_corpus:
        cases = {k: p for k, p in cases.items() if k.startswith("corpus/")}
    if args.only:
        cases = {name: path for name, path in cases.items() if any(s in name for s in args.only)}
    if not cases:
        parser.error("no cases")
    with tempfile.TemporaryDirectory(prefix="hc-native-") as tmp:
        work = args.work or Path(tmp)
        def check(item):
            case, source = item
            row = {mode: evaluate(args, source, case, mode, work) for mode in modes}
            if args.metered_corpus:
                return case, row
            level = 0
            if row["unmetered"]["status"] == "pass":
                level = 1
                if row["metered"]["status"] == "pass":
                    level = 2
                    if all(row[m]["renumbered"] for m in MODES):
                        level = 3
                        if all(row[m]["exact"] for m in MODES):
                            level = 4
            row["level"] = level
            return case, row

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            rows = dict(pool.map(check, cases.items()))
    report(rows, modes)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(rows, sort_keys=True, indent=2) + "\n")
    errors = [f"{name} {m}: {r[m].get('error')}" for name, r in rows.items() for m in modes
              if r[m]["status"] not in ("pass", "both_reject") and
              (args.strict or r[m]["status"] in ("mismatch", "backend", "checker"))]
    if args.gas_boundaries:
        observed = {n: r["metered"] for n, r in rows.items() if r["metered"].get("measured_gas")}
        mismatches = [n for n, r in observed.items() if not r["same_gas"] or not r["same_boundaries"]]
        print(f"gas and boundary parity: {len(observed)-len(mismatches)}/{len(observed)} measured")
        if args.require_gas_parity:
            if not observed:
                errors.append("no measured gas counters")
            errors.extend(f"{name}: gas or boundary divergence" for name in mismatches)
    if args.strict:
        for name, row in rows.items():
            if name.startswith("o1/"):
                for mode in MODES:
                    if row[mode]["status"] == "pass":
                        errors.extend(o1_errors(name, mode, row[mode]))
    if errors:
        sys.exit("\n".join(errors))
    try:
        if args.floor:
            check_floor(rows, json.loads(args.floor.read_bytes()), inventory, modes, selected=cases)
        if args.propose_floor:
            if rows.keys() != inventory:
                raise ValueError("cannot propose a partial native floor")
            text = proposed_floor(rows)
            args.propose_floor.parent.mkdir(parents=True, exist_ok=True)
            args.propose_floor.write_text(text)
    except (ValueError, OSError) as exc:
        sys.exit(f"native floor: {exc}")


if __name__ == "__main__":
    main()
