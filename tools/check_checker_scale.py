"""Measure REQ-PERF-5 on complete, metered registry certificates.

Usage: python3 -I tools/check_checker_scale.py ORACLE CHECKER --report FILE
Run separately with the appropriate upstream oracle for each profile. All
work is serial. The diagnostic --quick and --skip-corpus options produce
partial reports. Add --require-linear to fail on a measured glue trend above
the review thresholds, after writing the evidence.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from datetime import datetime, timezone
import json
import math
import os
from pathlib import Path
import platform
import signal
from statistics import median
import subprocess
import sys
import tempfile
from time import monotonic_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_sierra_sim import execute, pinned, read, require  # noqa: E402

PHASES = REPO / "tools/checker_phases.lean"
SERIES = ("fixed", "declarations", "call_chain", "frames")
POWER_LIMIT = 1.20
GROWTH_LIMIT = 1.50
TYPE = "type felt252 = felt252 [storable: true, drop: true, dup: true, zero_sized: false];"
STORE = "libfunc save = store_temp<felt252>;"


def generated(kind, size):
    """One live felt, no branches and bounded-width environments.

    Separate growing declaration tables from growing row counts. The chain
    places callers before callees to exercise AP propagation in that order.
    """
    lines = [TYPE, STORE]
    if kind == "frames":
        # Each function has its own local frame. Increasing the number of
        # functions must not require a scan of all locals per function.
        lines.insert(1, "type Slot = Uninitialized<felt252> "
                       "[storable: false, drop: true, dup: false, zero_sized: false];")
        lines += ["libfunc alloc = alloc_local<felt252>;", "libfunc finalize = finalize_locals;",
                  "libfunc bind = store_local<felt252>;"]
        names = ["demo::main"] + [f"demo::f{i}" for i in range(1, size)]
        for i in range(size):
            lines += [f"Start{i}:", "alloc() -> (a);", "alloc() -> (b);", "finalize() -> ();",
                      "bind(a, x) -> (u);", "bind(b, u) -> (v);", "save(v) -> (x);", "return(x);"]
        lines += [f"{f}@Start{i}(x: felt252) -> (felt252);" for i, f in enumerate(names)]
    elif kind == "call_chain":
        names = ["demo::main"] + [f"demo::f{i}" for i in range(1, size + 1)]
        lines += [f"libfunc call{i} = function_call<user@{f}>;" for i, f in enumerate(names[1:])]
        for i in range(size + 1):
            lines += [f"Start{i}:", "save(x) -> (x);"]
            if i < size:
                lines.append(f"call{i}(x) -> (x);")
            lines.append("return(x);")
        lines += [f"{f}@Start{i}(x: felt252) -> (felt252);" for i, f in enumerate(names)]
    else:
        fixed = kind == "fixed"
        lines += [f"libfunc add{i} = felt252_add_const<{i+1}>;" for i in range(1 if fixed else size)]
        lines.append("Start:")
        for i in range(size):
            lines += [f"add{0 if fixed else i}(x) -> (x);", "save(x) -> (x);"]
        lines += ["return(x);", "demo::main@Start(x: felt252) -> (felt252);"]
    return "\n".join(lines) + "\n"


def artifacts(oracle, version, root, series, size, pinned_path=None):
    root.mkdir(parents=True)
    original = pinned_path or root
    inputs = {"sierra": original / "program.sierra.json", "casm": original / "program.casm.json",
              "certificate": root / "cert.json"}
    if pinned_path is None:
        raw = root / "program.sierra"
        raw.write_text(generated(series, size))
        execute(oracle, "assemble", raw, "-o", inputs["sierra"])
        execute(oracle, "casm", inputs["sierra"], "-o", inputs["casm"])
    execute(oracle, "cert", inputs["sierra"], "--claims", "registry", "-o", inputs["certificate"])
    sierra = read(inputs["sierra"])
    cert = read(inputs["certificate"])
    require(cert["scope"] == "complete" and cert["upstream"] == "cairo-lang-" + version
            and len(cert["statements"]) == len(sierra["statements"]),
            f"{root.name}: expected complete certificate for profile {version}")
    sizes = {k: p.stat().st_size for k, p in inputs.items()}
    info = {"name": root.name, "series": series, "parameter": size,
            "statements": len(sierra["statements"]), "functions": len(sierra["funcs"]),
            "declarations": len(sierra["libfunc_declarations"]), "input_bytes": sizes,
            "program_bytes": sizes["sierra"] + sizes["casm"],
            "program_and_certificate_bytes": sum(sizes.values())}
    return inputs, info


def select(options, work, version):
    """Choose maxima by independent size definitions before timing anything."""
    rows = []
    maxima = {}
    corpus = []
    if not options.skip_corpus:
        for case in pinned(version):
            inputs, info = artifacts(options.oracle, version, work / case.name, "corpus", None, case)
            corpus.append((inputs, info))
        require(corpus, "empty pinned corpus")
        for label, key in [
            ("statements", lambda d: d["statements"]),
            ("sierra_bytes", lambda d: d["input_bytes"]["sierra"]),
            ("program_bytes", lambda d: d["program_bytes"]),
            ("certificate_bytes", lambda d: d["input_bytes"]["certificate"]),
            ("combined_bytes", lambda d: d["program_and_certificate_bytes"]),
        ]:
            largest = max(key(d) for _, d in corpus)
            maxima[label] = {"size": largest, "cases": [d["name"] for _, d in corpus if key(d) == largest]}
        chosen = {name for metric in maxima.values() for name in metric["cases"]}
        rows.extend(row for row in corpus if row[1]["name"] in chosen)
    for kind in SERIES:
        base = 8 if kind in {"call_chain", "frames"} else 32
        for level in range(3 if options.quick else 5):
            n = base * 2**level
            rows.append(artifacts(options.oracle, version, work / f"{kind}_{n}", kind, n))
    for inputs, info in rows:
        for key, cmd in [("meta", "gas-meta"), ("costs", "gas-costs")]:
            path = inputs["certificate"].with_name(key + ".json")
            execute(options.oracle, cmd, inputs["sierra"], "-o", path)
            inputs[key] = path
            info["input_bytes"][key] = path.stat().st_size
        info["all_bytes"] = sum(info["input_bytes"].values())
    return rows, maxima, len(corpus)


def alarm(_signum, _frame):
    raise TimeoutError("hc-check exceeded the 120 second sample limit")


def timed(command):
    """One process, one wait4 result. Never take a delta of process-family peaks."""
    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
        prev = signal.signal(signal.SIGALRM, alarm)
        try:
            start = monotonic_ns()
            with subprocess.Popen(command, cwd=REPO, stdout=stdout, stderr=stderr) as proc:
                signal.alarm(120)
                try:
                    pid, status, stats = os.wait4(proc.pid, 0)
                    elapsed = monotonic_ns() - start
                    proc.returncode = os.waitstatus_to_exitcode(status)
                except BaseException:
                    proc.kill()
                    raise
                finally:
                    signal.alarm(0)
        finally:
            signal.signal(signal.SIGALRM, prev)
        stdout.seek(0)
        stderr.seek(0)
        err = stderr.read()
        require(pid == proc.pid and proc.returncode == 0 and not err,
                f"{command}: checker exit {proc.returncode} stderr {err[:500]!r}")
        usage = {"wall_ns": elapsed, "cpu_ns": round((stats.ru_utime + stats.ru_stime)*1e9),
                 "peak_rss_bytes": stats.ru_maxrss * (1 if sys.platform == "darwin" else 1024)}
        require(all(v > 0 for v in usage.values()), f"missing process accounting {usage}")
        return json.load(stdout), usage


def record(checker, inputs, info, warmup):
    command = [checker, "sierra-casm-complete", inputs["sierra"], inputs["casm"],
               inputs["certificate"], "--meta", inputs["meta"], "--costs", inputs["costs"], "--json"]
    receipt, usage = timed(command)
    if warmup:
        expected = {"format": "hc-check/sierra-casm/v1", "mode": "metered", "kernel": True,
                    "scope": "complete", "proof_scopes": receipt["proof_scopes"],
                    **{k + "_sha256": sha256_file(p) for k, p in inputs.items()}}
        require(receipt == expected and receipt["kernel"] is True, f"{info['name']}: invalid receipt")
        info.update(receipt=receipt, cli=[], phases_ns=[], warmup_cli=usage)
    else:
        require(receipt == info["receipt"], f"{info['name']}: receipt changed across runs")
        info["cli"].append(usage)


def phases(ordered, work):
    """One interpreter launch, with inputs and checks reconstructed on every pass."""
    batch = work / "timing.json"
    batch.write_text(json.dumps([{"name": d["name"], **{k: str(v) for k, v in paths.items()}}
                                 for paths, d, _ in ordered]))
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", PHASES, batch],
                            cwd=REPO / "checker", capture_output=True, timeout=600, text=True)
    require(result.returncode == 0 and not result.stderr,
            f"phase probe failed: {result.stderr[:1200]} {result.stdout[-1200:]}")
    for line, (paths, info, warmup) in zip(result.stdout.splitlines(), ordered, strict=True):
        row = json.loads(line)
        require(row["name"] == info["name"] and row["statements"] == info["statements"]
                and row["certified"] + row["glue"] == row["statements"]
                and row["proof_scopes"] == info["receipt"]["proof_scopes"]
                and all(type(v) is int and v > 0 for v in row["phases_ns"].values()),
                f"phase evidence mismatch {row}")
        if warmup:
            info.update(warmup_phases_ns=row["phases_ns"], call_free=row["call_free"])
        else:
            require(row["call_free"] == info["call_free"], "phase domain changed")
            info["phases_ns"].append(row["phases_ns"])
            if len(info["phases_ns"]) == len(info["cli"]):
                require(all(info["receipt"][k + "_sha256"] == sha256_file(p) for k, p in paths.items()),
                        f"{info['name']}: timing input changed")


def medians(samples):
    return {k: median(row[k] for row in samples) for k in samples[0]}


def trend(xs, ys):
    """Descriptive log-log slope and per-byte growth over the sampled range."""
    require(len(xs) >= 3 and all(a < b for a, b in zip(xs, xs[1:])), "expected growing inputs")
    xlog = [math.log(x) for x in xs]
    mean = sum(xlog) / len(xs)
    # Center only x. Its deviations sum to zero.
    slope = (sum((x - mean)*math.log(y) for x, y in zip(xlog, ys, strict=True))
             / sum((x - mean)**2 for x in xlog))
    per_byte = [y/x for x, y in zip(xs, ys, strict=True)]
    growth = per_byte[-1] / per_byte[0]
    return {"log_log_slope": slope, "last_first_per_byte": growth, "per_byte": per_byte,
            "above_review_threshold": slope > POWER_LIMIT or growth > GROWTH_LIMIT}


def summarize(samples):
    series = defaultdict(list)
    for info in samples:
        info["cli_medians"] = medians(info["cli"])
        info["phase_medians_ns"] = medians(info["phases_ns"])
        if info["series"] in SERIES:
            series[info["series"]].append(info)
        else:
            print(f"{info['name']} {info['statements']} statements, "
                  f"{info['program_and_certificate_bytes']} bytes, "
                  f"{info['cli_medians']['wall_ns']/1e6:.3f} ms, "
                  f"{max(x['peak_rss_bytes'] for x in info['cli'])} peak RSS bytes")
    totals = {}
    for kind, points in series.items():
        xs = [p["program_and_certificate_bytes"] for p in points]
        metrics = {}
        for group in ("cli_medians", "phase_medians_ns"):
            for metric in points[0][group]:
                metrics[metric] = trend(xs, [p[group][metric] for p in points])
        flags = [k for k, data in metrics.items() if data["above_review_threshold"]]
        print(f"{kind} glue slope {metrics['glue']['log_log_slope']:.3f}, "
              f"per-byte growth {metrics['glue']['last_first_per_byte']:.3f}x, "
              f"above review threshold {flags}")
        totals[kind] = {"trends": metrics, "flagged": flags}
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=lambda p: Path(p).resolve())
    parser.add_argument("checker", type=lambda p: Path(p).resolve())
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--runs", type=int, help="odd measured runs, default 3 or 1 with --quick")
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--skip-corpus", action="store_true")
    parser.add_argument("--require-linear", action="store_true")
    options = parser.parse_args()
    require(sys.platform in ("darwin", "linux") and hasattr(os, "wait4"), "requires Linux or macOS wait4")
    runs = (1 if options.quick else 3) if options.runs is None else options.runs
    require(1 <= runs <= 15 and runs % 2, "runs must be odd and between 1 and 15")
    partial = options.quick or options.skip_corpus or runs < 3
    require(not options.require_linear or not partial, "strict timing requires a full measurement")
    version = execute(options.oracle, "version").strip().removeprefix("cairo-lang ")
    require(version in (UPSTREAM_VERSION, LEGACY_VERSION), f"unexpected oracle version {version}")
    with tempfile.TemporaryDirectory(prefix="hc-scale-") as tmp:
        work = Path(tmp)
        rows, maxima, count = select(options, work, version)
        print(f"selected {len(rows)} cases using {count} pinned certificates", flush=True)
        ordered = [(inputs, info, i == 0) for i in range(runs+1)
                   for inputs, info in (reversed(rows) if i % 2 else rows)]
        for inputs, info, warmup in ordered:
            record(options.checker, inputs, info, warmup)
        phases(ordered, work)
    samples = [info for _, info in rows]
    summary = summarize(samples)
    report = {
        "format": "hc-checker-scale/v1", "upstream": version, "diagnostic_subset": partial,
        "timestamp": datetime.now(timezone.utc).isoformat(), "os": platform.system(),
        "kernel": platform.release(), "machine": platform.machine(),
        "lean": (REPO / "checker/lean-toolchain").read_text().strip(),
        "checker_sha256": sha256_file(options.checker), "oracle_sha256": sha256_file(options.oracle),
        "phase_probe_sha256": sha256_file(PHASES), "harness_sha256": sha256_file(Path(__file__)),
        "size_axis": "Sierra, CASM and certificate file bytes, excluding verifier metadata and costs",
        "process": "hc-check sierra-casm-complete --meta --costs --json, fresh process, wait4",
        "phases": "Lean --run, independent invocations of the library functions, no receipt authority",
        "warmup": 1, "measured": runs, "order": "alternating forwards and backwards",
        "glue_controls": "slots, body membership and dependency propagation checked before timing",
        "corpus_candidates": count, "largest": maxima, "series": summary, "samples": samples,
        "review_thresholds": {"log_log_slope": POWER_LIMIT, "last_first_per_byte": GROWTH_LIMIT},
        "scope": "Empirical evidence on these families. No universal asymptotic or memory guarantee.",
    }
    options.report.parent.mkdir(parents=True, exist_ok=True)
    options.report.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    if options.require_linear:
        require(not any("glue" in s["flagged"] for s in summary.values()),
                "REQ-PERF-5: a measured glue series exceeds the review threshold")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
