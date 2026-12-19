"""Review an inert submission of closed native bundles under a fixed policy.

Run in a verifier-owned checkout and give the producer a separate submission
directory. Every process and workload is selected here by the reviewer. Only
the seven JSON inputs for each program cross the submission boundary.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import check_trusted_base  # noqa: E402
import ocaml_execution  # noqa: E402

VERSION = "2.22.0"
WORKLOADS = ("builtin", "declared", "runtime")
FILES = ("program.sierra.json", "program.casm.json", "program.cert.json", "execution.json",
         "program.lir.json", "program.lir-cert.json", "source-receipt.json")
HC = ROOT / "rs/target/release/hc"
CHECK = ROOT / "checker/.lake/build/bin/hc-check"
ORACLE = ROOT / "rs/target/release/hc-oracle"
PROBES = ROOT / "conformance/probes/equality"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def tools_env():
    env = {k: v for k, v in os.environ.items() if not k.startswith("HC_")}
    hs = subprocess.check_output(["cabal", "list-bin", "--offline", "hc-hs"],
                                 text=True, cwd=ROOT / "hs", env=env).strip()
    env.update(HC_HS=hs, HC_ORACLE=str(ORACLE), HC_CHECK=str(CHECK))
    return env


def check_dir(path, names):
    require(not path.is_symlink() and path.is_dir(), "expected an ordinary submission directory")
    require({p.name for p in path.iterdir()} == set(names), f"unexpected submission contents at {path}")


def snapshot(source, dest):
    """Freeze an exact allowlist. A submitted receipt is checked again from its inputs."""
    check_dir(source, WORKLOADS)
    hashes = {}
    for case in WORKLOADS:
        check_dir(source / case, FILES)
        (dest / case).mkdir(parents=True)
        for name in FILES:
            item = source / case / name
            require(not item.is_symlink() and item.is_file(), f"{case}: expected file {name}")
            require(0 < item.stat().st_size <= 4_194_304, f"{case}: invalid size for {name}")
            blob = item.read_bytes()
            (dest / case / name).write_bytes(blob)
            hashes[f"{case}/{name}"] = sha256(blob).hexdigest()
    return hashes


def run(env, *command, log):
    proc = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True, timeout=120)
    entry = {"command": command[1], "exit": proc.returncode}
    log.append(entry)
    if command[1] == "source-compare" and proc.stdout:
        entry["comparison"] = json.loads(proc.stdout)
        require(entry["comparison"]["accepted"] is True and proc.returncode == 0,
                f"source-compare rejected: {entry['comparison']['reason']}")
    if proc.returncode:
        entry["error"] = (proc.stderr or proc.stdout).strip()[:900]
        raise ValueError(f"{command[1]} rejected: {entry['error']}")
    require(command[1] != "source-compare" or "comparison" in entry, "missing comparison verdict")


def prove(env, work, records):
    """Replay every candidate, the baseline and the upstream translation before measurement."""
    for case in WORKLOADS:
        source = PROBES / (case + ".cairo")
        proposed = work / "submission" / case
        record = records[case] = {"source_sha256": file_hash(source), "checks": [], "receipts": {}}
        locked = dict(env, HC_HS="/nonexistent/hc-hs", HC_ORACLE="/nonexistent/hc-oracle")
        run(locked, HC, "verify-closed", proposed, "--against", source, "--target-cairo", VERSION,
            log=record["checks"])
        record["receipts"]["candidate"] = file_hash(proposed / FILES[-1])
        answers = {}
        for pipeline in ("native", "upstream"):
            path = work / pipeline / case
            path.parent.mkdir(exist_ok=True)
            run(env, HC, "compile-closed", source, "--target-cairo", VERSION,
                "--pipeline", pipeline, "-o", path, log=record["checks"])
            record["receipts"][pipeline] = file_hash(path / FILES[-1])
            answers[pipeline] = json.loads((path / FILES[-1]).read_bytes())["result"]
        answers["candidate"] = json.loads((proposed / FILES[-1]).read_bytes())["result"]
        require(answers["upstream"] == answers["native"] == answers["candidate"],
                f"{case}: strict semantic agreement failed")
        record["result"] = answers["candidate"]


def measure(vm, env, work, records):
    """Count physical VM steps including RET and relocated memory, with no uncalibrated weights."""
    rows = {}
    for case in WORKLOADS:
        count = len(records[case]["result"])
        observed = records[case]["observations"] = {}
        observations = []
        rows[case] = {}
        for pipeline in ("submission", "native", "upstream"):
            folder = work / pipeline / case
            image = ocaml_execution.execute(vm, (folder / FILES[1]).read_bytes())
            require(image.witness == json.loads((folder / FILES[3]).read_bytes()),
                    f"{case}: {pipeline} witness differs from the independent execution")
            run_file = work / (pipeline + ".run.json")
            observed[pipeline] = image.observation(count)
            run_file.write_text(json.dumps(observed[pipeline]), encoding="utf-8")
            observations.append(run_file)
            rows[case][pipeline] = {"steps": image.witness["steps"] + 1,
                                    "memory_cells": len(image.witness["memory"]) - 1}
        for obs in observations[:2]:
            run(env, CHECK, "source-compare", VERSION, "strict-compatible", PROBES / (case + ".cairo"),
                obs, observations[-1], log=records[case]["checks"])
    return rows


def improves(rows):
    """Match or beat each baseline on every metric, with a real gain over native."""
    gain = False
    for case in WORKLOADS:
        row = rows[case]
        for name in ("steps", "memory_cells"):
            value = row["submission"][name]
            if value > min(row["native"][name], row["upstream"][name]):
                return False
            gain |= value < row["native"][name]
    return gain


def verifier_identity():
    """Identify the reviewer's specifications, tests, pins and scoring code."""
    lean = check_trusted_base.measure()
    sources = [ROOT / "Makefile", ROOT / "libfuncs/index.json",
               ROOT / "spec/lakefile.toml", ROOT / "checker/lakefile.toml",
               ROOT / "docs/spec/class-binding-fixtures.json",
               ROOT / "docs/spec/mathematical-operations-coverage.json"]
    for base in (ROOT / "tools", ROOT / "conformance"):
        sources.extend(p for p in base.rglob("*") if p.is_file()
                       and "__pycache__" not in p.parts and p.name != ".DS_Store")
    files = {p.relative_to(ROOT).as_posix(): file_hash(p) for p in sources}
    return {"lean_files": len(lean["files"]), "toolchain": lean["toolchain"],
            "lean_snapshot_sha256": sha256((json.dumps(lean, sort_keys=True, indent=2) + "\n").encode()).hexdigest(),
            "control_files": len(files),
            "controls_sha256": sha256(json.dumps(files, sort_keys=True, separators=(",", ":")).encode()).hexdigest()}


def trusted_files(vm, env):
    files = [HC, CHECK, ORACLE, ROOT / "rs/oracle-219/target/release/hc-oracle-219", Path(env["HC_HS"]), vm]
    files.extend(PROBES / (name + ".cairo") for name in WORKLOADS)
    return {f"{i}-{p.name}": file_hash(p) for i, p in enumerate(files)}


def qualify(source, vm, report):
    with tempfile.TemporaryDirectory(prefix="hc-qualification-") as tmp:
        work = Path(tmp)
        report["stage"] = "submission"
        report["submission"] = snapshot(source, work / "submission")
        report["stage"] = "trusted-tests"
        report["verifier"] = verifier_identity()
        # No caller-supplied receipt or benchmark can skip these checks.
        env = {k: v for k, v in os.environ.items() if not k.startswith(("HC_", "MAKE"))}
        env.pop("HOST_ASSURANCE_ARGS", None)
        env.pop("PUBLICATION_ARGS", None)
        tests = subprocess.run(["make", "lint-structure", "audit-axioms", "test-assurance", "assurance-coverage"],
                               cwd=ROOT, env=env, stdout=sys.stderr, check=False)
        require(tests.returncode == 0, "trusted assurance checks failed")
        require(verifier_identity() == report["verifier"], "verifier sources changed during trusted tests")
        env = tools_env()
        report["tools"] = trusted_files(vm, env)
        report["stage"] = "translation"
        records = report["workloads"] = {}
        prove(env, work, records)
        require(trusted_files(vm, env) == report["tools"] and verifier_identity() == report["verifier"],
                "a verifier input changed before independent execution")
        report["stage"] = "independent-execution"
        measured = measure(vm, env, work, records)
        require(trusted_files(vm, env) == report["tools"] and verifier_identity() == report["verifier"],
                "a verifier input changed during qualification")
        report.update(stage="complete", workloads=records, measurements=measured,
                      verdict="eligible-for-review" if improves(measured) else "no-improvement")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", type=Path)
    parser.add_argument("--ocaml", required=True, type=Path, help="reviewer's independent VM binary")
    args = parser.parse_args()
    report = {"format": "hc-qualification/closed/v1", "target": VERSION, "policy": "strict-compatible",
              "mode": "unmetered", "production": False, "scope": "closed-comparisons",
              "performance": {"non_regression": ["native", "upstream"], "strict_gain_over": "native",
                              "metrics_per_workload": ["steps", "memory_cells"]},
              "verdict": "rejected", "stage": "inputs"}
    try:
        vm = args.ocaml.resolve(strict=True)
        require(not vm.is_relative_to(args.submission.resolve()), "VM must be independently supplied")
        qualify(args.submission, vm, report)
    except (ValueError, OSError, subprocess.SubprocessError, KeyError, TypeError) as e:
        report["reason"] = str(e)
    print(json.dumps(report, sort_keys=True))
    return {"eligible-for-review": 0, "rejected": 1, "no-improvement": 3}[report["verdict"]]


if __name__ == "__main__":
    sys.exit(main())
