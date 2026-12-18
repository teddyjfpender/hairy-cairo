"""Require complete matching Sierra lowerings and exercise publication failures.

Usage: python3 -I tools/check_strict.py ORACLE HC HC_HS HC_CHECK
The wallet gate also calls check_driver on each pinned Sierra program.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
from hashlib import sha256

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_sierra import CORPUS, ROOT, casm, run  # noqa: E402


def environment(hs: Path, checker: Path, scratch: Path) -> dict[str, str]:
    return dict(os.environ, HC_HS=str(hs.resolve()), HC_CHECK=str(checker.resolve()),
                HC_ORACLE="/unavailable/hc-oracle", TMPDIR=str(scratch.resolve()))


def check_driver(rust: Path, hs: Path, checker: Path, work: Path, sierra: Path,
                 reference: Path, cert: Path, meta: Path, costs: Path, complete: bool) -> None:
    output, proof, gas, receipt = [work / f"strict.{x}" for x in ("casm", "cert", "gas", "json")]
    args = [rust, "compile", sierra, "-o", output, "--cert-v1", proof, "--gas-meta", gas,
            "--require-complete", "--costs", costs, "--receipt", receipt]
    result = subprocess.run(args, env=environment(hs, checker, work), capture_output=True, timeout=120)
    if result.stdout or list(work.glob(".hc-*")):
        raise ValueError(f"unexpected output or leaked working files for {sierra}")
    if not complete:
        if (result.returncode != 1 or b"OBL-COMPLETE" not in result.stderr
                or any(p.exists() for p in (output, proof, gas, receipt))):
            raise ValueError(f"strict driver failed to withhold partial output for {sierra}")
        data = json.loads(sierra.read_bytes())
        statements = json.loads(cert.read_bytes())["statements"]
        missing = [i for i, row in enumerate(statements) if row["impl"] == "uncertified"]
        kinds = {row["id"]["id"]: row["long_id"]["generic_id"] for row in data["libfunc_declarations"]}
        expected = [f"({len(missing)}/{len(statements)})"]
        for i in missing[:8]:
            ident = data["statements"][i]["Invocation"]["libfunc_id"]["id"]
            expected.append(f"#{i} {kinds[ident]}")
        if any(s.encode() not in result.stderr for s in expected):
            raise ValueError(f"{sierra}: incomplete or incorrect proof-gap diagnostic: {result.stderr!r}")
        return
    if result.returncode:
        raise ValueError(f"{sierra}: strict lowering refused: {result.stderr!r}")
    if (casm(output) != casm(reference) or proof.read_bytes() != cert.read_bytes()
            or gas.read_bytes() != meta.read_bytes()):
        raise ValueError(f"{sierra}: checked and pinned producers disagree")
    report = json.loads(receipt.read_bytes())
    if (report["mode"], report["scope"], report["kernel"]) != ("metered", "complete", True):
        raise ValueError(f"{sierra}: wrong receipt policy")
    for key, path in [("sierra", sierra), ("casm", output), ("certificate", proof),
                      ("meta", gas), ("costs", costs)]:
        if report[f"{key}_sha256"] != sha256(path.read_bytes()).hexdigest():
            raise ValueError(f"{sierra}: receipt does not bind {key}")


def stand_in(args: list[str]) -> None:
    """A deliberately incorrect test double for a checker or a second backend."""
    mode = os.environ["HC_TEST_MODE"]
    if args[0] == "sierra-casm-complete":
        if mode == "quiet":
            return
        if mode == "wrong-stage":
            print(f"{args[3]}: accepted: sierra-casm v1 (complete), check_sound applies")
            return
        if mode == "stale":
            print(Path(os.environ["HC_TEST_RECEIPT"]).read_text(), end="")
            return
        report = json.loads(run(os.environ["HC_TEST_CHECKER"], *args))
        report[mode] = {"mode": "unmetered", "scope": "partial", "kernel": False}.get(mode, "0" * 64)
        print(json.dumps(report, separators=(",", ":"), sort_keys=True))
        return
    run(os.environ["HC_TEST_HS"], *args)
    flag = {"gas": "--gas-meta", "cert": "--cert-v1", "ir": "--o2-ir"}.get(mode, "-o")
    target = Path(args[args.index(flag) + 1])
    data = json.loads(target.read_bytes())
    if mode == "casm":
        data["bytecode"][0] = "0"
    elif mode == "ir":
        data["gas"] = False
    else:
        data["extra"] = 1
    target.write_text(json.dumps(data))


def test_double(tmp: Path) -> Path:
    program = tmp / "stand-in"
    program.write_text("#!/bin/sh\nexec " + shlex.join([sys.executable, "-I", str(Path(__file__).resolve()),
                                                         "--stand-in"]) + ' "$@"\n')
    program.chmod(0o700)
    return program


def exercise(oracle: Path, rust: Path, hs: Path, checker: Path, tmp: Path) -> None:
    env = environment(hs, checker, tmp)
    sierra = CORPUS / "loop_sum/program.sierra.json"
    src = sierra.with_name("program.cairo")
    costs, out, cert, meta, ir, receipt, native = [tmp / key for key in
        ("costs", "out", "cert", "gas", "ir", "receipt", "native")]
    run(oracle, "gas-costs", sierra, "-o", costs)
    policy = ["--require-complete", "--costs", costs]
    extra = ["--receipt", receipt, "--cert-v1", cert, "--gas-meta", meta, "--o2-ir", ir]
    command = [rust, "compile-sierra", sierra, "-o", out]
    full = command + policy + extra
    subprocess.run(full, env=env, check=True, capture_output=True)
    replay = run(checker, "sierra-casm-complete", sierra, out, cert,
                 "--meta", meta, "--costs", costs, "--json")
    if replay != receipt.read_bytes():
        raise ValueError("receipt changed on independent replay")
    wrong = tmp / "wrong"
    wrong.write_bytes(sierra.read_bytes() + b"\n")
    fresh = tmp / "should not exist"
    linked = tmp / "costs-link"
    linked.symlink_to(costs)
    hard = tmp / "costs-hard"
    os.link(costs, hard)
    program = test_double(tmp)
    env.update(HC_TEST_RECEIPT=str(receipt), HC_TEST_CHECKER=str(checker.resolve()),
               HC_TEST_HS=str(hs.resolve()))
    checks = 0

    def refuse(cmd, reason, **overrides):
        nonlocal checks
        before = {p: p.read_bytes() for p in tmp.iterdir() if p.is_file()}
        result = subprocess.run(cmd, env=dict(env, **overrides), timeout=60, capture_output=True)
        if result.returncode not in (1, 2) or reason.encode() not in result.stderr or result.stdout:
            raise ValueError(f"expected clean refusal for {reason!r}: {result}")
        if set(tmp.iterdir()) != set(before) or any(k.read_bytes() != v for k, v in before.items()):
            raise ValueError(f"failure modified artifacts for {reason}")
        checks += 1

    for args, reason in [
        (["--require-complete"], "--costs"), (["--receipt", fresh], "--require-complete"),
        (policy + ["--no-gas"], "--no-gas"), (policy + ["--claims", "baseline"], "registry"),
        (policy + ["--receipt", out], "overlapping"),
        (policy + ["--receipt", linked], "overlapping"),
        (policy + ["--receipt", hard], "overlapping"),
        (policy + ["--receipt", tmp / "absent/output"], "output"),
    ]:
        refuse(command + args, reason)
    refuse([rust, "compile", wrong, "-o", fresh, *policy], "OBL-META-SOLVE")
    refuse([rust, "compile", sierra.with_name("program.sierra"), "-o", fresh, *policy],
           "versioned Sierra JSON")
    refuse([rust, "compile-cairo", src, "-o", "-", *policy], "require --casm")
    refuse(full, "cannot run hc-check", HC_CHECK=str(tmp / "missing-checker"))
    refuse(full, "cannot run independent hc-hs", HC_HS=str(tmp / "missing-hs"))
    for mode in ["quiet", "wrong-stage", "scope", "kernel", "mode", "sierra_sha256", "casm_sha256",
                 "certificate_sha256", "meta_sha256", "costs_sha256", "proof_scopes"]:
        refuse(full, "receipt" if mode != "proof_scopes" else "proof scopes",
               HC_CHECK=str(program), HC_TEST_MODE=mode)
    for mode, reason in [("casm", "CASM differs"), ("cert", "certificate differs"),
                         ("gas", "gas metadata differs"), ("ir", "structured CASM differs")]:
        refuse(full, reason, HC_HS=str(program), HC_TEST_MODE=mode)
    for name, scope in [("pedersen_hash", "external_air"), ("sn_storage", "external_system")]:
        example = CORPUS / name / "program.sierra.json"
        table = tmp / f"{name}.costs"
        run(oracle, "gas-costs", example, "-o", table)
        refuse([rust, "compile", example, "-o", fresh, "--require-complete",
                "--costs", table, "--reject-external"], scope)
    # The same costs JSON with a different encoding is valid, but needs a different receipt.
    costs.write_bytes(costs.read_bytes() + b"\n")
    refuse(full, "receipt", HC_CHECK=str(program), HC_TEST_MODE="stale")

    action = [rust, "compile-cairo", src, "-o", native]
    subprocess.run(action, env=env, check=True)
    run(oracle, "gas-costs", native, "-o", costs)
    combined = [*action, "--casm", out, *policy, *extra, "--reject-external"]
    subprocess.run(combined, env=env, check=True, capture_output=True)
    if receipt.read_bytes() != run(checker, "sierra-casm-complete", native, out, cert,
                                   "--meta", meta, "--costs", costs, "--json"):
        raise ValueError("native metered replay differs")
    # A failed stdout build must withhold Sierra too.
    refuse([*combined[:4], "-", *combined[5:]], "receipt", HC_CHECK=str(program), HC_TEST_MODE="quiet")
    source = ROOT / "bench/o1/workloads/felt_loop.cairo"
    for front in ["native", "upstream", "compare"]:
        subprocess.run([rust, "compile-cairo", source, "-o", native, "--frontend", front,
                        "--casm", out, "--no-gas", "--cert-v1", cert, "--require-complete",
                        "--receipt", receipt], check=True, capture_output=True,
                       env=dict(env, HC_ORACLE=str(oracle.resolve())))
        replay = run(checker, "sierra-casm-complete", native, out, cert, "--no-gas", "--json")
        if (receipt.read_bytes() != replay or json.loads(replay)["mode"] != "unmetered"
                or b"costs_sha256" in replay or b"meta_sha256" in replay):
            raise ValueError(f"{front}: unmetered receipt differs")
    print(f"strict driver: 5 exact replays, {checks} safe refusals")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--stand-in"]:
        stand_in(sys.argv[2:])
    elif len(sys.argv) == 5:
        with tempfile.TemporaryDirectory(prefix="hc checked ") as directory:
            exercise(*map(Path, sys.argv[1:]), Path(directory))
    else:
        sys.exit(__doc__)
