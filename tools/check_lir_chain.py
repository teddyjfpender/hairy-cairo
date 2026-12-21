"""Exercise exact native Lowered → Sierra → CASM publication for the Cairo 2.22.0 release.

--legacy ORACLE_219 also exercises the legacy 2.19.6 profile (make legacy-2.19.6, not the gate).
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION, LEGACY_VERSION, sha256_file  # noqa: E402
from check_strict import environment  # noqa: E402


def invoke(command, env, reason=None):
    result = subprocess.run(command, env=env, capture_output=True, timeout=90)
    msg = result.stderr.decode(errors="replace")
    if reason is None:
        ok = result.returncode == 0
    else:
        ok = result.returncode in (1, 2) and reason in msg and not result.stdout and "panicked at" not in msg
    if not ok:
        raise ValueError(f"{command[1]}: expected {reason or 'success'}, got {result.returncode}: {msg[:600]}")
    return result.stdout


def same(got, expected, label):
    if got != expected:
        raise ValueError(f"{label}: unexpected {str(got)[:240]}, expected {str(expected)[:240]}")


def stand_in(command):
    """Alter exactly one interface while forwarding every unrelated tool call."""
    kind = os.environ["HC_CASE"]
    compiler = command[0] in ("compile", "compile-cairo")
    exe = os.environ["HC_REAL_HS" if compiler else "HC_REAL_CHECK"]
    result = subprocess.run([exe, *command], stdout=subprocess.PIPE)
    if result.returncode:
        sys.exit(result.returncode)
    output = result.stdout
    if command[0] == "compile-cairo":
        if kind == "stale-sierra":
            output += b"\n"
        elif kind == "stale-lir":
            path = Path(command[command.index("--lir") + 1])
            path.write_bytes(path.read_bytes() + b"\n")
        elif kind in ("profile", "metering", "rebound-edge"):
            cert = Path(command[command.index("--lir-cert") + 1])
            data = json.loads(cert.read_bytes())
            if kind == "profile":
                data["upstream"] = "cairo-lang-OTHER"
            elif kind == "metering":
                data["metered"] = not data["metered"]
            else:
                data["functions"][0]["blocks"][0]["stop"] += 1
            cert.write_text(json.dumps(data))
    if command[0] == "lir-sierra":
        if kind == "duplicate":
            output = output.replace(b"{", b'{"metered":false,', 1)
        elif kind == "failed-checker":
            sys.exit(1)
        else:
            verdict = json.loads(output)
            verdict[kind] = "substituted"
            output = (json.dumps(verdict, sort_keys=True, separators=(",", ":")) + "\n").encode()
    sys.stdout.buffer.write(output)


def exercise(args, oracle, target, gas, tmp):
    source = tmp / "add.cairo"
    source.write_text("fn main(a: felt252, b: felt252) -> felt252 { a + b }\n")
    env = environment(args.hs, args.checker, tmp)
    env.pop("HC_CORELIB", None)
    paths = {k: tmp / f"{k}.json" for k in ("sierra", "casm", "lir", "witness", "cert", "meta",
                                            "costs", "receipt", "lir-receipt")}
    flags = ["--target-cairo", target] + ([] if gas else ["--no-gas"])
    raw = [args.rust, "compile-cairo", source, "--frontend", "native", "-o", paths["sierra"],
           "--lir", paths["lir"], "--lir-cert", paths["witness"], *flags]
    same(invoke(raw, env), b"", "unexpected stdout")
    first = {k: paths[k].read_bytes() for k in ("sierra", "lir", "witness")}
    cmd = [*raw, "--casm", paths["casm"], "--cert-v1", paths["cert"], "--require-complete",
           "--receipt", paths["receipt"], "--require-lir", "--lir-receipt", paths["lir-receipt"]]
    if gas:
        invoke([oracle, "gas-costs", paths["sierra"], "-o", paths["costs"]], env)
        cmd.extend(["--costs", paths["costs"], "--gas-meta", paths["meta"]])
    same(invoke(cmd, env), b"", "checked publication")
    for name, expected in first.items():
        same(paths[name].read_bytes(), expected, f"nondeterministic {name}")
    lower = invoke([args.checker, "lir-sierra", paths["lir"], paths["sierra"], paths["witness"], "--json"], env)
    wallet = ["--meta", paths["meta"], "--costs", paths["costs"]] if gas else ["--no-gas"]
    upper = invoke([args.checker, "sierra-casm-complete", paths["sierra"], paths["casm"], paths["cert"],
                    *wallet, "--json"], env)
    same(lower, paths["lir-receipt"].read_bytes(), "Lowered receipt")
    same(upper, paths["receipt"].read_bytes(), "CASM receipt")
    for receipt in map(json.loads, (lower, upper)):
        same(receipt["sierra_sha256"], sha256_file(paths["sierra"]), "common intermediate")
    same(json.loads(lower)["upstream"], "cairo-lang-" + target, "target")
    same(json.loads(lower)["metered"], gas, "LIR gas mode")
    same(json.loads(upper)["mode"], "metered" if gas else "unmetered", "CASM gas mode")
    if json.loads(upper)["kernel"] is not True:
        raise ValueError("missing kernel verdict")
    fake = tmp / "fixture"
    fake.write_text("#!/bin/sh\nexec " + shlex.join([sys.executable, "-I", str(Path(__file__).resolve()),
                                                       "--stand-in"]) + ' "$@"\n')
    fake.chmod(0o700)
    env.update(HC_REAL_CHECK=str(args.checker.resolve()), HC_REAL_HS=str(args.hs.resolve()))
    def snapshot():
        return {p.name: sha256_file(p) if p.is_file() else None for p in tmp.iterdir()}

    before = snapshot()
    cases = [
        ("stale-lir", "Lowered witness does not match"), ("stale-sierra", "Lowered witness does not match"),
        ("profile", "Lowered target"), ("metering", "Lowered target"),
        ("rebound-edge", "hc-check rejected Lowered"), ("failed-checker", "hc-check rejected Lowered"),
        *[(field, "Lowered receipt does not match") for field in (
            "duplicate", "sierra_sha256", "lir_sha256", "certificate_sha256", "functions",
            "blocks", "statements", "format", "upstream", "metered", "fragment", "theorem", "composition")],
    ]
    for case, reason in cases:
        frontend = case in {"stale-lir", "stale-sierra", "profile", "metering", "rebound-edge"}
        altered = dict(env, HC_CASE=case)
        altered["HC_HS" if frontend else "HC_CHECK"] = str(fake)
        # A byte substitution in Sierra must also invalidate the verifier's
        # budget input. Test the LIR digest independently without metering.
        if case == "stale-sierra" and gas:
            reason = "OBL-META-SOLVE: the gas cost table is for the Sierra file"
        invoke(cmd, altered, reason)
        same(snapshot(), before, f"{case} changed existing outputs")
    for option in ("--lir", "--lir-cert", "--lir-receipt", "--cert-v1", "--receipt"):
        idx = cmd.index(option)
        invoke(cmd[:idx] + cmd[idx+2:], env, option)
        same(snapshot(), before, f"missing {option} affected earlier build")
    foreign = list(cmd)
    foreign[foreign.index("native")] = "upstream"
    invoke(foreign, env, "native Lowered evidence unavailable")
    alias = list(cmd)
    alias[alias.index("--lir") + 1] = source
    invoke(alias, env, "overlapping")
    same(snapshot(), before, "invalid source policy affected earlier build")
    return {"target": target, "metered": gas, "source_sha256": sha256(source.read_bytes()).hexdigest(),
            "lowered": json.loads(lower), "casm": json.loads(upper), "refusals": len(cases) + 7}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ("oracle", "rust", "hs", "checker"):
        parser.add_argument(k, type=Path)
    parser.add_argument("--legacy", type=Path, help="also exercise the legacy 2.19.6 oracle (not a release check)")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    rows = []
    targets = [(UPSTREAM_VERSION, args.oracle)]
    if args.legacy:
        targets.insert(0, (LEGACY_VERSION, args.legacy))
    for target, oracle in targets:
        for gas in (False, True):
            with tempfile.TemporaryDirectory(prefix="hc lir chain ") as tmp:
                rows.append(exercise(args, oracle, target, gas, Path(tmp)))
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps({"format": "hc-conform/lir-chain/v1", "cases": rows},
                                          indent=2, sort_keys=True) + "\n")
    print(f"{len(rows)} joined Lowered and CASM receipt pairs, {sum(r['refusals'] for r in rows)} clean refusals")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--stand-in"]:
        stand_in(sys.argv[2:])
    else:
        main()
