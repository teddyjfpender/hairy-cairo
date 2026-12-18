"""Cross-check CLI selection and refusal paths using two distinct Cairo oracles."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

LEGACY, CURRENT = "2.19.6", "2.22.0"


def command(args, oracle, *cmd, rejects=False):
    env = dict(os.environ, HC_ORACLE=str(oracle), HC_HS=str(args.hs), HC_CHECK=str(args.checker))
    env.pop("HC_CORELIB", None)
    result = subprocess.run(cmd, env=env, capture_output=True, timeout=120)
    ok = result.returncode in (1, 2, 3) if rejects else result.returncode == 0
    if not ok or b"panicked at" in result.stderr:
        raise ValueError(f"unexpected exit {result.returncode} for {cmd}: "
                         f"{result.stderr.decode(errors='replace')[:400]}")


def check(args, work):
    oracles = {LEGACY: args.legacy, CURRENT: args.current}
    source = work / "program.cairo"
    source.write_text("fn main() -> felt252 { 77 }\n")
    src = work / "versioned.sierra.json"
    command(args, args.legacy, args.legacy, "compile", source, "-o", src)
    outputs = [work / path for path in ("out", "meta", "cert", "receipt")]
    out, meta, cert, receipt = outputs
    costs = {}
    for version, oracle in oracles.items():
        costs[version] = work / (version + ".json")
        command(args, oracle, oracle, "gas-costs", src, "-o", costs[version])
        if json.loads(costs[version].read_bytes())["upstream"] != "cairo-lang-" + version:
            raise ValueError("oracle version mismatch")
    for version, oracle in oracles.items():
        wrong = CURRENT if version == LEGACY else LEGACY
        flags = ["--target-cairo", version]
        verified = [args.rust, "compile-sierra", src, "-o", out, *flags,
                    "--require-complete", "--gas-meta", meta, "--cert-v1", cert, "--receipt", receipt]
        command(args, oracle, *verified, "--costs", costs[version])
        if any(json.loads(doc.read_bytes())["upstream"] != "cairo-lang-" + version for doc in (meta, cert)):
            raise ValueError("compiler ignored version for a program without extensions")
        if json.loads(receipt.read_bytes())["kernel"] is not True:
            raise ValueError("missing kernel verdict")
        for exe in (args.rust, args.hs):
            command(args, oracle, exe, "compile-cairo", source, "-o", out, *flags, "--frontend", "upstream")
            command(args, oracle, exe, "compile-cairo", source, "-o", out, *flags, "--frontend", "native")
        before = [doc.read_bytes() for doc in outputs]
        command(args, oracle, *verified, "--costs", costs[wrong], rejects=True)
        for exe in (args.rust, args.hs):
            command(args, oracles[wrong], exe, "compile-cairo", source, "-o", out, *flags,
                    "--frontend", "upstream", rejects=True)
            for invalid in (["--target-cairo", "2.22"], [*flags, "--target-cairo", wrong]):
                command(args, oracle, exe, "compile", src, "-o", out, *invalid, rejects=True)
        if before != [doc.read_bytes() for doc in outputs]:
            raise ValueError("a refused invocation published output")
    print("Dual Cairo profiles passed strict verification and rejected mismatched tools, tables and flags.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("current", "legacy", "rust", "hs", "checker"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-profiles-") as folder:
        check(args, Path(folder))


if __name__ == "__main__":
    main()
