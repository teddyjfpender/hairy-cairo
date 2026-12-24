"""Cross-check CLI selection and refusal paths of the Cairo 2.22.0 release profile.

The run also refuses inputs of another release. A stand-in reports the version
2.21.0 and forwards every other command to the 2.22.0 oracle, and a 2.22.0 cost
table relabelled as 2.21.0 is presented as the foreign table.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

OTHER, CURRENT = "2.21.0", "2.22.0"


def command(args, oracle, *cmd, rejects=False):
    env = dict(os.environ, HC_ORACLE=str(oracle), HC_HS=str(args.hs), HC_CHECK=str(args.checker))
    env.pop("HC_CORELIB", None)
    result = subprocess.run(cmd, env=env, capture_output=True, timeout=120)
    ok = result.returncode in (1, 2, 3) if rejects else result.returncode == 0
    if not ok or b"panicked at" in result.stderr:
        raise ValueError(f"unexpected exit {result.returncode} for {cmd}: "
                         f"{result.stderr.decode(errors='replace')[:400]}")


def impostor(args, work):
    """An oracle with a foreign label: only its version answer differs from the 2.22.0 oracle."""
    path = work / "impostor"
    path.write_text(f"#!/bin/sh\nif [ \"$1\" = version ]; then echo 'cairo-lang {OTHER}'; exit 0; fi\n"
                    f"exec {shlex.quote(str(args.current))} \"$@\"\n")
    path.chmod(0o700)
    return path


def check(args, work):
    oracle = args.current
    source = work / "program.cairo"
    source.write_text("fn main() -> felt252 { 77 }\n")
    src = work / "versioned.sierra.json"
    command(args, oracle, oracle, "compile", source, "-o", src)
    outputs = [work / path for path in ("out", "meta", "cert", "receipt")]
    out, meta, cert, receipt = outputs
    costs, foreign = work / (CURRENT + ".json"), work / (OTHER + ".json")
    command(args, oracle, oracle, "gas-costs", src, "-o", costs)
    table = json.loads(costs.read_bytes())
    if table["upstream"] != "cairo-lang-" + CURRENT:
        raise ValueError("oracle version mismatch")
    foreign.write_text(json.dumps(dict(table, upstream="cairo-lang-" + OTHER)))
    flags = ["--target-cairo", CURRENT]
    verified = [args.rust, "compile-sierra", src, "-o", out, *flags,
                "--require-complete", "--gas-meta", meta, "--cert-v1", cert, "--receipt", receipt]
    command(args, oracle, *verified, "--costs", costs)
    if any(json.loads(doc.read_bytes())["upstream"] != "cairo-lang-" + CURRENT for doc in (meta, cert)):
        raise ValueError("compiler ignored version for a program without extensions")
    if json.loads(receipt.read_bytes())["kernel"] is not True:
        raise ValueError("missing kernel verdict")
    for exe in (args.rust, args.hs):
        command(args, oracle, exe, "compile-cairo", source, "-o", out, *flags, "--frontend", "upstream")
        command(args, oracle, exe, "compile-cairo", source, "-o", out, *flags, "--frontend", "native")
    before = [doc.read_bytes() for doc in outputs]
    command(args, oracle, *verified, "--costs", foreign, rejects=True)
    for exe in (args.rust, args.hs):
        command(args, impostor(args, work), exe, "compile-cairo", source, "-o", out, *flags,
                "--frontend", "upstream", rejects=True)
        for invalid in (["--target-cairo", "2.22"], ["--target-cairo", OTHER], [*flags, "--target-cairo", OTHER]):
            command(args, oracle, exe, "compile", src, "-o", out, *invalid, rejects=True)
    if before != [doc.read_bytes() for doc in outputs]:
        raise ValueError("a refused invocation published output")
    print(f"Cairo {CURRENT} passed strict verification and rejected mismatched tools, tables and flags "
          f"({OTHER} stand-ins).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("current", "rust", "hs", "checker"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-profiles-") as folder:
        check(args, Path(folder))


if __name__ == "__main__":
    main()
