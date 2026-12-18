"""Recheck a local proof run against its results, executable and official Rust verifier."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import statistics
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from public_input import check_public  # noqa: E402
from search import digest, select  # noqa: E402


def require(value, message):
    if not value:
        raise ValueError(message)


def replay(root, verifier, data):
    verifier = verifier.resolve()
    require(digest(verifier) == data["proving"]["oracle"], "different verifier")
    require(data["objective"] == "prove_ns", "no proof comparison")
    count = 0
    with TemporaryDirectory(prefix="hc-proof-") as tmp:
        for row in data["candidates"]:
            stage = row["stage"]
            require(stage.isidentifier(), "invalid stage name")
            require(digest(root / stage / "output.ir.json") == row["ir_sha256"], "IR changed")
            require(digest(root / stage / "base.sierra.json") == row["base_sha256"], "Sierra changed")
            for sample in row["samples"]:
                tag = f"{stage}-{int(sample['input'])}"
                exe = (root / f"{tag}.executable.json").read_bytes()
                require(sha256(exe).hexdigest() == sample["executable_sha256"], "executable changed")
                trials = sample["proofs"]
                require(len(trials) == data["proving"]["trials"], "missing trials")
                for i, t in enumerate(trials, start=1):
                    path = root / f"{tag}-trial-{i}/trial-1.proof.json"
                    raw = path.read_bytes()
                    require(sha256(raw).hexdigest() == t["proof_sha256"] and len(raw) == t["proof_bytes"],
                            "proof changed")
                    check_public(json.loads(raw), json.loads(exe), sample["value"])
                    result = Path(tmp) / f"{count}.json"
                    subprocess.run([verifier, "verify", "--proof", path, "--channel", "blake2s",
                                    "--proof-format", "json", "--result", result],
                                   check=True, timeout=120, stdout=subprocess.DEVNULL)
                    verdict = json.loads(result.read_bytes())
                    require(verdict["verified"] is True and verdict["proof_sha256"] == t["proof_sha256"],
                            "independent proof rejection")
                    count += 1
                require(statistics.median(t["prove_ns"] for t in trials) == sample["prove_ns"],
                        "median differs from recorded times")
    require(select(data["candidates"], "prove_ns")["stage"] == data["winner"], "selection changed")
    print(f"Rechecked {count} official proofs and public statements for {len(data['candidates'])} builds.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("--verifier", type=Path, required=True)
    parser.add_argument("--results", type=Path, help="independently saved results.json")
    args = parser.parse_args()
    replay(args.run, args.verifier, json.loads((args.results or args.run / "results.json").read_bytes()))
