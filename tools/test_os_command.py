"""End-to-end regression for hc os using the pinned three-block archive."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ["hc", "runner", "pie"]:
        p.add_argument("--" + key, type=Path, required=True)
    args = p.parse_args()
    cmd = [args.hc.resolve(), "os"]
    opts = ["--repo", ROOT, "--python", sys.executable]
    archive = args.pie.resolve()
    historical = [*opts, "--historical", archive]
    execution = [*historical, "--runner", args.runner.resolve()]

    def run(action, *params):
        return json.loads(subprocess.check_output([*cmd, action, *params], cwd=ROOT))

    with tempfile.TemporaryDirectory() as tmp:
        report = Path(tmp) / "report.json"
        pin = run("inspect", *opts)
        require("archive" not in pin and "replay" not in pin, "pin promoted to a run")
        meta = run("inspect", *historical)
        require(meta["archive"]["declared_steps"] == 785807 and "replay" not in meta, "wrong fixture")
        wrong = subprocess.run([*cmd, "inspect", *opts, archive, "--report", report],
                               capture_output=True, text=True, cwd=ROOT)
        require(wrong.returncode != 0 and "differs from December" in wrong.stderr and
                not report.exists(), "wrong profile did not fail closed")
        simple = run("replay", *execution, "--check-assumptions")
        require(simple["replay"]["lean_steps"] == 0 and "records" not in simple, "overstated replay")
        verified = run("verify", *execution, "--report", report)
        require(verified == json.loads(report.read_text()), "JSON output differs from file")
        require(verified["replay"]["lean_steps"] == 785807 and verified["replay"]["calls"] == 10 and
                verified["replay"]["checks"] == 100, "incomplete execution")
        require(verified["lean_memory"]["reference_outputs_filled"] == 522, "wrong completion count")
        require(verified["lean_memory"]["additional_chain_check_default"] == 0 and
                verified["lean_memory"]["finished_call_premises"] == "open", "wrong total memory scope")
        require(verified["lean_memory"]["reference_sha256"] ==
                "3c443f038840566c3eb4de9d82e82fada0e904cc32ef9d830d3d4959009450f4", "reference table changed")
        require(all(verified["modular_batches"][k]["rows"] == 0 for k in ("add_mod", "mul_mod")),
                "empty segment promoted to an observation")
        require(verified["replay"]["rejected"]["O4"] == 80 and
                sum(verified["replay"]["rejected"].values()) == 355, "missing replay controls")
        for name in ("add_mod", "mul_mod"):
            counts = verified["modular_batches"][name]["attribution"]
            require(counts["windows"] == [] and counts["contract_coverage"] == "excluded",
                    "unexpected modular port")
        for data in [pin, meta, simple, verified]:
            require(data["deployment_correspondence"] == data["owner_review"] == "open" and
                    data["modular_contract_coverage"] == "excluded", "changed scope")
        print("Verified ten calls, 100 advances and 785807 steps with 522 proposed fills.")


if __name__ == "__main__":
    main()
