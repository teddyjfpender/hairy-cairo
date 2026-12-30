"""Check the included mainnet archive pins. Use --hc and --runner for fresh offline VM checks."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "conformance" / "starknet-host"
SAMPLES = (20216429, 20216482, 20216624, 20216734, 20216797, 20217010, 20217068, 20217359)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def fixture(n, work):
    """Inspect only a pinned ZIP. No generation or replay is inferred from this check."""
    sample = json.loads((DATA / f"os-{n}.json").read_bytes())
    archive = DATA / f"os-{n}.zip"
    expected = sample["replay"]
    if "gzip_sha256" in sample["generation"]:
        packed = archive.with_suffix(".zip.gz")
        with packed.open("rb") as stream:
            require(hashlib.file_digest(stream, "sha256").hexdigest() == sample["generation"]["gzip_sha256"],
                    "packed archive changed")
        archive = work / archive.name
        with gzip.open(packed) as stream, archive.open("xb") as output:
            output.write(stream.read())
    with archive.open("rb") as stream:
        require(hashlib.file_digest(stream, "sha256").hexdigest() == expected["sha256"], "archive changed")
    with zipfile.ZipFile(archive) as z:
        require(z.testzip() is None, "damaged PIE")
        meta = json.loads(z.read("metadata.json"))
        steps = json.loads(z.read("execution_resources.json"))["n_steps"]
    require(meta["program"]["main"] == 16090, "unexpected main")
    pin = json.loads((DATA / "os-snapshot.json").read_bytes())
    require(int(expected["program_hash"], 16) == int(pin["os"], 16), "unexpected program")
    require(steps == expected["steps"] == expected["lean_steps"] and steps > 0, "step count")
    require(expected["blocks"] == [n, n], "wrong block")
    require(expected["checks"] == 10*expected["calls"] > 0, "incomplete validation rows")
    require(sample["corpus"]["dispatch"]["calls"] == expected["calls"], "dispatch count")
    missing = sum(sum(r["missing_outputs"]) for r in sample["records"].values())
    require(missing == sample["lean_memory"]["reference_outputs_filled"] > 0, "expected sparse memory")
    if "local_completion" in sample:
        result = sample["local_completion"]
        require(result["original_complete"] is False and result["source_sha256"] == expected["sha256"]
                and result["proposed_outputs"] == missing and result["steps"] == steps and
                result["blocks"] == expected["blocks"], "completion binding")
    header = list(map(lambda word: int(word, 16), sample["output_header"]))
    require(header[:4] == [int(expected["initial_root"], 16), int(expected["final_root"], 16), n-1, n]
            and header[6] == 0 and len(header) == 10, "output boundary")
    require(header[7] == int(json.loads((DATA / "os-binding.json").read_bytes())["output"][7], 16),
            "configuration")
    return archive, sample


def verify(hc, runner, archive, sample):
    cmd = [hc.resolve(), "os", "verify", "--repo", ROOT, "--python", sys.executable, "--runner",
           runner.resolve(), "--require-pinned-program", archive]
    result = json.loads(subprocess.check_output(cmd, cwd=ROOT))
    require(result["profile"] == "december" and result["archive"]["sha256"] == sample["replay"]["sha256"],
            "wrong archive or profile")
    require(result["owner_review"] == result["deployment_correspondence"] == "open" and
            result["modular_contract_coverage"] == "excluded", "incorrect evidence scope")
    obs = result["replay"]
    require(obs.pop("starknet_rpc") is False and obs.pop("ethereum_providers") == 0, "expected offline run")
    for section in ("replay", "records", "lean_memory", "modular_batches"):
        require(result[section] == sample[section], section + " differs from checked observations")
    with tempfile.TemporaryDirectory() as tmp:
        report = Path(tmp) / "report.json"
        strict = subprocess.run([*cmd, "--require-complete", "--report", report], cwd=ROOT,
                                text=True, capture_output=True)
        require(strict.returncode and "missing output" in strict.stderr and not report.exists(),
                "strict verification did not reject sparse outputs")
    if "local_completion" in sample:
        sys.path.insert(0, str(ROOT / "tools"))
        import check_os_completion
        checked = check_os_completion.check(archive, runner)
        # Different local builds may identify different runner binaries.
        expected = dict(sample["local_completion"], runner_sha256=checked["runner_sha256"])
        require(checked == expected, "different proposed outputs or execution trace")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hc", type=Path)
    parser.add_argument("--runner", type=Path)
    args = parser.parse_args()
    if bool(args.hc) != bool(args.runner):
        parser.error("supply both --hc and --runner")
    with tempfile.TemporaryDirectory() as tmp:
        for n in SAMPLES:
            archive, sample = fixture(n, Path(tmp))
            if args.hc:
                verify(args.hc, args.runner, archive, sample)
                print(f"Verified block {n} offline and rejected its sparse memory in strict mode.", flush=True)
            else:
                print(f"Checked archive and report pins for {n}. No VM run.")


if __name__ == "__main__":
    main()
