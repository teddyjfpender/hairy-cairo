"""Join Cairo VM Lean's Blockifier and delegated-transfer tests on the same class pair.

Use a trusted, prepared SDK checkout and the original metered OpenZeppelin asset
and vault files. The SDK may execute build scripts. No result of this comparison
is a contract-class claim or a deployment certificate.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, sha256_file  # noqa: E402
from check_class_binding import decode, require, same  # noqa: E402

FORMAT = "cairo-vm-lean/verify/v1"
PROFILES = ("oz-replay", "vault-settlement")


def identities(files):
    return {name: {"sierra_class_sha256": sha256_file(files[name + "-class"]),
                   "compiled_class_sha256": sha256_file(files[name + "-casm"])}
            for name in ("asset", "vault")}


def check(profile, report, expected):
    require(profile in PROFILES and report["format"] == FORMAT and report["profile"] == profile,
            "unknown verification profile")
    require(report["status"] == "passed" and report["stage"] == "complete" and report["production"] is False,
            "expected a completed research replay")
    run = report.get("execution")
    require(isinstance(run, dict) and type(run.get("calls")) is int and run["calls"] > 0,
            "missing call evidence")
    if profile == PROFILES[0]:
        journal = run.get("journal_vm", {})
        require(run.get("application") == "ERC20Upgradeable" and type(journal.get("steps")) is int
                and journal["steps"] > 0 and type(journal.get("calls")) is int and journal["calls"] > 0,
                "missing ERC20 CPU journal")
    else:
        cpu = run.get("cpu", {})
        require(run.get("application") == "ERC4626Mock + ERC20Upgradeable" and
                type(run.get("frames")) is int and run["frames"] > run["calls"] and
                type(cpu.get("steps")) is int and cpu["steps"] > 0 and
                type(run.get("peer", {}).get("frames")) is int and run["peer"]["frames"] == run["frames"],
                "missing vault CPU or nested frame evidence")
    seen = ({"asset": report} if profile == PROFILES[0] else {"asset": report["asset"], "vault": report})
    for role, result in seen.items():
        for key, value in expected[role].items():
            same(result["identity"][key], value, f"{role} {key} changed")


def exercise(vm, files):
    expected = identities(files)
    env = dict(os.environ, HC_ROOT=str(REPO))
    env.pop("LEAN_PATH", None)
    env.pop("ELAN_TOOLCHAIN", None)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True, cwd=vm).strip()
    # A cold Blockifier build can exceed the vault profile's execution budget.
    # Build from the same trusted checkout, before either timed replay.
    build = subprocess.run([sys.executable, "-E", "-s", "-B", "tools/oracle/build.py",
                            "commitment", "contracts"], cwd=vm, env=env)
    require(build.returncode == 0, "failed to prepare the VM commitment and contracts binaries")
    same(identities(files), expected, "build changed the frozen inputs")
    cli = vm / "tools/verification/scarb-verify"
    reports = {}
    for profile, role in zip(PROFILES, ("asset", "vault"), strict=True):
        command = [cli, "--profile", profile, "--class", files[role + "-class"], "--casm", files[role + "-casm"],
                   "--hc-root", REPO, "--json"]
        if role == "vault":
            command.extend(["--asset-class", files["asset-class"], "--asset-casm", files["asset-casm"]])
        run = subprocess.run(command, cwd=vm, env=env, stdout=subprocess.PIPE)
        require(run.returncode == 0, f"{profile} failed {run.stdout[-1000:]}")
        report = decode(run.stdout)
        check(profile, report, expected)
        reports[profile] = report
        same(identities(files), expected, "replay changed the frozen inputs")
    # The native driver itself rejects changed frames and checks allowance, event order and rollback.
    subprocess.run(["lake", "build", "CairoVM.Contracts.Delegated.Signed", "CairoVM.Contracts.Delegated.Mapped",
                    "CairoVM.Contracts.Delegated.Replay", "CairoVM.Contracts.CallAdapter",
                    "CairoVM.Contracts.VaultWitness", "CairoVM.Programs.OS.Validation.Invoke.Hash",
                    "CairoVM.Contracts.Method.Atomic"], cwd=vm, env=env, check=True)
    for driver, flags in [("tests/verification/delegated.py", ["--asset-casm", files["asset-casm"]]),
                          ("tests/arithmetic/atomic.py", ["--compare-native"])]:
        subprocess.run(["lake", "env", sys.executable, "-I", "-B", driver, *flags], cwd=vm, env=env, check=True)
        same(identities(files), expected, "driver changed the frozen inputs")
    return {"format": "hc-contract-consumers/v1", "production": False, "vm_revision": revision,
            "pairs": expected, "observations": reports, "delegated_replay": "passed",
            "atomic_client": "passed", "source": "not checked", "deployment": "not checked"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vm-root", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    keys = ["asset-class", "asset-casm", "vault-class", "vault-casm"]
    for name in keys:
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    originals = {key: getattr(args, key.replace("-", "_")).resolve(strict=True) for key in keys}
    require(len(set(originals.values())) == 4, "supply two distinct class pairs")
    require(args.report.resolve() not in originals.values(), "report aliases an input")
    with tempfile.TemporaryDirectory(prefix="hc-applications-") as folder:
        files = {k: Path(folder, k + ".json") for k in keys}
        for key, copy in files.items():
            copy.write_bytes(originals[key].read_bytes())
        report = exercise(args.vm_root.resolve(strict=True), files)
        same(report["pairs"], identities(originals), "original inputs changed")
        args.report.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n")
    print("Checked asset and vault identities, delegated spending and atomic execution profiles")


if __name__ == "__main__":
    main()
