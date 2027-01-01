"""Exercise hc advise on a pinned SHAKE implementation in a fresh directory."""

import argparse
import hashlib
import json
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent / "hash-workload"
PINS = {
    "address.cairo": "97bfda622bd831568a076c102cc5be263057d4dc7a556b23f7d5e319a7993062",
    "shake.cairo": "c50f54815ba9fc1802651a6bb3b8820a53cfe672614fc423d0457f69632ea655",
}


def checks():
    yield (HERE / "check.cairo").read_text()
    for n in [0, 1, 7, 8, 9, 64, 80, 127, 128, 135, 136, 137, 271, 272, 608]:
        message = bytes(i % 256 for i in range(n))
        digest = hashlib.shake_256(message).digest(32)
        yield f"#[test]\nfn size_{n}() {{ digest({n}, array!{list(digest)}); }}\n"
    address = b"".join(i.to_bytes(12 if i == 2 else 4, "big") for i in range(1, 7))
    for n in [0, 7, 16, 17, 32, 560]:
        message = bytes(range(16)) + address + bytes(i % 256 for i in range(n))
        digest = hashlib.shake_256(message).digest(16)
        yield f"#[test]\nfn combined_{n}() {{ check_combined({n}, array!{list(digest)}); }}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="unmodified SLH-DSA baseline checkout")
    parser.add_argument("work", type=Path, help="new output directory outside the checkout")
    args = parser.parse_args()
    work = args.work.resolve()
    source = args.source.resolve()
    if work.is_relative_to(source):
        raise ValueError("choose an output outside the checkout")
    files = source / "crates/slh_dsa_128s/src"
    for name, sha in PINS.items():
        if hashlib.sha256((files / name).read_bytes()).hexdigest() != sha:
            raise ValueError(f"expected the pinned original {name}")
    work.mkdir()
    package = work / "original"
    (package / "src").mkdir(parents=True)
    (package / "tests").mkdir()
    for name in PINS:
        shutil.copyfile(files / name, package / "src" / name)
    shutil.copyfile(HERE / "Scarb.toml", package / "Scarb.toml")
    shutil.copyfile(HERE / "lib.cairo", package / "src/lib.cairo")
    (package / "tests/check.cairo").write_text("".join(checks()))
    candidate = work / "candidate"
    shutil.copytree(package, candidate)
    subprocess.run(
        ["hc", "advise", package, "--run", "--measure", "--patches", work / "patches",
         "--report", work / "advice.json"], check=True,
    )
    with (work / "patches/together.patch").open() as patch:
        subprocess.run(["patch", "-p1"], cwd=candidate, stdin=patch, check=True)
    subprocess.run(["scarb", "build"], cwd=candidate, check=True)
    artifact = candidate / "target/dev/hash_test_Hashes.contract_class.json"
    report = work / "diff.json"
    subprocess.run(
        ["hc", "gas", "diff", package, "--replace", f"Hashes={artifact}", "--report", report],
        check=True,
    )
    data = json.loads(report.read_text())
    rows = [c for entry in data["entries"] for c in entry["calls"]]
    if len(rows) != 28 or any(c["change"] > 0 or any(c["failed"].values()) for c in rows):
        raise ValueError("missing, failed or regressed calls")
    changes = {r["test"].split("::")[-1]: r["change"] for r in rows}
    if changes["changing"] != 0 or any(changes[k] >= 0 for k in ["domain", "many", "combined_16"]):
        raise ValueError("unexpected hash selection")
    print(f"Saved {-sum(changes.values()):,} gas on {len(rows)} calls")


if __name__ == "__main__":
    main()
