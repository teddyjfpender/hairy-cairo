"""Compare two Cairo spellings of the ML-DSA-44 SHAKE kernel and measure hc advice."""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="ML-DSA-44 baseline checkout")
    parser.add_argument("work", type=Path, help="new output directory")
    args = parser.parse_args()
    src = args.source / "crates/ml_dsa_44/src/keccak.cairo"
    if (
        hashlib.sha256(src.read_bytes()).hexdigest()
        != "dbc04fe5d127b9b145ab6a8acc9aaa102072367792ae04f9c1bcc1a25851504a"
    ):
        parser.error("expected the pinned Keccak source")
    work = args.work.resolve()
    work.mkdir()
    files = Path(__file__).parent / "hash-workload"
    base = work / "kernel"
    (base / "src").mkdir(parents=True)
    shutil.copyfile(files / "Scarb.toml", base / "Scarb.toml")
    shutil.copyfile(src, base / "src/keccak.cairo")
    (base / "src/lib.cairo").write_text("""mod keccak;
#[starknet::contract]
mod Hashes {
    #[storage] struct Storage {}
    #[external(v0)]
    fn padded(self: @ContractState, input: Span<u8>) -> Array<u8> {
        super::keccak::shake256(input, 32)
    }
}
""")
    explicit = work / "explicit"
    shutil.copytree(base, explicit)
    code = re.sub(
        r"(last|out)\.append\(",
        r"core::array::ArrayTrait::append(ref \1, ",
        src.read_text(),
    )
    code = re.sub(r"(k|lane) \+= 1;", r"\1 = \1 + 1;", code)
    (explicit / "src/keccak.cairo").write_text(code)
    programs = []
    for d in (base, explicit):
        subprocess.run(["scarb", "build"], cwd=d, check=True)
        artifact = d / "target/dev/hash_test_Hashes.contract_class.json"
        programs.append(json.loads(artifact.read_text())["sierra_program"])
    print(
        "Equal Sierra programs",
        programs[0] == programs[1],
        "lengths",
        list(map(len, programs)),
        flush=True,
    )
    checks = (files / "check.cairo").read_text()
    tests = (
        checks[: checks.index("fn run(")]
        + checks[checks.index("fn digest(") : checks.index("#[test]\nfn address_bytes")]
    )
    for n in [0, 135, 136, 137]:
        digest = hashlib.shake_256(bytes(range(n))).digest(32)
        tests += f"#[test]\nfn size_{n}() {{ digest({n}, array!{list(digest)}); }}\n"
    (base / "tests").mkdir()
    (base / "tests/check.cairo").write_text(tests)
    subprocess.run(
        [
            "hc",
            "advise",
            base,
            "--run",
            "--measure",
            "--patches",
            work / "patches",
            "--report",
            work / "advice.json",
        ],
        check=True,
    )


if __name__ == "__main__":
    main()
