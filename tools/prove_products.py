"""Compile both native products privately and release a replayable bundle on proof success."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VERSIONS = ("2.19.6", "2.22.0")
PRODUCTS = ("haskell", "rust")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compile_product(tools, source, output, version, product, candidate):
    output.mkdir()
    hs = tools.new_hs if candidate and tools.new_hs else tools.hs
    rust = tools.new_rust if candidate and tools.new_rust else tools.rust
    args = ["compile-cairo", source, "-o", output / "sierra.json", "--frontend", "native",
            "--target-cairo", version, "--no-gas", "--casm", output / "casm.json",
            "--cert-v1", output / "cert.json", "--lir", output / "lir.json",
            "--lir-cert", output / "lir-cert.json"]
    if product == "rust":
        args.extend(["--require-complete", "--require-typed", "--receipt", output / "typed.json",
                     "--require-lir", "--lir-receipt", output / "placed.json"])
    subprocess.run([hs if product == "haskell" else rust, *args], check=True, cwd=ROOT,
                   env=dict(os.environ, HC_HS=str(hs), HC_CHECK=str(tools.checker)),
                   stdout=subprocess.DEVNULL)


def check_binding(side, directory, version):
    require(side["upstream"] == "cairo-lang-" + version and side["backend"]["kernel"]
            and side["execution"] == "constructed-through-ret" and side["soundness"] == "Automatic.Run",
            "missing backend proof")
    for record, key, file in [(side, "lir", "lir"), (side, "lir_certificate", "lir-cert"),
                              (side["backend"], "sierra", "sierra"), (side["backend"], "casm", "casm"),
                              (side["backend"], "certificate", "cert")]:
        require(record[key + "_sha256"] == digest(directory / (file + ".json")), "unbound " + key)


def compare(tools, version, source, left, right, policy):
    if tools.entry is None:
        args = ["unit-compare", version, source, policy, left, right]
    else:
        args = ["entry-compare", version, source, tools.entry, policy, tools.id, left, tools.id, right]
    data = subprocess.check_output([tools.checker, *args, "--no-gas", "--json"], cwd=ROOT)
    result = json.loads(data)
    require(result["format"] == "hc-check/products/v1" and result["production"] is False
            and result["source_sha256"] == digest(source) and result["policy"] == policy
            and result["metric"] == "constructed-vm-steps-including-ret", "wrong product receipt")
    if tools.entry is None:
        require(result["scope"] == "all-declarations-all-field-inputs" and result["entries"],
                "missing whole-unit proof")
    else:
        require(result["scope"] == "all-source-field-inputs" and result["entry"] == tools.entry
                and result["baseline"]["function_id"] == result["candidate"]["function_id"] == int(tools.id),
                "wrong selected entry")
    check_binding(result["baseline"], left, version)
    check_binding(result["candidate"], right, version)
    return result


def build(tools, work):
    files = {"checker": tools.checker, "haskell": tools.hs, "rust": tools.rust,
             "candidate_haskell": tools.new_hs or tools.hs, "candidate_rust": tools.new_rust or tools.rust}
    hashes = {k: digest(v) for k, v in files.items()}
    # Both compilers receive a single-file snapshot. Never derive the specification
    # from either output, or let a candidate change the baseline between checks.
    source = work / "original.cairo"
    original = tools.source.read_bytes()
    source.write_bytes(original)
    changed = tools.optimize or tools.candidate or tools.new_hs or tools.new_rust
    if changed:
        candidate = work / "candidate.cairo"
        if tools.optimize:
            candidate.write_bytes(subprocess.check_output([tools.checker, "suggest-field", source]))
        else:
            candidate.write_bytes(tools.candidate.read_bytes() if tools.candidate else original)
        proposed = candidate.read_bytes()
    results = {}
    for version in ([tools.target_cairo] if tools.target_cairo else VERSIONS):
        root = work / version
        root.mkdir()
        for product in PRODUCTS:
            compile_product(tools, source, root / product, version, product, False)
            if changed:
                compile_product(tools, candidate, root / ("new-" + product), version, product, True)
        require(source.read_bytes() == original, "source changed during compilation")
        if changed:
            require(candidate.read_bytes() == proposed, "candidate changed during compilation")
        checks = [(PRODUCTS[0], PRODUCTS[1], "equivalent")]
        if changed:
            checks.extend((p, "new-" + p, tools.policy) for p in PRODUCTS)
        results[version] = {}
        for left, right, mode in checks:
            try:
                results[version][left + "-to-" + right] = compare(
                    tools, version, source, root / left, root / right, mode)
            except subprocess.CalledProcessError as err:
                raise ValueError(f"{version} {left} to {right} refused") from err
    require(hashes == {k: digest(v) for k, v in files.items()}, "tool changed during replay")
    return {"format": "hairy-cairo/products/v1", "tools_sha256": hashes, "proofs": results,
            "candidate_input_sha256": digest(candidate) if changed else None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--hs", type=Path, required=True)
    parser.add_argument("--rust", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--new-hs", type=Path, help="candidate hc-hs (also used by the Rust driver)")
    parser.add_argument("--new-rust", type=Path, help="candidate Rust hc")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--optimize", action="store_true", help="generate a checked field rewrite (default strict)")
    mode.add_argument("--candidate", type=Path, help="proposed rewrite of the input")
    parser.add_argument("--policy", choices=("equivalent", "non-increasing", "strict"), default=None)
    parser.add_argument("--target-cairo", choices=VERSIONS, help="default checks both versions")
    parser.add_argument("--entry", help="restrict verification to this entry (default checks every declaration)")
    parser.add_argument("--id", help="consumer-selected Sierra id on both sides")
    parser.add_argument("--out", type=Path, required=True, help="new directory for checked artifacts")
    tools = parser.parse_args()
    if (tools.entry is None) != (tools.id is None) or (tools.id is not None and not tools.id.isdecimal()):
        parser.error("--entry and numeric --id must be provided together")
    if tools.policy is None:
        tools.policy = "strict" if tools.optimize else "equivalent"
    if tools.policy != "equivalent" and not (tools.optimize or tools.candidate or tools.new_hs or tools.new_rust):
        parser.error("supply a candidate source or compiler for a cost comparison")
    for key in ("hs", "rust", "checker", "new_hs", "new_rust"):
        if value := getattr(tools, key):
            setattr(tools, key, value.resolve(strict=True))
    output = tools.out.absolute()
    if os.path.lexists(output):
        parser.error("output must not already exist")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as stage:
        work = Path(stage) / "bundle"
        work.mkdir()
        report = build(tools, work)
        (work / "proofs.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        work.rename(output)
    print(output / "proofs.json")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(f"product proof failed: {error}")
