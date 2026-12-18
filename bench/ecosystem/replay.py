"""Replay pinned classes sequentially. Only the explicit time command starts a benchmark."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BIN = ROOT / "rs/target/release"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "tools"))
from report import (TARGET, RECORD, accepted, load, output_key, representatives, require,
                    validate_receipt, validate_samples)  # noqa: E402


def read(path):
    return json.loads(path.read_bytes())


def identity(obj):
    pair = [obj["sierra_program"], obj["entry_points_by_type"]]
    return sha256(json.dumps(pair, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def flat(root, name):
    require(name == Path(name).name and name not in ("", ".", ".."), f"invalid artifact name {name}")
    path = root / name
    require(path.is_file() and not path.is_symlink(), f"missing artifact or symlink {path}")
    return path


def inventory(work, outputs):
    """Require every selected workspace artifact once, including duplicate class hashes."""
    selected = {output_key(row): row for row in outputs}
    projects = sorted({k[:3] for k in selected})
    files, provided = {}, {}
    for project, build, profile in projects:
        src = work / "runs" / build / project / "copy"
        actual = set(src.glob(f"**/target/{profile}/*.contract_class.json"))
        for manifest in sorted(src.glob(f"**/target/{profile}/*.starknet_artifacts.json")):
            for item in read(manifest)["contracts"]:
                artifacts = item["artifacts"]
                path = flat(manifest.parent, artifacts["sierra"])
                require(path in actual, f"unexpected or duplicate class {path}")
                actual.remove(path)
                key = project, build, profile, path.name.removesuffix(".contract_class.json")
                row = selected.pop(key, None)
                require(row is not None and item["module_path"] == row["module"], f"unexpected output {key}")
                data = read(path)
                h = identity(data)
                require(h == row["id"] and row["entries"] == sum(map(len, data["entry_points_by_type"].values())),
                        f"input drift in {path}")
                version = [int(x, 0) for x in data["sierra_program"][:6]]
                require(version == list(map(int, (row["sierra"] + "." + row["compiler"]).split("."))),
                        f"version mismatch in {path}")
                files.setdefault(h, path)
                require(bool(artifacts.get("casm")) == ("packaged" in row), f"missing or extra CASM {path}")
                if artifacts.get("casm"):
                    provided.setdefault(h, []).append((flat(manifest.parent, artifacts["casm"]), row))
        require(not actual, f"unlisted Sierra outputs in {src}")
    require(not selected, f"missing {len(selected)} class outputs")
    return files, provided


def run(*cmd, reject=False):
    result = subprocess.run(cmd, capture_output=True, timeout=600, stdin=subprocess.DEVNULL)
    if result.returncode not in ((1, 2) if reject else (0,)) or b"panicked at" in result.stderr:
        raise RuntimeError(f"{cmd!r} exited {result.returncode}: {result.stderr.decode(errors='replace')[:600]}")
    return result.stderr if reject else result.stdout


def refusal(args, pin, src, work):
    n = pin["offset_overflow"]
    out = work / "refused.json"
    msg = run(args.oracle, "class-casm", src, "-o", out, reject=True)
    require(f"#{n}->#{n+1}".encode() in msg and b"Offset overflow" in msg and not out.exists(),
            f"unexpected reference error {msg[:200]!r}")
    inputs = work / "inputs"
    run(args.oracle, "class-inputs", src, "-o", inputs)
    for executable, verb in ((args.rust, "compile"), (args.hs, "compile-sierra")):
        msg = run(executable, verb, inputs / "input.sierra.json", "-o", out, "--entry-costs",
                  inputs / "input.entries.json", "--target-cairo", TARGET, reject=True)
        require(f"statement #{n}: cannot apply the ap change".encode() in msg and not out.exists(),
                f"unexpected compiler refusal {msg[:200]!r}")


def compare_packages(reference, packages):
    stock = read(reference)
    require(stock["compiler_version"] == TARGET, "wrong reference class version")
    for path, row in packages:
        data = read(path)
        require(data["compiler_version"] == row["compiler"] and data["bytecode"] == stock["bytecode"],
                f"Scarb bytecode mismatch on {path}")
        require((data["hints"] == stock["hints"]) == (row["packaged"] == "identical"),
                f"unexpected cross-version hint result on {path}")


def binding(pin, decoded):
    src, entries, stock = [decoded / ("input." + label + ".json") for label in ("sierra", "entries", "stock")]
    require(sha256(src.read_bytes()).hexdigest() == pin["sierra_sha256"]
            and sha256(entries.read_bytes()).hexdigest() == pin["entries_sha256"],
            f"decoded input drift in {decoded}")
    ref = read(stock)
    words = sha256()
    for word in ref["bytecode"]:
        words.update(int(word, 0).to_bytes(32, "big"))
    require(ref["compiler_version"] == TARGET and words.hexdigest() == pin["field_sha256"],
            f"packaged output drift in {decoded}")
    return src, entries, stock


def check(args, pin, path, packages):
    root = args.work / "artifacts"
    root.mkdir(parents=True, exist_ok=True)
    dest = root / pin["id"]
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        folder = Path(tmp) / "case"
        folder.mkdir()
        src = folder / "input.contract_class.json"
        shutil.copyfile(path, src)
        if not accepted(pin):
            refusal(args, pin, src, folder)
            return
        expected = folder / "input.compiled_contract_class.json"
        run(args.oracle, "class-casm", src, "-o", expected)
        compare_packages(expected, packages)
        result = json.loads(run(args.binary, "--parity-only", "--starknet", "--export", folder / "decoded", src))
        require(result["cairo"] == TARGET and result["pairs_ns"] == [] and all(result[k] == pin[k] for k in RECORD),
                f"lowering drift in {pin['id']}")
        binding(pin, folder / "decoded")
        if dest.exists():
            binding(pin, dest / "decoded")
            require(identity(read(dest / src.name)) == pin["id"], "cached class differs")
        else:
            folder.rename(dest)


def prove(args, pin):
    from check_entry_proofs import compare
    files = binding(pin, args.work / "artifacts" / pin["id"] / "decoded")
    proof = compare(args, *files)
    for key in ("statements", "words", "hint_pcs"):
        require(proof[key] == pin[key], f"{key} changed on {pin['id']}")
    validate_receipt(proof["receipt"], pin)
    return {"id": pin["id"], **proof["receipt"]}


def measure(args, pin):
    src = args.work / "artifacts" / pin["id"] / "input.contract_class.json"
    require(identity(read(src)) == pin["id"], f"wrong input at {src}")
    result = json.loads(run(args.binary, "--starknet", "--rounds", str(args.rounds), src))
    result["name"] = pin["id"]
    validate_samples([result], {pin["id"]: pin}, {pin["id"]}, args.rounds)
    return result


def append(path, row):
    with path.open("a") as stream:
        stream.write(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("check", "prove", "time"))
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--project", help="one project from sources.json")
    parser.add_argument("--out", type=Path, help="new JSONL file for proofs or timing results")
    parser.add_argument("--rounds", type=int, default=20)
    parser.add_argument("--rest", type=float, default=0, help="idle seconds between classes")
    parser.add_argument("--missing", action="store_true", help="prove only classes without a recorded receipt")
    parser.add_argument("--oracle", type=Path, default=BIN / "hc-oracle")
    parser.add_argument("--binary", type=Path, default=BIN / "hc-backend-bench")
    parser.add_argument("--rust", type=Path, default=BIN / "hc")
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--hs", type=Path, default=os.environ.get("HC_HS"), help="path to hc-hs")
    args = parser.parse_args()
    if args.mode != "time" and not args.hs:
        parser.error("set HC_HS or pass --hs pointing to hc-hs")
    if args.missing and args.mode != "prove":
        parser.error("--missing is only valid with prove")
    if args.rest < 0 or not 1 <= args.rounds <= 10000:
        parser.error("invalid rounds or rest duration")
    sources, outputs, pins, receipts = load()
    if args.project:
        outputs = [row for row in outputs if row["project"] == args.project]
    require(outputs, "no matching classes")
    keys = {r["id"] for r in outputs}
    if args.mode == "check":
        files, packages = inventory(args.work, outputs)
    else:
        if args.out is None or args.out.exists():
            parser.error("prove and time require a new --out file")
        args.out.parent.mkdir(parents=True, exist_ok=True)
        if args.mode == "prove":
            keys = {h for h in keys if accepted(pins[h]) and (not args.missing or h not in receipts)}
        else:
            keys = representatives(pins, outputs)
    if args.mode != "time":
        require(run(args.oracle, "version").strip() == f"cairo-lang {TARGET}".encode(), "wrong upstream oracle")
    for pos, h in enumerate(sorted(keys), 1):
        if pos > 1 and args.rest:
            time.sleep(args.rest)
        print(f"{args.mode} {pos}/{len(keys)} {h}", flush=True)
        if args.mode == "check":
            check(args, pins[h], files[h], packages.get(h, []))
        elif args.mode == "prove":
            append(args.out, prove(args, pins[h]))
        else:
            append(args.out, measure(args, pins[h]))
    print(f"Completed {len(keys)} inputs on Cairo {sources['backend']}")


if __name__ == "__main__":
    main()
