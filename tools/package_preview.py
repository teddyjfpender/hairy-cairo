"""Build and verify a host-specific, unsigned preview of the compiler.

Only the create command executes binaries. Verification requires an externally
trusted archive digest. Tool lookup, compilation and replay run after moving
the package out of the checkout and clearing all compiler environment overrides.
"""

from __future__ import annotations

import argparse
import gzip
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from release_corpus import CORPUS  # noqa: E402
from _common import REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402

BINARIES = {"hc", "hc-hs", "hc-check", "hc-opt", "hc-o2", "hc-power",
            "hc-unroll", "hc-fold", "hc-product", "hc-superopt"}
DOCUMENTS = {"README.md": "docs/preview.md", "examples/felt_loop.cairo": "bench/o1/workloads/felt_loop.cairo"}
PAYLOAD = {f"bin/{name}" for name in BINARIES} | set(DOCUMENTS)
LOCKS = ("rs/Cargo.lock", "hs/cabal.project.freeze", "rs/rust-toolchain.toml",
         "checker/lean-toolchain", "spec/lean-toolchain",
         "bench/o1/runner/Cargo.lock", "bench/o2/runner/Cargo.lock")
FORMAT = "hairy-cairo/preview/v1"
DIR = "hairy-cairo"


def command(*args, cwd=REPO, env=None, expected=0):
    proc = subprocess.run(args, capture_output=True, cwd=cwd, env=env, timeout=120)
    if proc.returncode != expected:
        raise ValueError(f"{Path(args[0]).name} {args[1]} expected exit {expected}, "
                         f"got {proc.returncode}: {proc.stderr.decode(errors='replace')[:800]}")
    return proc.stdout.decode().strip()


def revision() -> str:
    if command("git", "status", "--porcelain=v1", "--untracked-files=all"):
        raise ValueError("packaging requires a clean source checkout to identify the built commit")
    return command("git", "rev-parse", "--verify", "HEAD")


def encode(value) -> bytes:
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def describe(binaries, commit):
    if len(binaries) != len(BINARIES) or {p.name for p in binaries} != BINARIES:
        raise ValueError(f"expected exactly {sorted(BINARIES)}")
    sources = {f"bin/{f.name}": f.resolve(strict=True) for f in binaries}
    if not all(path.is_file() and os.access(path, os.X_OK) for path in sources.values()):
        raise ValueError("expected executable files")
    sources.update({name: REPO / path for name, path in DOCUMENTS.items()})
    manifest = {
        "format": FORMAT, "commit": commit, "cairo": UPSTREAM_VERSION,
        "platform": {"os": platform.system(), "arch": platform.machine()},
        "tools": {
            "rustc": command("rustc", "--version", cwd=REPO / "rs"),
            "ghc": command("ghc-9.6.6", "--numeric-version"),
            "cabal": command("cabal", "--numeric-version"),
            "lean": command("lean", "--version", cwd=REPO / "checker"),
        },
        "pins": {name: sha256_file(REPO / name) for name in LOCKS},
        "files": {name: sha256_file(path) for name, path in sources.items()},
    }
    return manifest, sources


def pack(path: Path, manifest, sources) -> None:
    """Normalize tar metadata and the gzip header. Do not strip tested executables."""
    data = encode(manifest)
    with path.open("xb") as stream, gzip.GzipFile(filename="", fileobj=stream, mode="wb",
                                                mtime=0, compresslevel=5) as compressed:
        with tarfile.open(fileobj=compressed, mode="w", format=tarfile.USTAR_FORMAT) as archive:
            index = tarfile.TarInfo(f"{DIR}/manifest.json")
            index.size = len(data)
            index.mode = 0o644
            archive.addfile(index, io.BytesIO(data))
            for name, source in sorted(sources.items()):
                entry = tarfile.TarInfo(f"{DIR}/{name}")
                entry.size = source.stat().st_size
                entry.mode = 0o755 if name.startswith("bin/") else 0o644
                with source.open("rb") as member:
                    archive.addfile(entry, member)


def validate_manifest(info, files) -> None:
    if (info.get("format") != FORMAT or info.get("cairo") != UPSTREAM_VERSION
            or not re.fullmatch("[a-f0-9]{40}", info.get("commit", ""))
            or set(info.get("pins", {})) != set(LOCKS)
            or set(info.get("tools", {})) != {"rustc", "ghc", "lean", "cabal"}
            or set(info.get("platform", {})) != {"os", "arch"}
            or not all(re.fullmatch("[a-f0-9]{64}", digest) for digest in info["pins"].values())):
        raise ValueError("invalid preview manifest")
    if set(files) != PAYLOAD or info.get("files") != files:
        raise ValueError("incomplete package or mismatched file digest")


def verify(path: Path, digest: str, target: Path | None = None) -> dict:
    """Read only exact known regular files. Never use archive paths as destinations."""
    if sha256_file(path) != digest:
        raise ValueError("archive digest does not match the supplied SHA-256")
    seen = set()
    files = {}
    manifest = None
    with tarfile.open(path, "r:gz") as archive:
        for member in archive:
            key = member.name.removeprefix(DIR + "/")
            if (member.name != f"{DIR}/{key}" or key not in PAYLOAD | {"manifest.json"}
                    or key in seen or not member.isfile() or member.size <= 0
                    or member.mode != (0o755 if key.startswith("bin/") else 0o644)):
                raise ValueError(f"invalid package entry {member.name}")
            seen.add(key)
            with archive.extractfile(member) as source:
                if key == "manifest.json":
                    if member.size > (1 << 20):
                        raise ValueError("oversize manifest")
                    raw = source.read()
                    manifest = json.loads(raw)
                    if raw != encode(manifest):
                        raise ValueError("noncanonical manifest")
                    if target is not None:
                        (target / "manifest.json").write_bytes(raw)
                elif target is None:
                    files[key] = sha256_stream(source)
                else:
                    dst = target / key
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    with dst.open("xb") as handle:
                        shutil.copyfileobj(source, handle)
                    dst.chmod(member.mode)
                    files[key] = sha256_file(dst)
    if not isinstance(manifest, dict):
        raise ValueError("missing manifest")
    validate_manifest(manifest, files)
    return manifest


def sha256_stream(source):
    digest = sha256()
    for chunk in iter(lambda: source.read(1 << 18), b""):
        digest.update(chunk)
    return digest.hexdigest()


def smoke(root: Path, runner: Path, oracle: Path) -> dict:
    """Run in a directory with spaces, no corelib cache, no tool PATH and no compiler overrides."""
    work = root.parent / "isolated build"
    work.mkdir()
    env = {"HOME": str(work), "TMPDIR": str(work), "PATH": str(work / "no tools"), "LANG": "C.UTF-8"}
    hc = root / "bin/hc"
    checker = root / "bin/hc-check"
    example = root / "examples/felt_loop.cairo"

    def call(*args, expected=0):
        return command(*args, cwd=work, env=env, expected=expected)

    version = call(hc, "--version")
    if version != "hc 0.0.0":
        raise ValueError(f"wrong compiler version {version}")
    call(hc, "compile-cairo", example, "-o", "loop.sierra", "--casm", "loop.casm",
         "--cert-v1", "loop.cert", "--require-complete", "--receipt", "receipt", "--no-gas")
    replay = call(checker, "sierra-casm-complete", "loop.sierra", "loop.casm", "loop.cert",
                  "--no-gas", "--json")
    if (work / "receipt").read_text().strip() != replay:
        raise ValueError("unmetered receipt disagrees with the installed checker")
    flags = ["--no-gas", "--require-rewrite", "--require-complete"]
    result = json.loads(call(hc, "optimize", example, "-o", "bundle", *flags))
    verify_command = [hc, "verify", "bundle", "--against", example, *flags]
    if (json.loads(call(*verify_command)) != result or not result["rewrites"]
            or result["gas"] is not False or set(result["lowering"].values()) != {"complete"}):
        raise ValueError("relocated optimizer replay mismatch")
    vectors = [0, 1, 7, 37]
    for n in vectors:
        expected = 0
        for i in range(n):
            expected = 3 * expected + i
        actual = json.loads(call(runner, "run", "bundle/base.sierra.json",
                                 "--casm", "bundle/output.ir.json", "--arg", str(n)))
        if actual["status"] != "success" or actual["values"] != [str(expected)]:
            raise ValueError(f"relocated output disagrees at n={n}")
    (work / "bundle/output.casm.json").write_text("{}")
    call(*verify_command, expected=1)
    # The verifier, outside the package, supplies an independent cost table.
    sierra = CORPUS / "loop_sum/program.sierra.json"
    call(oracle, "gas-costs", sierra, "-o", "costs")
    call(hc, "compile", sierra, "-o", "casm", "--costs", "costs", "--require-complete",
         "--receipt", "metered", "--gas-meta", "gas", "--cert-v1", "proof")
    report = call(checker, "sierra-casm-complete", sierra, "casm", "proof",
                  "--meta", "gas", "--costs", "costs", "--json")
    if (work / "metered").read_text().strip() != report:
        raise ValueError("metered receipt disagrees with the installed checker")
    metered_source = CORPUS / "amm_swap/program.sierra.json"
    call(oracle, "gas-costs", metered_source, "-o", "amm-costs")
    flags = ["--sierra", "--preserve-gas", "--costs", "amm-costs", "--require-rewrite"]
    checked = json.loads(call(hc, "optimize", metered_source, "-o", "amm", *flags))
    if (checked["gas"] is not True or checked["rewrites"] != ["superopt"]
            or checked != json.loads(call(hc, "verify", "amm", "--against", metered_source, *flags))):
        raise ValueError("relocated metered optimizer did not reproduce its checked output")
    for budget in ("448919", "448920"):
        before = json.loads(call(runner, "run", metered_source, "--available-gas", budget))
        after = json.loads(call(runner, "run", metered_source, "--available-gas", budget,
                                "--casm", "amm/output.ir.json"))
        if (after["steps"] >= before["steps"] or any(
                after[k] != before[k] for k in ("status", "values", "builtins", "gas_counter", "gas_consumed"))):
            raise ValueError("relocated metered output failed its budget comparison")
    return {"version": version, "vm_inputs": vectors, "rewrites": result["rewrites"],
            "metered_optimization": checked, "metered": json.loads(report), "unmetered": json.loads(replay),
            "tampered_bundle_rejected": True}


def create(args) -> None:
    commit = revision()
    info, sources = describe(args.binaries, commit)
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out) as staging, tempfile.TemporaryDirectory() as tmp:
        package = Path(staging) / "preview.tar.gz"
        pack(package, info, sources)
        digest = sha256_file(package)
        root = Path(tmp) / "moved compiler"
        root.mkdir()
        if verify(package, digest, root) != info:
            raise ValueError("packaged manifest differs from build")
        tests = smoke(root, args.runner.resolve(strict=True), args.oracle.resolve(strict=True))
        if revision() != commit or describe(args.binaries, commit)[0] != info:
            raise ValueError("source or binaries changed while packaging")
        stem = f"hairy-cairo-{commit[:12]}-{platform.system().lower()}-{platform.machine()}-{digest[:12]}"
        final = args.out / (stem + ".tar.gz")
        record = {"archive": final.name, "sha256": digest, "commit": commit, "tests": tests}
        sidecar = Path(staging) / "sha256"
        sidecar.write_text(f"{digest}  {final.name}\n")
        report = Path(staging) / "report.json"
        report.write_bytes(encode(record))
        package.replace(final)
        sidecar.replace(final.with_name(final.name + ".sha256"))
        report.replace(args.out / "preview.json")
        print(f"relocated preview verified for {commit} at {final}")
        print(f"SHA-256 {digest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="mode", required=True)
    build = actions.add_parser("create")
    build.add_argument("binaries", nargs="+", type=Path)
    build.add_argument("--oracle", required=True, type=Path)
    build.add_argument("--runner", required=True, type=Path)
    build.add_argument("--out", default=REPO / "build/packages", type=Path)
    inspect = actions.add_parser("verify")
    inspect.add_argument("path", type=Path)
    inspect.add_argument("--sha256", required=True)
    args = parser.parse_args()
    try:
        if args.mode == "create":
            create(args)
        else:
            info = verify(args.path, args.sha256)
            print(f"verified {len(info['files'])} files from {info['commit']} for {info['platform']}")
    except (ValueError, TypeError, OSError, subprocess.SubprocessError, tarfile.TarError) as error:
        sys.exit(f"preview failed: {error}")


if __name__ == "__main__":
    main()
