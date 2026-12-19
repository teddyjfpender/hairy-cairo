"""Exercise the CLI path from a pinned Cairo front end through each independent backend.

Usage: python3 -I tools/check_cairo.py ORACLE RUST HASKELL CHECKER [--full]

This tests the explicit upstream option. It does not contribute to native front-end scores.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_sierra import CORPUS, ROOT, casm, run  # noqa: E402


def cli_case(oracle: Path, compilers: tuple[Path, Path], checker: Path, work: Path,
             source: Path, gas: bool, pinned: bool = False) -> bool:
    work.mkdir()
    mode = [] if gas else ["--no-gas"]
    sierra, text, reference = [work / f"ref.{ext}" for ext in ("json", "sierra", "casm.json")]
    run(oracle, "compile", source, "-o", sierra, "--text", text, *mode)
    run(oracle, "casm", sierra, "-o", reference, *mode)
    if pinned:
        if (sierra.read_bytes() != source.with_suffix(".sierra.json").read_bytes()
                or casm(reference) != casm(source.with_suffix(".casm.json"))):
            raise ValueError(f"upstream drift on {source}")
    else:
        args = [] if source.is_dir() else ["--arg", "12"]
        result = json.loads(run(oracle, "run", sierra, *mode, *args))
        if result["status"] != "success" or (source.is_dir() and result["values"] != ["23"]):
            raise ValueError(f"unexpected outcome on {source}: {result}")
    cert = work / "registry.json"
    meta = work / "meta.json"
    if gas:
        run(oracle, "cert", sierra, "-o", cert, "--claims", "registry")
        run(oracle, "gas-meta", sierra, "-o", meta)
    for compiler in compilers:
        dest, asm, out, proof, charges = [work / f"{compiler.name}.{suffix}" for suffix in
                                         ("json", "sierra", "casm", "cert", "meta")]
        extra = ["--gas-meta", charges] if gas else []
        run(compiler, "compile-cairo", source, "-o", dest, "--frontend", "upstream",
            "--text", asm, "--casm", out, "--cert-v1", proof, *extra, *mode)
        for got, expected in [(dest, sierra), (asm, text)]:
            if got.read_bytes() != expected.read_bytes():
                raise ValueError(f"{compiler.name} {got.suffix} differs for {source}")
        if casm(out) != casm(reference):
            raise ValueError(f"{compiler.name} CASM differs for {source}")
        if gas and charges.read_bytes() != meta.read_bytes():
            raise ValueError(f"{compiler.name} gas metadata differs for {source}")
        if not cert.exists():
            cert.write_bytes(proof.read_bytes())
        if proof.read_bytes() != cert.read_bytes():
            raise ValueError(f"{compiler.name} certificate differs for {source}")
        run(checker, "sierra-casm", dest, out, proof, *(["--meta", charges] if gas else mode))
    return json.loads(cert.read_bytes())["scope"] == "complete"


def negative_tests(work: Path, compilers: tuple[Path, Path]) -> None:
    def reject(*args, env=None):
        p = subprocess.run(args, capture_output=True, env=env)
        if not p.returncode or p.returncode < 0 or (work / "unexpected").exists():
            raise ValueError(f"expected refusal and no output for {args}: {p.returncode}")

    path = work / "with spaces.cairo"
    path.write_text("fn main() -> felt252 { 42 }\n")
    original = path.read_bytes()
    for compiler in compilers:
        output = work / "unexpected"
        cmd = [compiler, "compile-cairo", path, "-o"]
        reject(*cmd, path, "--frontend", "upstream")
        if path.read_bytes() != original:
            raise ValueError(f"overwrote source with {compiler}")
        reject(*cmd, output, "--frontend", "upstream", "--casm", output)
        reject(*cmd, output, "--frontend", "upstream", "--cert-v1", work / "proof")
        reject(*cmd, output, "--frontend", "upstream", env=dict(os.environ, HC_ORACLE="/usr/bin/false"))
        reject(compiler, "compile-sierra", CORPUS / "loop_sum/program.sierra.json",
               "-o", output, "--no-gas", "--gas-meta", work / "meta.json")


def unmetered_queries(oracle: Path, compilers: tuple[Path, Path], checker: Path, work: Path) -> None:
    # Explicit queries can occur in unmetered source, and the upstream AP-only
    # mode also supports unmetered lowering of Sierra with a gas withdrawal.
    for case in ("gas_balance", "gas_with_builtins", "loop_sum"):
        source = CORPUS / case / "program.sierra.json"
        expected = work / f"{case}.expected"
        run(oracle, "casm", source, "-o", expected, "--no-gas")
        meta = work / f"{case}.meta"
        run(oracle, "gas-meta", source, "-o", meta)
        for compiler in compilers:
            out = work / f"{case}.{compiler.name}"
            proof = work / f"{case}.{compiler.name}.proof"
            run(compiler, "compile-sierra", source, "-o", out, "--no-gas", "--cert-v1", proof, "--claims", "registry")
            if casm(out) != casm(expected):
                raise ValueError(f"{compiler.name} unmetered gas operation mismatch on {case}")
            check = [checker, "sierra-casm", source, out, proof]
            if b"UNMETERED" not in run(*check, "--no-gas"):
                raise ValueError("checker must explicitly label zero-charge verdicts")
            for opts in ([], ["--meta", meta], ["--no-gas", "--meta", meta],
                         ["--costs", meta, "--no-gas"]):
                result = subprocess.run([*check, *opts], capture_output=True)
                if result.returncode != (2 if "--no-gas" in opts else 1):
                    raise ValueError(f"expected refusal on {case} with {opts}: {result}")


def output_controls(work: Path, project: Path, compilers: tuple[Path, Path]) -> int:
    """A later failure must leave earlier artifacts and every loaded input intact."""
    count = 0
    module = project / "src/calc.cairo"
    manifest = project / "cairo_project.toml"
    link = work / "module-link"
    hardlink = work / "module-alias"
    link.symlink_to(module)
    os.link(module, hardlink)
    for compiler in compilers:
        prefix = work / ("staging-" + compiler.name)
        prefix.mkdir()
        main, casm_path, ir, cert = (prefix / x for x in ("sierra", "casm", "ir", "cert"))
        for dest in (main, casm_path, ir, cert):
            dest.write_text("previous contents\n")
        alias = prefix / "other"
        os.link(main, alias)
        snapshot = {p: p.read_bytes() for p in (module, manifest, main, casm_path, ir, cert, alias)}
        cmd = [compiler, "compile-cairo", project, "-o", main, "--casm", casm_path, "--cert-v1", cert]

        def refusal(*args):
            nonlocal count
            p = subprocess.run(args, capture_output=True, timeout=60)
            if p.returncode not in (1, 2, 3):
                raise ValueError(f"expected a clean refusal for {args}: {p.returncode}")
            if any(f.read_bytes() != data for f, data in snapshot.items()):
                raise ValueError(f"{compiler.name} overwrote an input or previous artifact")
            if any(p.name.startswith(".hc") for p in prefix.iterdir()):
                raise ValueError(f"{compiler.name} left an unfinished output")
            count += 1

        for path in (module, manifest, link, hardlink, alias, prefix / "missing/sub"):
            refusal(*cmd, "--o2-ir", path)
        refusal(compiler, "compile-cairo", CORPUS / "blake_blocks/program.cairo",
                "-o", main, "--frontend", "upstream", "--casm", casm_path, "--o2-ir", ir)
        run(*cmd, "--o2-ir", ir)
        for path in (main, casm_path, ir, cert):
            json.loads(path.read_bytes())
        if any(p.read_bytes() != snapshot[p] for p in (module, manifest, alias)):
            raise ValueError(f"{compiler.name} failed to isolate replacements")
    return count


def main() -> None:
    if len(sys.argv) not in (5, 6) or (len(sys.argv) == 6 and sys.argv[5] != "--full"):
        sys.exit(__doc__)
    oracle, rust, haskell, checker = [Path(x).resolve() for x in sys.argv[1:5]]
    compilers = (rust, haskell)
    os.environ["HC_ORACLE"] = str(oracle)
    os.environ["HC_HS"] = str(haskell)
    with tempfile.TemporaryDirectory(prefix="hc-cairo-") as tmp:
        work = Path(tmp)
        project = work / "two modules"
        src = project / "src"
        src.mkdir(parents=True)
        (project / "cairo_project.toml").write_text('[crate_roots]\nshared = "src"\n')
        (src / "lib.cairo").write_text("mod calc;\nfn main() -> felt252 { calc::add(21) }\n")
        (src / "calc.cairo").write_text("pub fn add(x: felt252) -> felt252 { x + 2 }\n")
        cli_case(oracle, compilers, checker, work / "project", project, True)
        negative_tests(work, compilers)
        unmetered_queries(oracle, compilers, checker, work)
        staged = output_controls(work, project, compilers)

        def check(path: Path) -> bool:
            pinned = path.name == "program.cairo"
            case = path.parent.name if pinned else f"unmetered-{path.stem}"
            return cli_case(oracle, compilers, checker, work / case, path, pinned, pinned)

        loops = sorted((ROOT / "bench/o1/workloads").glob("*.cairo"))
        if "--full" in sys.argv:
            cases = sorted(CORPUS.glob("*/program.cairo"))
        else:
            cases = [CORPUS / name / "program.cairo" for name in
                     ("closures", "felt_arith", "loop_sum", "circuit_modmul", "sn_storage")]
        with ThreadPoolExecutor(max_workers=int(os.getenv("HC_CHECK_JOBS", "4"))) as pool:
            complete = sum(pool.map(check, cases))
            loop_complete = sum(pool.map(check, loops))
        print(f"explicit upstream frontend, both backends: 1 multi-file project, {len(cases)} pinned "
              f"({complete} complete), {len(loops)} unmetered ({loop_complete} complete), "
              f"3 AP-only gas controls, 10 rejection controls, {staged} staging refusals")


if __name__ == "__main__":
    main()
