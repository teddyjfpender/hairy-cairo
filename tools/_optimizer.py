"""Select the Cairo release used by the checked optimizer's reference tools."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import tempfile

from _common import LEGACY_VERSION, UPSTREAM_VERSION


def cairo_target(vm: Path | str, oracle: Path | str | None = None) -> str:
    """Use only the VM for a supplied Sierra reference, preserving offline replay."""
    runner = subprocess.check_output([vm, "--version"], text=True, timeout=10).strip()
    for version in (UPSTREAM_VERSION, LEGACY_VERSION):
        if runner == f"o2-run {version}":
            break
    else:
        raise ValueError(f"unexpected Cairo VM runner version {runner!r}")
    if oracle is not None:
        compiler = subprocess.check_output([oracle, "version"], text=True, timeout=10).strip()
        if compiler != f"cairo-lang {version}":
            raise ValueError(f"Cairo tools disagree ({runner!r} and {compiler!r})")
    return version


def propose(opt: Path | str, rule: str, sierra: Path, out: Path, casm: Path | None = None,
            sites: dict | None = None, extra: tuple = ()) -> dict | None:
    """Write what one rule of `hc-opt` proposes, which nothing has checked. None if it declines."""
    cmd = [opt, "make", rule, sierra, *([casm] if casm else []), "--no-gas", *extra]
    cmd += ["--sites", json.dumps(sites or {"*": "stores" if rule == "loop" else ""})]
    proc = subprocess.run(list(map(str, cmd)), capture_output=True, timeout=120)
    if proc.returncode == 3:
        return None
    if proc.returncode:
        raise RuntimeError(f"hc-opt make {rule} failed: {proc.stderr.decode(errors='replace')[:1000]}")
    made = json.loads(proc.stdout)
    Path(out).write_text(json.dumps(made["program"]))
    return made


def rewrite(hc: Path | str, opt: Path | str, check: Path | str, rule: str, sierra: Path, casm: Path,
            out: Path, cert: Path, target: str | None = None) -> bool:
    """Run one rule of the engine on given CASM. Without a checked result, write nothing."""
    with tempfile.TemporaryDirectory(prefix="hc-rule-") as tmp:
        bundle = Path(tmp) / "bundle"
        cmd = [hc, "optimize", sierra, "--sierra", "--ir", casm, "--no-gas", "--rules", rule,
               "--require-rewrite", "-o", bundle, *(["--target-cairo", target] if target else [])]
        env = dict(os.environ, HC_OPT=str(opt), HC_CHECK=str(check))
        proc = subprocess.run(list(map(str, cmd)), capture_output=True, timeout=300, env=env)
        if proc.returncode:
            if b"no checked rewrite available" in proc.stderr and not bundle.exists():
                return False
            raise RuntimeError(f"hc optimize --rules {rule}: {proc.stderr.decode(errors='replace')[:1000]}")
        Path(out).write_bytes((bundle / f"{rule}.ir.json").read_bytes())
        Path(cert).write_bytes((bundle / f"{rule}.cert.json").read_bytes())
    return True


def empty_verdict(hc: Path | str, opt: Path | str, rule: str, sierra: Path, casm: Path, out: Path,
                  cert: Path, target: str | None = None) -> None:
    """A checker that succeeds without a verdict accepts nothing."""
    saved = [p.read_bytes() if p.exists() else None for p in (Path(out), Path(cert))]
    try:
        rewrite(hc, opt, "true", rule, sierra, casm, out, cert, target)
    except RuntimeError as why:
        if "unexpected answer from hc-check" not in str(why):
            raise
    else:
        raise RuntimeError("accepted an empty checker verdict")
    if saved != [p.read_bytes() if p.exists() else None for p in (Path(out), Path(cert))]:
        raise RuntimeError("a rewrite without a verdict wrote output")


class Declined(RuntimeError):
    """A rule has nothing to offer, or upstream refuses what it wrote."""


def _make(cmd: list, sites: dict) -> tuple[dict, list]:
    cmd = [*map(str, cmd), "--sites", json.dumps(sites, separators=(",", ":"))]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
    if proc.returncode == 3:
        raise Declined(proc.stderr.strip())
    if proc.returncode:
        raise RuntimeError(f"hc-opt failed ({proc.returncode}): {proc.stderr[-1000:]}")
    return json.loads(proc.stdout), cmd


def _loops_that_lower(opt: Path | str, program: Path, gas: str | None, entry: str) -> tuple[dict, list]:
    """All loops if the result lowers. Otherwise add them one by one, without those that spoil it."""
    make = [opt, "make", "loop", program, *([gas] if gas else [])]
    try:
        return _make(make, {"*": entry})
    except Declined as why:
        if "local lowering rejected" not in str(why):
            raise
    offer, _ = _make([opt, "offer", "loop", *make[3:]], {})
    kept, best = {}, None
    for name in [s["site"] for s in offer["sites"]]:
        try:
            best = _make(make, kept | {name: entry})
        except Declined:
            continue
        kept[name] = entry
    if best is None:
        raise Declined("no loop rewritten")
    return best


def sierra_rules(opt: Path | str, base: Path, out: Path, ranges: bool, loop: str | None,
                 gas: str | None = None, oracle: Path | str | None = None) -> dict:
    """The unchecked output of the rules `range` and `loop`, for benchmarks and fuzzing.

    `loop` is how to enter a loop, `stores` or `peel`. `gas` is `--no-gas`, `--allow-metered` or
    nothing. With `oracle`, upstream has to lower the result.
    """
    with tempfile.TemporaryDirectory(prefix="hc-rules-") as tmp:
        program = json.loads(Path(base).read_bytes())
        report = {"ranges": [], "loops": [], "gas_relation": "identity", "gas": {}, "obligations": [], "commands": []}
        now, step = Path(base), Path(tmp) / "program.sierra.json"
        for rule, site in ([("range", "")] if ranges else []) + ([("loop", loop)] if loop else []):
            try:
                made, cmd = _loops_that_lower(opt, now, gas, site) if rule == "loop" else \
                    _make([opt, "make", rule, now, *([gas] if gas else [])], {"*": site})
            except Declined as why:
                if "no loop rewritten" not in str(why):
                    raise
                continue
            program, now = made["program"], step
            now.write_text(json.dumps(program))
            report["commands"].append([str(out) if c == str(step) else c for c in cmd])
            report["obligations"] += made["witness"]["obligations"]
            report["gas_relation"] = made["report"]["gas_relation"]
            report["gas"] = made["witness"]["gas_relation"]
            key = {"range": "ranges", "loop": "loops"}[rule]
            report[key] = made["report"][key]
    Path(out).write_text(json.dumps(program))
    if oracle:
        proc = subprocess.run([str(oracle), "casm", str(out), "-o", f"{out}.lowered"], capture_output=True, text=True)
        if proc.returncode:
            Path(out).unlink()
            raise Declined(f"upstream's Sierra->CASM rejects the rewrite: {proc.stderr.strip()[:300]}")
        Path(f"{out}.lowered").unlink()
    return report


def casm_loops(opt: Path | str, sierra: Path, casm: Path, out: Path, cert: Path, variant: str = "",
               skip: tuple | list = ()) -> dict:
    """The unchecked output of the rule `o2`. A variant names parts to turn on, or off with `no-`."""
    metered = ["--allow-metered"] if json.loads(Path(casm).read_bytes()).get("gas") else []
    made, cmd = _make([opt, "make", "o2", sierra, casm, *metered], {"*": variant} | {f: "skip" for f in skip})
    Path(out).write_text(json.dumps(made["program"]))
    Path(cert).write_text(json.dumps(made["witness"]))
    return made["report"] | {"commands": [cmd]}


def casm_loops_checked(opt: Path | str, check: Path | str, sierra: Path, casm: Path, out: Path, cert: Path,
                       variants: list[str]) -> dict:
    """The first of `variants` that the checker accepts, without the functions that it refuses."""
    for variant in variants:
        skip: list[str] = []
        while True:
            report = casm_loops(opt, sierra, casm, out, cert, variant, skip)
            proc = subprocess.run([str(check), "casm-o2", str(casm), str(out), str(cert)], capture_output=True, text=True)
            if proc.returncode == 0 and proc.stdout.startswith(f"{cert}: accepted: casm-o2, "):
                return report | {"variant": variant, "refused": skip}
            names = [f for f in report["functions"] if f in proc.stderr and f not in skip]
            if not names:
                break
            skip.append(max(names, key=len))
    raise Declined("the checker accepts no variant")
