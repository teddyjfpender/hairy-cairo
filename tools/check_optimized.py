"""Build, replay, perturb and execute off-chain compiler output in a fresh directory."""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import OTHER_VERSION  # noqa: E402
from _optimizer import cairo_target, empty_verdict, propose, rewrite, sierra_rules  # noqa: E402
from check_native import CORPUS, LOOPS, ROOT, canonical, casm  # noqa: E402
from check_strict import test_double  # noqa: E402
from release_corpus import verify as verify_corpus  # noqa: E402


QUICK = {"generics_traits", "blake_blocks", "circuit_modmul", "qm31_ops"}


def invoke(*cmd, env=None, success=True):
    result = subprocess.run(cmd, env=env, capture_output=True, timeout=120)
    if (success and result.returncode != 0) or (not success and result.returncode not in (1, 2, 3)):
        raise RuntimeError(f"unexpected status {result.returncode} from {cmd}: "
                           f"{(result.stderr + result.stdout).decode(errors='replace')[:640]}")
    return result.stdout


def reject_changes(hc, env, work, target):
    # Replay must be independent of both the optimizer installation and the
    # paths used when compiling. Digest replacements defeat hash-only checks.
    bundle = work / "native-felt_loop"
    original = {f.name: f.read_bytes() for f in bundle.iterdir()}
    trusted = work / "trusted.sierra.json"
    trusted.write_bytes(original["base.sierra.json"])
    moved = work / "relocated result"
    shutil.copytree(bundle, moved)
    flags = ["--target-cairo", target, "--no-gas", "--sierra", "--require-complete", "--require-rewrite"]
    args = [hc, "verify", "--json", moved, "--against", trusted, *flags]
    standalone = dict(env)
    for key in ("HC_OPT", "HC_HS", "HC_ORACLE"):
        standalone[key] = "/unavailable/optimizer"
    invoke(*args, env=standalone)
    invoke(hc, "verify", "--json", moved, "--against", trusted, "--target-cairo", OTHER_VERSION, *flags[2:],
           env=standalone, success=False)
    for flag in ("--standalone", "--memory-profile"):
        invoke(env["O2_RUN"], "run", trusted, "--arg", "1", flag, "--available-gas", "1000", success=False)
    invoke(*args, env=dict(standalone, HC_CHECK="true"), success=False)
    # An old path-based success line or a stale receipt cannot authorize
    # a complete lowering. The replay still needs no secondary compiler.
    fake = test_double(work)
    stale = work / "stale.json"
    invoke(*args, "--reject-external", env=standalone)
    invoke(*args[:-2], "--reject-external", env=standalone, success=False)
    for stage in ("base", "o1"):
        files = [moved / f"{stage}.{kind}.json" for kind in ("sierra", "casm", "cert")]
        stale.write_bytes(invoke(env["HC_CHECK"], "sierra-casm-complete", *files, "--no-gas", "--json"))
        # A base receipt passes for base but must fail when reused for O1.
        bad = dict(standalone, HC_CHECK=str(fake), HC_TEST_RECEIPT=str(stale),
                   HC_TEST_CHECKER=env["HC_CHECK"], HC_TEST_MODE="stale")
        invoke(*args, env=bad, success=False)
    for mode in ("quiet", "wrong-stage", "scope", "kernel", "certificate_sha256", "proof_scopes"):
        invoke(*args, env=dict(bad, HC_TEST_MODE=mode), success=False)
    external = work / "native-pedersen_chain"
    s = external / "base.sierra.json"
    invoke(hc, "verify", "--json", external, "--against", s, *flags, env=standalone)
    invoke(hc, "verify", "--json", external, "--against", s, *flags, "--reject-external",
           env=standalone, success=False)
    denied = work / "external-denied"
    invoke(hc, "optimize", "--json", s, "-o", denied, *flags, "--reject-external", env=env, success=False)
    if denied.exists():
        raise ValueError("published a bundle under a rejected external scope")
    other = work / "native-fib" / "base.sierra.json"
    invoke(hc, "verify", "--json", moved, "--against", other, *flags, env=standalone, success=False)
    invoke(hc, "verify", "--json", moved, "--against", trusted, "--sierra", env=standalone, success=False)
    invalid = work / "failed"
    invoke(hc, "optimize", "--json", trusted, "-o", invalid, *flags, env=dict(env, HC_CHECK="true"), success=False)
    invoke(hc, "optimize", "--json", trusted, "-o", invalid, "--sierra", env=env, success=False)
    if invalid.exists():
        raise ValueError("published an unchecked build")
    invoke(hc, "optimize", "--json", trusted, "-o", moved, *flags, env=env, success=False)
    if {f.name: f.read_bytes() for f in moved.iterdir()} != original:
        raise ValueError("overwrote an existing directory")

    def encoded(d):
        return (json.dumps(d, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode()

    def change(name, edit):
        data = json.loads(original[name])
        edit(data)
        altered = encoded(data)
        if altered == original[name]:
            raise ValueError(f"unchanged control {name}")
        manifest = json.loads(original["manifest.json"])
        manifest["sha256"][name] = sha256(altered).hexdigest()
        (moved / name).write_bytes(altered)
        (moved / "manifest.json").write_bytes(encoded(manifest))
        invoke(*args, env=standalone, success=False)
        for f in ("manifest.json", name):
            (moved / f).write_bytes(original[f])

    def word(d):
        d["bytecode"][0] = "0"

    def bad_pc(d):
        d["instructions"][0]["pc"] += 1

    changes = [
        ("base.sierra.json", lambda d: d.update(version=0)),
        ("base.casm.json", word),
        ("base.cert.json", lambda d: d.update(scope="partial")),
        ("o1.sierra.json", lambda d: d["funcs"][0]["signature"].update(ret_types=[])),
        ("o1.ir.json", bad_pc),
        ("o2.ir.json", bad_pc),
        ("o2.cert.json", lambda d: d.update(loops=[])),
        ("power.ir.json", bad_pc),
        ("power.cert.json", lambda d: d["loops"][0].update(width=0)),
        ("output.ir.json", bad_pc),
        ("output.casm.json", word),
        ("output.casm.json", lambda d: d["instructions"][0].update(hints=["extra"])),
    ]
    for key, edit in changes:
        change(key, edit)
    manifest = moved / "manifest.json"
    manifest.write_bytes(encoded(dict(json.loads(original[manifest.name]), gas=True)))
    invoke(*args, env=standalone, success=False)
    manifest.write_bytes(original[manifest.name])
    extra = moved / "surprise.json"
    extra.write_text("{}")
    invoke(*args, env=standalone, success=False)
    extra.unlink()
    artifact = moved / "output.casm.json"
    artifact.unlink()
    invoke(*args, env=standalone, success=False)
    artifact.symlink_to(bundle / artifact.name)
    invoke(*args, env=standalone, success=False)
    # Force the fold replay down its own path, with no optimizer available.
    for name in ("div12289", "recurrence", "u128_checked"):
        moved = work / f"native-{name}"
        original = {f.name: f.read_bytes() for f in moved.iterdir()}
        trusted.write_bytes(original["base.sierra.json"])
        args = [hc, "verify", "--json", moved, "--against", trusted, *flags]
        invoke(*args, env=standalone)
        change("fold.ir.json", bad_pc)
        change("fold.cert.json", lambda d: d.update(count=0))
    print(f"replay: {len(changes)+6} altered artifacts with recomputed digests rejected, "
          "source, checker, manifest, file set, symlink and publication controls passed")


def renumbered(program):
    """A digest of a Sierra program without the numbers of its declarations. The official compiler gives other
    numbers when it compiles a file in another way. Names, order, types and statements stay."""
    plain = canonical(program, True, keep_names=True)
    return sha256(json.dumps(plain, sort_keys=True).encode()).hexdigest()


def compare(args, work, env, mode, name, source):
    dest = work / f"{mode}-{name}"
    flags = ["--target-cairo", args.target, "--no-gas", "--require-complete"]
    if mode == "upstream":
        flags.extend(["--frontend", "upstream"])
    else:
        env = dict(env, HC_ORACLE="/disabled/native-must-be-independent")
    built = json.loads(invoke(args.hc, "optimize", "--json", source, "-o", dest, *flags, env=env))
    if not built["lowering"] or set(built["lowering"].values()) != {"complete"}:
        raise ValueError(f"{dest}: incomplete lowering")
    for stage in built["lowering"]:
        doc = json.loads((dest / f"{stage}.cert.json").read_bytes())
        if doc["upstream"] != f"cairo-lang-{args.target}" or doc["scope"] != "complete":
            raise ValueError(f"{dest}: wrong Cairo version or scope in {stage} certificate")
    control = [args.hc, "verify", "--json", dest, "--against", source, *flags]
    if json.loads(invoke(*control, env=env)) != built:
        raise ValueError(f"{dest}: replay summary changed")
    if name in ("fib", "felt_loop", "poseidon_chain", "pedersen_chain"):
        stage = "power" if name in ("fib", "felt_loop") else "unroll"
        if stage not in built["rewrites"] or set(built["lowering"].values()) != {"complete"}:
            raise ValueError(f"{dest}: missing complete lowering or {stage} pass")
    if name in ("u128_checked", "div12289", "recurrence"):
        if built["rewrites"] != ["fold"] or built["lowering"] != {"base": "complete"}:
            raise ValueError(f"{dest}: missing guarded fold or complete base certificate")
    if name == "blake_blocks":
        invoke(*control, "--require-rewrite", env=env, success=False)
    sierra = dest / "base.sierra.json"
    built["renumbered_sha256"] = renumbered(json.loads(sierra.read_bytes()))
    expected = work / f"{mode}-{name}.reference"
    invoke(args.oracle, "casm", sierra, "-o", expected, "--no-gas")
    if casm(expected) != casm(dest / "base.casm.json"):
        raise ValueError(f"{dest}: direct lowering differs from reference")
    if not built["structured"]:
        if (dest / "output.ir.json").exists() or built["rewrites"] or casm(dest / "output.casm.json") != casm(expected):
            raise ValueError(f"{dest}: failed to preserve non-representable code")
        return built
    output = dest / "output.ir.json"
    invoke(args.runner, "artifact", output, "-o", expected)
    if casm(expected) != casm(dest / "output.casm.json"):
        raise ValueError(f"{dest}: assembled output differs")
    inputs = [None] if name not in LOOPS else [0, 1, 3, 4, 7, 17, LOOPS[name]]
    if name == "div12289":
        inputs += [255, 257]
    zero_range = "power" in built["rewrites"] and any(
        item.get("kind") == "zero_range"
        for item in json.loads((dest / "power.cert.json").read_bytes())["loops"])
    if name == "fib" and not zero_range:
        raise ValueError(f"{name} {mode}: lost the typed unsigned range specialization")
    rows = []
    for n in inputs:
        cmd = [args.runner, "run", sierra]
        if n is not None:
            cmd.extend(["--arg", str(n)])
        ref = json.loads(invoke(*cmd))
        actual = [*cmd, "--casm", output]
        got = json.loads(invoke(*actual, "--memory-profile"))
        profile = got["memory_profile"]
        if got["memory_holes"] != profile["stock_holes"]:
            raise ValueError("stock VM hole count changed")
        if profile["standalone_holes"] is not None:
            bare = json.loads(invoke(*actual, "--standalone"))
            if any(bare[k] != got[k] for k in ("status", "values", "steps", "builtins", "bytecode_len", "gas_counter")):
                raise ValueError(f"{name}: standalone execution differs")
            if bare["memory_holes"] != profile["standalone_holes"] or profile["cost_pointer_accessed"]:
                raise ValueError(f"{name}: inconsistent runtime memory profile")
        if name in LOOPS and n == LOOPS[name] and profile["standalone_holes"] is None:
            raise ValueError(f"{name}: missing standalone measurement")
        rc = {}
        if "fold" in built["rewrites"] or zero_range:
            rc = {label: r["builtins"].pop("range_check_builtin", 0)
                  for label, r in (("before_rc", ref), ("after_rc", got))}
        if zero_range and rc != {"before_rc": 1, "after_rc": 0}:
            raise ValueError(f"{name} {mode} {n}: expected exactly one eliminated range check: {rc}")
        if any(ref[k] != got[k] for k in ("status", "values", "builtins", "gas_consumed", "gas_counter")):
            raise ValueError(f"execution differs on {name} {mode} {n}: {ref} vs {got}")
        rows.append({"n": n, "before": ref["steps"], "after": got["steps"], **profile, **rc})
        if name in LOOPS and n == LOOPS[name] and "fold" in built["rewrites"]:
            if got["steps"] >= ref["steps"] or rc["after_rc"] >= rc["before_rc"]:
                raise ValueError(f"{name}: expected a reduction in both steps and range checks")
    return dict(built, samples=rows)


def check_second_order(args, work, env):
    """Require replay and scalar ABI preservation on a general call tree."""
    src = work / "polynomial.cairo"
    src.write_text("""fn generate(n: felt252) -> felt252 {
    if n == 1 { 13 } else if n == 0 { 7 } else {
        3 * generate(n - 2) - 5 * generate(n - 1) + 17
    }
}
fn main(n: felt252) -> felt252 { generate(n) }
""")
    counts = (0, 1, 2, 3, 7, 11, 18)
    for mode in ("native", "upstream"):
        bundle = work / f"rolling-{mode}"
        flags = ["--target-cairo", args.target, "--no-gas", "--require-complete",
                 "--require-rewrite", "--frontend", mode, "--reject-external"]
        setup = env if mode == "upstream" else dict(env, HC_ORACLE="/disabled/native")
        built = json.loads(invoke(args.hc, "optimize", "--json", src, "-o", bundle, *flags, env=setup))
        cert = bundle / "fold.cert.json"
        plan = json.loads(cert.read_bytes())
        prime = 2**251 + 17*2**192 + 1
        if (built["rewrites"] != ["fold"] or built["lowering"] != {"base": "complete"}
                or plan["kind"] != "second_order"
                or [int(plan[k]) for k in ("first", "second", "recent", "older", "bias")]
                != [7, 13, prime-5, 3, 17]):
            raise ValueError(f"{mode}: missing or incorrect second-order plan")
        replay = [args.hc, "verify", "--json", bundle, "--against", src, *flags]
        offline = dict(setup, HC_OPT="/disabled/hc-opt")
        if json.loads(invoke(*replay, env=offline)) != built:
            raise ValueError(f"{mode}: replay changed the second-order plan")
        for n in counts:
            cmd = [args.runner, "run", bundle / "base.sierra.json", "--arg", str(n)]
            ref = json.loads(invoke(*cmd))
            got = json.loads(invoke(*cmd, "--casm", bundle / "output.ir.json", "--standalone"))
            x, y = 7, 13
            for _ in range(n):
                x, y = y, (3*x - 5*y + 17) % prime
            if (any(got[k] != ref[k] for k in ("status", "values", "gas_consumed", "builtins"))
                    or got["values"] != [str(x)] or got["status"] != "success"):
                raise ValueError(f"{mode}: rolling recurrence differs at {n}")
            if n == 18 and (got["steps"] > 125 or ref["steps"] <= got["steps"]):
                raise ValueError(f"{mode}: rolling recurrence performance regression")
        cert.write_text(json.dumps(plan | {"older": "4"}, sort_keys=True, separators=(",", ":")) + "\n")
        manifest = bundle / "manifest.json"
        doc = json.loads(manifest.read_bytes())
        doc["sha256"][cert.name] = sha256(cert.read_bytes()).hexdigest()
        manifest.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
        invoke(*replay, env=offline, success=False)
    print(f"second order: {2*len(counts)} VM pairs, both resealed coefficient changes rejected")


def check_merge_bundle(args, work, env):
    """Require independent source pipelines and exact replay of the sorting function."""
    src = ROOT / "bench/parity/array_sort/program.cairo"
    sizes = [0, 1, 2, 3, 4, 5, 9, 17, 32, 63, 64, 65]
    for mode in ("native", "upstream"):
        bundle = work / f"sort-{mode}"
        flags = ["--target-cairo", args.target, "--no-gas", "--require-complete", "--require-rewrite", "--frontend", mode]
        setup = env if mode == "upstream" else dict(env, HC_ORACLE="/disabled/native")
        built = json.loads(invoke(args.hc, "optimize", "--json", src, "-o", bundle, *flags, env=setup))
        if (built["rewrites"] != ["fold"] or built["lowering"] != {"base": "complete"}
                or json.loads((bundle / "fold.cert.json").read_bytes())["kind"] != "merge"):
            raise ValueError(f"{mode} missing complete sort rewrite")
        check = [args.hc, "verify", "--json", bundle, "--against", src, *flags]
        if json.loads(invoke(*check, env=dict(setup, HC_OPT="/disabled/hc-opt"))) != built:
            raise ValueError(f"{mode} changed sort on replay")
        for n in sizes:
            cmd = [args.runner, "run", bundle / "base.sierra.json", "--arg", str(n)]
            ref = json.loads(invoke(*cmd))
            got = json.loads(invoke(*cmd, "--casm", bundle / "output.ir.json", "--standalone"))
            if (any(got[k] != ref[k] for k in ("status", "values", "gas_consumed"))
                    or got["status"] != ("success" if n else "panic")):
                raise ValueError(f"{mode} sorting mismatch for {n}")
            if n == 64 and (got["steps"] >= ref["steps"] or got["steps"] > 100907
                            or got["memory_holes"] > 62 or got["builtins"]["range_check_builtin"] > 3907):
                raise ValueError(f"{mode} sorting regression against pinned Cairo 0 resources")
    print(f"merge sort: both front ends and complete lowerings replayed, {2*len(sizes)} VM comparisons")


def check_ledger_bundle(args, work, env):
    """Verify refunds, fallback and rejection of a forged transfer price."""
    src = ROOT / "bench/parity/dict_transfers/program.cairo"
    cases = [(0, 0, 0), (1, 7, 100), (3, 2, 0), (2, 1, 2**128-1),
             (8, 8, 88), (8, 8, 89), (8, 8, 100), (7, 3, 102)]
    for mode in ("native", "upstream"):
        bundle = work / f"ledger-{mode}"
        flags = ["--target-cairo", args.target, "--no-gas", "--require-rewrite", "--require-complete", "--frontend", mode]
        setup = env if mode == "upstream" else dict(env, HC_ORACLE="/disabled/native")
        built = json.loads(invoke(args.hc, "optimize", "--json", src, "-o", bundle, *flags, env=setup))
        cert = bundle / "fold.cert.json"
        plan = json.loads(cert.read_bytes())
        if built["rewrites"] != ["fold"] or (plan["kind"], plan["rate"], plan["fee"]) != ("ledger", 10, 1):
            raise ValueError(f"{mode} missing guarded transfer batch")
        replay = [args.hc, "verify", "--json", bundle, "--against", src, *flags]
        offline = dict(setup, HC_OPT="/disabled/hc-opt")
        if json.loads(invoke(*replay, env=offline)) != built:
            raise ValueError(f"{mode} changed transfer batch on replay")
        if built["lowering"] != {"base": "complete"}:
            raise ValueError("incomplete dictionary squash")
        invoke(*replay, "--reject-external", env=offline, success=False)
        for batch in cases:
            argv = [a for x in batch for a in ("--arg", str(x))]
            cmd = [args.runner, "run", bundle / "base.sierra.json", *argv]
            ref = json.loads(invoke(*cmd))
            got = json.loads(invoke(*cmd, "--casm", bundle / "output.ir.json", "--standalone"))
            if (any(got[k] != ref[k] for k in ("status", "values", "gas_consumed", "gas_counter"))
                    or got["gas_counter"] is None):
                raise ValueError(f"{mode} changed transfer result or refund on {batch}")
            if batch == (8, 8, 100) and (got["steps"] > 50 or got["memory_holes"] != 0
                                       or got["builtins"] != {"range_check_builtin": 5}
                                       or got["gas_counter"] != "1069200"):
                raise ValueError(f"{mode} transfer reference regression")
        cert.write_text(json.dumps(plan | {"rate": 11}, sort_keys=True, separators=(",", ":")) + "\n")
        manifest = bundle / "manifest.json"
        doc = json.loads(manifest.read_bytes())
        doc["sha256"][cert.name] = sha256(cert.read_bytes()).hexdigest()
        manifest.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
        invoke(*replay, env=offline, success=False)
    print(f"ledger: both front ends replayed, {2*len(cases)} VM comparisons and two altered prices rejected")


def check_wide_bundle(args, work, env):
    """Both compilers must handle the carry and enter the original panic path on overflow."""
    src = ROOT / "bench/parity/u256_arith/program.cairo"
    regular = json.loads(src.with_name("inputs.json").read_bytes())["reference"]
    samples = [regular, ["0", "1", "2", "3"], ["2", str(2**128-1), "0", "0"],
               ["2", "1", str(2**127), "1"], ["3", "7", "2", str(2**104)]]
    for mode in ("native", "upstream"):
        bundle = work / f"wide-{mode}"
        flags = ["--target-cairo", args.target, "--no-gas", "--require-complete", "--require-rewrite", "--frontend", mode]
        setup = env if mode == "upstream" else dict(env, HC_ORACLE="/disabled/native")
        report = json.loads(invoke(args.hc, "optimize", "--json", src, "-o", bundle, *flags, env=setup))
        if report["rewrites"] != ["fold"] or report["lowering"] != {"base": "complete"}:
            raise ValueError(f"{mode}: missing complete guarded product sum")
        replay = [args.hc, "verify", "--json", bundle, "--against", src, *flags]
        if json.loads(invoke(*replay, env=dict(setup, HC_OPT="/disabled/hc-opt"))) != report:
            raise ValueError(f"{mode}: replay changed the product sum")
        for values in samples:
            cmd = [args.runner, "run", bundle / "base.sierra.json",
                   *(a for value in values for a in ("--arg", value))]
            ref = json.loads(invoke(*cmd))
            got = json.loads(invoke(*cmd, "--casm", bundle / "output.ir.json", "--standalone"))
            if any(got[k] != ref[k] for k in ("status", "values", "gas_consumed")):
                raise ValueError(f"{mode}: wide output differs at {values}")
            if values == regular and (got["steps"] >= ref["steps"] or got["memory_holes"] != 0
                                      or got["builtins"] != {"range_check_builtin": 7}):
                raise ValueError(f"{mode}: wide product sum resource regression")
    print("wide product sum: both front ends replayed with complete lowering, 10 VM comparisons")


def check_superopt(args, work, env):
    """Require compact stack layout, reject changed hints, exercise opt-in loop growth."""
    plain = work / "upstream-generics_traits"
    base = plain / "base.sierra.json"
    flags = ["--target-cairo", args.target, "--no-gas", "--sierra", "--require-complete", "--require-rewrite"]
    command = [args.hc, "verify", "--json", plain, "--against", base, *flags]
    offline = dict(env, HC_OPT="/disabled/hc-opt", HC_ORACLE="/disabled/oracle")
    summary = json.loads(invoke(*command, env=offline))
    if "compact" not in summary["rewrites"]:
        raise ValueError("lost upstream stack reservation compaction")
    invoke(*command, "--rules", "loop,o2", env=offline, success=False)
    source, old = plain / "o1.sierra.json", plain / "o2.ir.json"
    out, cert = plain / "compact.ir.json", plain / "compact.cert.json"
    docs = [source, old, out, cert]
    artifact = json.loads(out.read_bytes())
    original = json.loads(old.read_bytes())
    if original["code_size"] - artifact["code_size"] < 2:
        raise ValueError("expected fewer words")
    before, after = [json.loads(invoke(args.runner, "run", source, "--casm", path)) for path in (old, out)]
    if before["steps"] <= after["steps"] or any(
            before[k] != after[k] for k in ("memory_holes", "builtins", "status", "values")):
        raise ValueError("expected compact execution with identical results and memory costs")

    edits = 0

    def reject(index, change):
        nonlocal edits
        data = json.loads(docs[index].read_bytes())
        change(data)
        paths = docs.copy()
        paths[index] = work / "altered.json"
        paths[index].write_text(json.dumps(data))
        invoke(args.check, "casm-superopt", *paths, success=False)
        edits += 1

    for i in (1, 2):
        reject(i, lambda d: d.update(gas=True))
        reject(i, lambda d: d["functions"][0].update(entry_statement=1))
        reject(i, lambda d: d["instructions"][0]["body"]["AddAp"].update(Immediate="0x7"))
        reject(i, lambda d: d["instructions"][-1].update(inc_ap=True))
    reject(2, lambda d: d["instructions"][0]["hints"][0]["AllocSegment"]["dst"].update(offset=0))
    reject(2, lambda d: d["instructions"][0].update(hints=[]))
    reject(2, lambda d: d["instructions"][0]["hints"].append(d["instructions"][0]["hints"][0]))
    reject(3, lambda d: d.update(compact=[]))
    reject(3, lambda d: d["compact"].extend(d["compact"]))
    reject(3, lambda d: d.update(format="hc-cert/casm-superopt/v0"))
    reject(3, lambda d: d.update(extra=True))
    metered = args.corpus / "generics_traits/program.sierra.json"
    invoke(args.check, "casm-superopt", metered, *docs[1:], success=False)
    sentinel = work / "must survive"
    sentinel.write_text("sentinel")
    dest = work / "declined"
    empty_verdict(args.hc, args.opt, "compact", source, old, dest, sentinel, args.target)
    try:
        matched = rewrite(args.hc, args.opt, args.check, "compact", metered, old, dest, sentinel, args.target)
    except RuntimeError:
        matched = False
    if matched:
        raise ValueError("matched code with a metered program")
    if dest.exists() or sentinel.read_text() != "sentinel":
        raise ValueError("declined superoptimizer proposal changed output")

    # A duplicated tail can improve runtime at a substantial size cost.
    # No increase is permitted in the default executable or bundle path.
    loop = work / "native-felt_loop"
    docs = [loop / "o1.sierra.json", loop / "power.ir.json", work / "tail.json", work / "tail.cert"]
    if rewrite(args.hc, args.opt, args.check, "superopt", docs[0], docs[1], docs[2], docs[3], args.target):
        raise ValueError("the engine published growing code")
    offer = json.loads(invoke(args.opt, "offer", "superopt", *docs[:2]))["sites"][0]
    for variant in offer["variants"]:
        sites = {offer["site"]: variant}
        if propose(args.opt, "superopt", docs[0], docs[2], docs[1], sites) is not None:
            raise ValueError("superopt offers growing code by default")
        made = propose(args.opt, "superopt", docs[0], docs[2], docs[1], sites, ("--allow-growth",))
        docs[3].write_text(json.dumps(made["witness"]))
        if made["witness"]["functions"] and subprocess.run(
                [args.check, "casm-superopt", *docs], capture_output=True, timeout=120).returncode == 0:
            break
    else:
        raise ValueError("no accepted loop rewrite")
    for key in ("cut_old", "cut_new"):
        reject(3, lambda d: d["functions"][0].update({key: 0}))
    reject(3, lambda d: d["functions"][0].update(map=[]))
    reject(3, lambda d: d["functions"].extend(d["functions"]))
    reject(3, lambda d: d["compact"].append(d["functions"][0]["function"]))
    for n in (0, 1, 2, 3, 7, 12, 63, 64, 1000, 32767, 2**32-1):
        runs = [json.loads(invoke(args.runner, "run", docs[0], "--casm", doc, "--arg", str(n)))
                for doc in docs[1:3]]
        if any(runs[0][k] != runs[1][k] for k in ("status", "values", "builtins")):
            raise ValueError(f"superoptimized loop differed at {n}")
    print(f"superopt: stack compaction and 11 loop executions, {edits} alterations rejected")


def check_product_bundle(args, work, env):
    """The local substitution must work with complete lowering and no rewriter in replay."""
    src = work / "scale.cairo"
    src.write_text("fn main(x: u128) -> u128 { x * 10 }\n")
    s = work / "scale.sierra.json"
    invoke(args.oracle, "compile", src, "--no-gas", "-o", s)
    flags = ["--target-cairo", args.target, "--no-gas", "--sierra", "--require-complete", "--require-rewrite"]
    bundle = work / "scale"
    res = json.loads(invoke(args.hc, "optimize", "--json", s, "-o", bundle, *flags, env=env))
    if res["rewrites"] != ["product"] or res["lowering"] != {"base": "complete"}:
        raise ValueError(f"missing checked product: {res}")
    replay = [args.hc, "verify", "--json", bundle, "--against", s, *flags]
    offline = dict(env, HC_OPT="/unavailable/hc-opt")
    if json.loads(invoke(*replay, env=offline)) != res:
        raise ValueError("product replay changed the report")
    invoke(*replay, "--rules", "fold", env=offline, success=False)
    for x in (0, 1, 2**128 // 10, 2**128 // 10 + 1, 2**128 - 1):
        out = json.loads(invoke(args.runner, "run", s, "--arg", str(x), "--casm", bundle / "output.ir.json"))
        if x * 10 < 2**128:
            if out["status"] != "success" or out["values"] != [str(x * 10)]:
                raise ValueError("executable product is incorrect")
        elif out["status"] != "panic":
            raise ValueError("executable product lost its panic")
    cert, manifest = bundle / "product.cert.json", bundle / "manifest.json"
    changed = json.loads(cert.read_bytes())
    changed["index"] += 1
    cert.write_text(json.dumps(changed, separators=(",", ":"), sort_keys=True) + "\n")
    d = json.loads(manifest.read_bytes())
    d["sha256"][cert.name] = sha256(cert.read_bytes()).hexdigest()
    manifest.write_text(json.dumps(d, separators=(",", ":"), sort_keys=True) + "\n")
    invoke(*replay, env=offline, success=False)
    print("complete product: five boundary cases, missing tool, list of rules and changed certificate checked")


def check_portfolio(args, work, env):
    """Exercise real pipeline ceilings, independent selection and proof-mode wrappers."""
    search = ROOT / "bench/portfolio/search.py"
    for name in ("fib", "felt_loop"):
        output = work / f"{name}-portfolio"
        src = ROOT / f"bench/o1/workloads/{name}.cairo"
        invoke(sys.executable, "-I", search, src, "--out", output, "--inputs", "0", "1", "7", "1000",
               "--export", "--hc", args.hc, "--oracle", args.oracle, "--vm", args.runner, env=env)
        result = json.loads((output / "results.json").read_bytes())
        if result["cairo_version"] != args.target:
            raise ValueError("portfolio used the wrong compiler version")
        rows = result["candidates"]
        if [r["stage"] for r in rows] != ["base", "o1", "o2", "power"]:
            raise ValueError(f"{name}: missing candidate or incorrect duplicate handling")
        for row, stages in zip(rows, [[], ["loop"], ["loop", "o2"], ["loop", "o2", "power"]]):
            if row["rewrites"] != stages:
                raise ValueError(f"{name}: incorrect prefix {row['rewrites']}")
            for sample in row["samples"]:
                exported = output / f"{row['stage']}-{sample['input']}.executable.json"
                if sha256(exported.read_bytes()).hexdigest() != sample["executable_sha256"]:
                    raise ValueError("wrong standalone executable")
                entry, = json.loads(exported.read_bytes())["entrypoints"]
                if entry["builtins"] != (["output", "range_check"] if name == "fib" else ["output"]):
                    raise ValueError("standalone public segment layout differs")
        if result["winner"] != "power":
            raise ValueError(f"{name}: unexpected selection for long inputs")
        chosen = output / result["winner"]
        invoke(args.hc, "verify", "--json", chosen, "--against", src, "--target-cairo", args.target,
               "--no-gas", "--rules", "loop,o2", "--require-complete", env=env, success=False)
        bad = output / "incorrect-result.json"
        invoke(args.runner, "standalone", chosen / "base.sierra.json", "--casm", chosen / "output.ir.json",
               "--arg", "0", "--expected", "1", "-o", bad, success=False)
        if bad.exists():
            raise ValueError("published an invalid return assertion")
    print("portfolio: both scalar ABIs, 8 distinct checked candidates, 32 proof-mode executions, "
          "two invalid ceilings and two wrong return assertions rejected")


def check_deferred_frame(args, work):
    """Exercise empty and nonempty traversals and corrupt each entry path."""
    root = work / "deferred-frame"
    root.mkdir()
    src = root / "program.cairo"
    src.write_text("""#[inline(never)]
fn copy(mut src: Span<felt252>, mut dst: Array<felt252>) -> Array<felt252> {
    match src.pop_front() {
        Some(x) => {
            dst.append(*x);
            copy(src, dst)
        },
        None => dst,
    }
}
fn main(n: felt252) -> felt252 {
    let mut data = array![];
    if n != 0 {
        data.append(n);
        data.append(n + 1);
        data.append(n + 7);
    }
    let result = copy(data.span(), array![5]);
    let mut total = 0;
    for x in result { total += x; }
    total
}
""")
    base, o1, before, after, result, proof = [root / n for n in
        ("base", "o1", "base.ir", "o1.ir", "o2.ir", "o2.cert")]
    invoke(args.oracle, "compile", src, "--no-gas", "-o", base)
    if propose(args.opt, "loop", base, o1) is None:
        raise ValueError("no loop in the deferred frame example")
    for source, ir in ((base, before), (o1, after)):
        invoke(args.runner, "casm", source, "-o", ir)
    invoke(args.check, "o1-loop", before, after)
    if not rewrite(args.hc, args.opt, args.check, "o2", o1, after, result, proof, args.target):
        raise ValueError("no o2 rewrite of the deferred frame example")
    invoke(args.check, "casm-o2", after, result, proof)
    used = [x["function"] for x in json.loads(proof.read_bytes())["loops"]
            if x["applied"] and x["witness"].get("deferred_frame")]
    if not any(f.endswith("::copy") for f in used):
        raise ValueError("deferred-frame regression did not optimize copy")
    for n in (0, 1, 9, 2**200 + 7):
        a = json.loads(invoke(args.runner, "run", base, "--arg", str(n)))
        b = json.loads(invoke(args.runner, "run", o1, "--casm", result, "--arg", str(n)))
        expected = [str(5 if n == 0 else 13 + 3*n)]
        if (a["status"] != "success" or a["values"] != expected
                or any(a[k] != b[k] for k in ("status", "values", "builtins", "gas_counter"))
                or a["steps"] <= b["steps"] or a["memory_holes"] < b["memory_holes"]):
            raise ValueError(f"deferred frame changed output or failed to improve n={n}")
    original = result.read_bytes()
    for i in (2, 5):
        mutated = json.loads(original)
        start = next(f["entry"] for f in mutated["functions"] if f["name"].endswith("::copy"))
        pc = next(j for j, ins in enumerate(mutated["instructions"]) if ins["pc"] == start) + i
        # First return push (empty), then first frame push (nonempty).
        source = mutated["instructions"][pc]["body"]["AssertEq"]["b"]["Deref"]
        source["offset"] += 1
        altered = root / "altered.ir"
        altered.write_text(json.dumps(mutated))
        invoke(args.check, "casm-o2", after, altered, proof, success=False)
    print("deferred frame: 4 faster VM pairs including zero, 2 entry-path alterations rejected")


def check_proposals(args, work):
    # Seed 1000 used to lose a carried value across a call with unknown AP
    # change. Seed 1032 has different references reaching a common merge.
    for seed in (1000, 1032):
        loc = work / str(seed)
        loc.mkdir()
        src = loc / "program.cairo"
        src.write_bytes(invoke(sys.executable, "-I", ROOT / "hs/hc-opt/test/fuzz/o2fuzz.py", "--print", str(seed)))
        base, out = loc / "base", loc / "candidate"
        invoke(args.oracle, "compile", src, "--no-gas", "-o", base)
        report = sierra_rules(args.opt, base, out, True, "stores")
        if seed == 1000 and not any(loop["applied"] for loop in report["loops"]):
            raise ValueError("failed to retain independent loop")
        invoke(args.runner, "casm", out, "-o", loc / "lowered")
        for n in (0, 1, 6, 35):
            a, b = [json.loads(invoke(args.runner, "run", p, "--arg", str(n))) for p in (base, out)]
            if any(a[k] != b[k] for k in ("values", "status", "builtins")):
                raise ValueError(f"invalid O1 recovery for seed {seed} at n={n}")
    # A dictionary needs an implicit GasBuiltin in *both* modes.
    # Only the automatically metered build has withdrawal barriers
    # around recursion and a well-founded wallet calculation.
    source = ROOT / "bench/programs/dict_heavy/program.cairo"
    base, out = work / "dict.base", work / "dict.candidate"
    invoke(args.oracle, "compile", source, "--no-gas", "-o", base)
    report = propose(args.opt, "loop", base, out)["report"]
    if report["gas_relation"] != "unmetered" or not any(x["applied"] for x in report["loops"]):
        raise ValueError("O1 did not use AP-only validation on implicit gas")
    a, b = [json.loads(invoke(args.runner, "run", p)) for p in (base, out)]
    if any(a[k] != b[k] for k in ("status", "values", "gas_counter", "builtins")):
        raise ValueError("unmetered dictionary rewrite changed the VM output")
    invoke(args.opt, "make", "loop", base, "--no-gas", "--allow-metered", success=False)
    invoke(args.oracle, "compile", source, "-o", base)
    for flags in (["--no-gas"], []):
        invoke(args.opt, "make", "loop", base, *flags, success=False)
    print("O1 recovery: AP, merge and implicit GasBuiltin regressions pass, three gas modes refused")


def check_causes(args, work, env):
    """A refused source comes with the reason and the next step, and not only with the name of a file."""
    source = work / "cause.cairo"
    source.write_text((ROOT / "bench/o1/workloads/felt_loop.cairo").read_text())
    changed = work / "changed.cairo"
    changed.write_text(source.read_text() + "fn unused_but_there() -> felt252 { 5 }\n")
    trusted = work / "cause-no-gas.sierra.json"
    invoke(args.oracle, "compile", source, "--no-gas", "-o", trusted)
    target = ["--target-cairo", args.target]
    bundle = work / "cause"
    invoke(args.hc, "optimize", source, "-o", bundle, *target, "--no-gas", "--frontend", "upstream", env=env)
    invoke(args.hc, "verify", bundle, "--against", source, *target, "--no-gas", "--frontend", "upstream", env=env)
    sierra, costs, metered = work / "cause.sierra.json", work / "cause.costs.json", work / "cause-metered"
    invoke(args.oracle, "compile", source, "-o", sierra)
    invoke(args.oracle, "gas-costs", sierra, "-o", costs)
    invoke(args.hc, "optimize", sierra, "-o", metered, *target, "--sierra", "--preserve-gas", "--costs", costs, env=env)
    empty = work / "cause-empty"
    shutil.copytree(bundle, empty)
    (empty / "base.sierra.json").unlink()
    for folder, against, flags, reason, step in (
            (bundle, source, ["--no-gas"], "made with --frontend upstream", "add --frontend upstream"),
            (metered, trusted, ["--no-gas", "--sierra"], "made with --preserve-gas --costs FILE and not with --no-gas",
             "the options of hc optimize: --preserve-gas"),
            (bundle, changed, ["--no-gas", "--frontend", "upstream"], "compiles to another program",
             "make a new bundle"),
            (empty, source, ["--no-gas", "--frontend", "upstream"], "has no base.sierra.json", "again with hc optimize")):
        done = subprocess.run([args.hc, "verify", folder, "--against", against, *target, *flags], env=env,
                              capture_output=True, text=True, timeout=120)
        if done.returncode != 1 or not all(
                part in done.stderr for part in ("refused: ", reason, "\nnext: ", step, "\ncode: other-input\n")):
            raise ValueError(f"no cause for {folder.name} against {against.name} with {flags}: {done}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    names = ["hc", "oracle", "hs", "check", "runner", "opt"]
    for name in names:
        parser.add_argument(name, type=lambda p: Path(p).resolve())
    parser.add_argument("--full", action="store_true", help="include the entire unmetered corpus")
    parser.add_argument("--jobs", type=int, default=int(os.getenv("HC_CHECK_JOBS", "4")))
    parser.add_argument("--corpus", type=Path, help="verify and use a materialized copy of the release corpus")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    args.target = cairo_target(args.runner, args.oracle)
    args.corpus = args.corpus or CORPUS
    verify_corpus(args.corpus)
    env = dict(os.environ, O2_RUN=str(args.runner))
    env.update({"HC_" + key.upper(): str(getattr(args, key)) for key in names if key not in ("hc", "runner")})
    cases = {name: ROOT / f"bench/o1/workloads/{name}.cairo" for name in LOOPS}

    for source in sorted(args.corpus.glob("*/program.cairo")):
        name = source.parent.name
        # This program explicitly requires a metered API. The native gate
        # verifies the paired unmetered refusal.
        if name != "boxed_enum_gas" and (args.full or name in QUICK):
            cases[name] = source
    if missing := QUICK.difference(cases):
        raise ValueError(f"missing corpus programs {sorted(missing)}")
    with tempfile.TemporaryDirectory(prefix="hc-optimized-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        work = Path(tmp)
        futures = {f"{mode}/{name}": pool.submit(compare, args, work, env, mode, name, source)
                   for name, source in cases.items() for mode in ("native", "upstream")}
        rows = {key: future.result() for key, future in futures.items()}
        # The source policy must be repeatable without replacing the native
        # Sierra with an upstream document bearing different declaration IDs.
        compiled = work / "compared"
        src = cases["felt_loop"]
        both = ["--target-cairo", args.target, "--frontend", "compare", "--no-gas",
                "--require-complete", "--require-rewrite"]
        result = invoke(args.hc, "optimize", "--json", src, "-o", compiled, *both, env=env)
        replay = [args.hc, "verify", "--json", compiled, "--against", src, *both]
        if result != invoke(*replay, env=env):
            raise ValueError("compared front ends changed on replay")
        invoke(*replay, env=dict(env, HC_ORACLE="/disabled/compare"), success=False)
        reject_changes(args.hc, env, work, args.target)
        check_causes(args, work, env)
        check_proposals(args, work)
        check_deferred_frame(args, work)
        check_second_order(args, work, env)
        check_merge_bundle(args, work, env)
        check_ledger_bundle(args, work, env)
        check_wide_bundle(args, work, env)
        check_superopt(args, work, env)
        check_product_bundle(args, work, env)
        check_portfolio(args, work, env)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(rows, sort_keys=True, indent=2) + "\n")
    samples = sum(len(r.get("samples", [])) for r in rows.values())
    passes = Counter(stage for r in rows.values() for stage in r["rewrites"])
    print(f"checked builds: {len(rows)} verified, {samples} VM comparisons, accepted rewrites {dict(passes)}")


if __name__ == "__main__":
    main()
