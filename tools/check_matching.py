"""Check block-level Lowered programs against Sierra with relocation witnesses.

Compile every corpus program with the native compiler, produce a witness, and require that both
`LirSierra.check` and the relocation checker accept the pair (docs/spec/22-simulation.md section
22.9). Then forge the witness and the Sierra program in every accepted pair, and replay the
program forgeries of check_lir.py. Without gas metering, also run `certify`, which combines the
semantic gate with the witness, and compare the control program with the one proved in Lean. This
suite is not part of `make check` and changes no receipt.

`--suite chain` compiles the same Sierra on to CASM with both backends and reports, for every corpus
program and route, which claim from Lowered to CASM follows from `Target/Pass.lean`. The result is
compared with tools/pass_chain.json. Use --update after a reviewed change.
"""

from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION  # noqa: E402
import check_lir  # noqa: E402
from check_lir import data, inventory, require, run, sha  # noqa: E402

# The source of `ControlsCompiled`.
CONTROL = b"""#[inline(never)]
fn pick(a: felt252, b: felt252) -> felt252 { if a == 0 { a + b } else { a - b } }
fn main(a: felt252, b: felt252) -> felt252 { pick(a, b) + pick(b, a) }
"""
# These change the blocks and the Sierra program alike, so one still translates the other. What they
# break is typing, linearity or stack placement of both. LirSierra.check refuses them. Relocation
# makes no claim about those properties, and a run that depends on them fails `Defined`.
CHANGED_ALIKE = {
    "field_add/alias-both", "field_add/leak-both", "field_add/forge-rename",
    "felt_arith/wrong-return-arity", "match_enum/wrong-layout-match_enum",
    "match_enum/wrong-call-arity", "loop_sum/narrow-inferred-range",
    "loop_sum/checked-range-token", "recursion_fib/forge-enable_ap_tracking",
    "panic_path/wrong-layout-panic_path", "bounded_guarantees/wrong-token-range",
}
# Each of these must be exercised at least once.
FORGERIES = {
    "format", "no-entries", "missing-entry", "wrong-entry", "dangling", "self-loop", "missing-arm",
    "swapped-arms", "flat-target-rank", "flat-source-rank", "idle-claim", "false-move",
    "wrong-resume", "forgotten-variable", "invented-variable", "crossed-variables",
    "wrong-statement", "target-operation", "target-operands", "target-results", "target-branch",
    "target-jump", "target-return", "target-callee", "target-parameters", "target-entry",
}


def examine(folders, *flags):
    """One Lean process for all folders."""
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "../tools/check_matching.lean", *flags, *map(str, folders)],
        cwd=REPO / "checker", capture_output=True, text=True, timeout=3600, env=os.environ)
    require(result.returncode == 0, f"check_matching.lean: {result.stderr[-800:] or result.stdout[-800:]}")
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    require(len(rows) == len(folders), "missing verdict")
    return rows


def compile_all(args, names, mode, work):
    """Native artifacts of each program. A refused compilation has to leave no files."""
    result = {}
    for name in names:
        folder = work / f"{mode}-{name}"
        folder.mkdir()
        source = folder / "program.cairo"
        source.write_bytes(names[name])
        lir, sierra, cert = (folder / f"{k}.json" for k in ("lir", "sierra", "cert"))
        cmd = [args.hs, "compile-cairo", source, "-o", sierra, "--frontend", "native", "--lir", lir,
               "--lir-cert", cert, "--target-cairo", UPSTREAM_VERSION,
               *([] if mode == "metered" else ["--no-gas", "--casm", folder / "casm.json",
                                               "--cert-v1", folder / "casm-cert.json"])]
        if name == "boxed_enum_gas" and mode == "unmetered":
            run(*cmd, reject=True, native=True)
            continue
        run(*cmd, native=True)
        result[name] = folder
    return result


def named(x):
    """A Sierra document with declarations referred to by name. The two compilers number them differently."""
    if isinstance(x, list):
        return [named(y) for y in x]
    if not isinstance(x, dict):
        return x
    if x.keys() == {"id", "debug_name"} and x["debug_name"] is not None and isinstance(x["id"], int):
        return x["debug_name"]
    return {k: named(y) for k, y in x.items()}


def check_chain(args, names):
    """Which programs have one claim from native Lowered blocks to CASM, on each route."""
    result, same = {}, []
    with tempfile.TemporaryDirectory(prefix="hc-chain-") as tmp:
        folders = compile_all(args, names, "metered", Path(tmp))
        for name, folder in folders.items():
            sierra = folder / "sierra.json"
            run(args.oracle, "gas-costs", sierra, "-o", folder / "costs.json")
            for route, tool in (("rust", [args.rust, "compile"]), ("haskell", [args.hs, "compile-sierra"])):
                run(*tool, sierra, "-o", folder / f"{route}.casm.json", "--cert-v1", folder / f"{route}.cert.json",
                    "--claims", "registry", "--target-cairo", UPSTREAM_VERSION)
            corpus = REPO / f"build/targets/{UPSTREAM_VERSION}/corpus/{name}/program.sierra.json"
            if named(json.loads(sierra.read_bytes())) == named(json.loads(corpus.read_bytes())):
                same.append(name)
        for name, row in zip(folders, examine(folders.values(), "--chain")):
            print(name, json.dumps(row), file=sys.stderr)
            require(row["witness"], f"{name}: witness refused")
            result[name] = {route: row[route]["segment"] for route in ("rust", "haskell")}
    record = REPO / "tools/pass_chain.json"
    if args.update:
        record.write_text(json.dumps(result, indent=1, sort_keys=True) + "\n")
    print(json.dumps({"programs": len(result), "witnesses": len(result), "same_sierra_as_corpus_up_to_ids": len(same),
                      **{route: dict(sorted(Counter(x[route] for x in result.values()).items()))
                         for route in ("rust", "haskell")}}, indent=1))
    expected = json.loads(record.read_bytes())
    wrong = [f"{n}: {result.get(n)}, recorded {expected.get(n)}" for n in sorted(expected.keys() | result.keys())
             if result.get(n) != expected.get(n)]
    require(not wrong, "\n".join(["the chain differs from tools/pass_chain.json", *wrong]))


def check_control(args, work):
    """The Lean control must still be what the compiler produces."""
    folder = compile_all(args, {"pick": CONTROL}, "unmetered", work)["pick"]
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "../tools/check_matching.lean", "--control", folder],
        cwd=REPO / "checker", capture_output=True, text=True, timeout=600, env=os.environ)
    require(result.returncode == 0, f"control program: {result.stderr[-800:] or result.stdout[-800:]}")


def program_forgeries(case, folder, work):
    """The pairs that check_lir.py refuses, except those that only touch its certificate."""
    lir, sierra, cert = (json.loads((folder / f"{k}.json").read_bytes()) for k in ("lir", "sierra", "cert"))
    docs = [lir, sierra, cert]
    pairs = []
    for label, index, keys, value in check_lir.mutations(case, *docs):
        if index < 2:
            bad = list(docs)
            bad[index] = check_lir.mutate(bad[index], keys, value)
            pairs.append((label, bad[0], bad[1], cert))
    pairs += [(label, s, t, cert) for label, s, t, _ in check_lir.joint_mutations(case, *docs)]
    pairs += [(label, s, t, c) for label, s, t, c, _ in check_lir.placement_mutation(case, *docs)]
    for i, (label, s, t, c) in enumerate(pairs):
        out = work / f"forged-{folder.name}-{i}"
        out.mkdir()
        raw = data(s), data(t)
        (out / "lir.json").write_bytes(raw[0])
        (out / "sierra.json").write_bytes(raw[1])
        (out / "cert.json").write_bytes(data(dict(c, lir_sha256=sha(raw[0]), sierra_sha256=sha(raw[1]))))
        yield f"{case}/{label}", out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hs", required=True, type=Path)
    parser.add_argument("--suite", choices=["focused", "corpus", "chain"], default="focused")
    parser.add_argument("--oracle", type=Path, default=REPO / "rs/target/release/hc-oracle")
    parser.add_argument("--rust", type=Path, default=REPO / "rs/target/release/hc")
    parser.add_argument("--update", action="store_true", help="with --suite chain, rewrite tools/pass_chain.json")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    args.hs = args.hs.resolve()
    sources = inventory(UPSTREAM_VERSION)
    if args.suite == "chain":
        corpus = REPO / f"build/targets/{UPSTREAM_VERSION}/corpus"
        return check_chain(args, {n: x for n, x in sources.items() if (corpus / n).is_dir()})
    names = {n: sources[n] for n in (check_lir.FOCUS if args.suite == "focused" else sorted(sources))}
    failures, seen, totals, rows, digest = [], Counter(), Counter(), [], sha256()
    with tempfile.TemporaryDirectory(prefix="hc-matching-") as tmp:
        work = Path(tmp)
        check_control(args, work)
        for mode in ("metered", "unmetered"):
            folders = compile_all(args, names, mode, work)
            for (name, folder), row in zip(folders.items(), examine(folders.values())):
                row.pop("dir")
                rows.append({"program": name, "mode": mode, **row})
                if row["replay"] != "accepted" or row.get("refusals") != [] or row["wrong"]:
                    failures.append(f"{name} {mode}: {row}")
                    continue
                seen.update(row["refused"])
                totals.update({k: row[k] for k in ("rows", "nodes", "live", "still", "calls",
                                               "exported", "micros")})
                totals["programs"] += 1
                if verdict := row.get("certified"):
                    totals["certified" if verdict == "yes" else "gate_refused"] += 1
                    if verdict != "yes" and not verdict.startswith("OBL-SEMANTIC"):
                        failures.append(f"{name} {mode}: certify: {verdict}")
                for k in ("lir", "sierra"):
                    digest.update((folder / f"{k}.json").read_bytes())
            forged = [f for name in check_lir.FOCUS if name in folders
                      for f in program_forgeries(name, folders[name], work)]
            for (label, _), row in zip(forged, examine([f for _, f in forged], "--verdicts")):
                if row["replay"] == "accepted":
                    failures.append(f"{label} {mode}: accepted by LirSierra.check")
                kind = next((k for k in ("unreadable", "unproduced") if k in row), None)
                accepted = kind is None and not row["refusals"]
                totals["forged_" + (kind or ("changed_alike" if accepted else "refused"))] += 1
                if accepted != (label in CHANGED_ALIKE):
                    failures.append(f"{label} {mode}: {'accepted' if accepted else 'refused'}, "
                                    f"LirSierra says {row['replay'][:120]!r}")
    if not totals["certified"]:
        failures.append("no program was certified")
    if missing := sorted(FORGERIES - seen.keys()):
        failures.append(f"never exercised: {missing}")
    report = {"target": UPSTREAM_VERSION, "suite": args.suite, "totals": dict(sorted(totals.items())),
              "forgeries": dict(sorted(seen.items())), "inputs_sha256": digest.hexdigest()}
    print(json.dumps(report, indent=1))
    if args.report:
        args.report.write_text(json.dumps({**report, "programs": rows}, indent=1) + "\n")
    require(not failures, "\n".join([f"{len(failures)} failures", *failures[:40]]))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
        sys.exit(str(exc))
