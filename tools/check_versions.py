"""Test the search over versions of a Cairo program in `hc optimize SOURCE --contract`.

  python3 -I tools/check_versions.py HC HC_ORACLE HC_HS HC_CHECK VM [--all --report FILE]

The front end writes versions of the source, the pinned compiler prices them, and `hc-check` compares
the chosen one with the default output. Both are run on the VM of Cairo 2.22.0 and have to agree, and no
call may cost more. A front end that writes a wrong version, a changed version and changed ranges have
to be refused. `--all` measures the corpus and the benchmark programs instead.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION  # noqa: E402
from check_front_passes import execute, outcome, used  # noqa: E402
from check_native import GAS, LOOPS, Failed, sample_inputs, validate_runner  # noqa: E402
from check_sierra_traces import CORPUS, read, require, save  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
CURVE = ROOT / "bench/front/curve.cairo"
INPUTS = [["0", "3", "5"], ["1", "0", "0"], ["2", "3", "5"], ["9", "7", "1234"], ["40", "999", "123455"],
          ["7", str(2**127), "1"], ["3", "1", str(2**128 - 1)]]
MIXED = """pub fn plain(x: u32) -> u32 { x + 1 }
pub fn hashed(x: felt252) -> felt252 { let (a, _, _) = core::poseidon::hades_permutation(x, 1, 2); a }
"""
# A front end that is right only with its default settings, which give the original.
WRONG = """#!{python} -I
import json, subprocess, sys
p = subprocess.run([{hs!r}, *sys.argv[1:]])
if p.returncode == 0 and "--inline-below" in sys.argv and sys.argv[sys.argv.index("--inline-below") + 1] != "120":
    path = sys.argv[sys.argv.index("-o") + 1]
    doc = json.load(open(path))
    for t in doc["type_declarations"]:
        if t["id"]["debug_name"] == "Const<u128, 3>":
            t["long_id"]["generic_args"][1] = {{"Value": [1, [4]]}}
            open({log!r}, "a").write("changed\\n")
    json.dump(doc, open(path, "w"))
sys.exit(p.returncode)
"""


def tool(args, *flags, status=0, **env):
    names = {"HC_ORACLE": args.oracle, "HC_HS": args.hs, "HC_CHECK": args.checker}
    names = {k: str(v) for k, v in (names | env).items()}
    p = subprocess.run([str(x) for x in (args.hc, *flags)], capture_output=True, text=True, timeout=1800,
                       env=os.environ | names)
    require(p.returncode == status, f"exit status {p.returncode}: {p.stderr[-600:]}")
    return p


def optimize(args, source, out, *flags, **env):
    p = tool(args, "optimize", "--json", source, "-o", out, "--contract", *flags, **env)
    return json.loads(p.stdout), p.stderr


def compare(args, bundle, inputs):
    """Both programs on the VM."""
    rows = []
    for values in inputs:
        old, new = (execute(args.vm, bundle / f"{n}.sierra.json", values, GAS) for n in ("base", "program"))
        require(outcome(old) == outcome(new), f"{bundle.name} {values}: {outcome(old)} and {outcome(new)}")
        require(used(new) <= used(old), f"{bundle.name} {values}: {used(old)} and {used(new)} gas")
        rows.append({"inputs": values, "status": old["status"], "gas": [used(old), used(new)],
                     "steps": [old["steps"], new["steps"]]})
    return rows


def gate(args, work):
    bundle = work / "curve"
    report, log = optimize(args, CURVE, bundle)
    require("front" in report["rewrites"] and "front: kept" in log, f"no version was kept: {report}")
    require("joins" in report["rewrites"], f"no join was split: {report}")
    require([s["rule"] for s in report["steps"]][0] == "front", "the version is not the first step")
    require(report["never_dearer"]["entries"], "no entry points")
    verify = ("verify", "--json", bundle, "--against", CURVE, "--contract")
    tool(args, *verify)
    rows = compare(args, bundle, INPUTS)
    require(sum(r["gas"][1] < r["gas"][0] for r in rows) >= 5, f"too few cheaper calls: {rows}")

    def forge(name, edit):
        path = bundle / name
        kept = path.read_bytes()
        doc = json.loads(kept)
        edit(doc)
        save(path, doc)
        p = tool(args, *verify, status=1)
        path.write_bytes(kept)
        return p.stderr + p.stdout

    def number(doc):
        t = next(t for t in doc["type_declarations"] if t["long_id"]["generic_id"] == "Const"
                 and t["long_id"]["generic_args"][1:] == [{"Value": [1, [3]]}])
        t["long_id"]["generic_args"][1] = {"Value": [1, [4]]}

    def limit(doc):
        doc["functions"][0]["returns"] = None

    def dearer(doc):
        doc["estimated_gas"][1] -= 1

    def exchange(doc):
        """Exchange two results in the last program."""
        names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in doc["libfunc_declarations"]}
        rows = [r["Invocation"] for r in doc["statements"] if "Invocation" in r]
        add = next(r for r in rows if names[r["libfunc_id"]["id"]] == "u128_overflowing_add")
        add["branches"][0]["results"].reverse()

    refused = [forge("front.sierra.json", number), forge("program.sierra.json", exchange),
               forge("base.facts.json", limit), forge("manifest.json", dearer)]
    require(all(refused), "a forgery without a reason")
    # Facts are only for estimates, but a bundle still has to hold the ones of its source.
    require("base.facts.json" in refused[2], refused[2])

    # The report names the entry points that the comparison leaves out, and so does the replay.
    require(report["not_compared"] == [], f"left out: {report['not_compared']}")
    mixed = work / "mixed.cairo"
    mixed.write_text(MIXED)
    report, log = optimize(args, mixed, work / "mixed")
    require(len(report["never_dearer"]["entries"]) == 1, f"compared: {report['never_dearer']}")
    require(report["not_compared"] == ["mixed::mixed::hashed"] and "not compared: mixed::mixed::hashed" in log, str(report))
    replay = tool(args, "verify", "--json", work / "mixed", "--against", mixed, "--contract")
    require(json.loads(replay.stdout)["not_compared"] == report["not_compared"], replay.stdout)

    # The checker refuses versions that compute something else. Nothing wrong gets into the result.
    record = work / "wrong.log"
    bad = work / "wrong.tool"
    bad.write_text(WRONG.format(python=sys.executable, hs=str(args.hs), log=str(record)))
    bad.chmod(0o700)
    report, log = optimize(args, CURVE, work / "wrong", "--rules", "front", HC_HS=bad)
    require(record.read_text().count("changed") >= 2, "the wrong front end changed nothing")
    require(log.count("front: refused") >= 2, f"no wrong version was refused: {log}")
    compare(args, work / "wrong", INPUTS)
    # Without the comparison there is no version, since nothing else covers it.
    report, _ = optimize(args, CURVE, work / "unchecked", "--allow-dearer")
    require("front" not in report["rewrites"], "an unchecked version")
    cheaper = [r["gas"] for r in rows]
    print(f"Versions of a Cairo program: {len(rows)} calls agree with Cairo {UPSTREAM_VERSION}, gas "
          f"{sum(a for a, _ in cheaper)} to {sum(b for _, b in cheaper)}, "
          f"{len(refused) + log.count('front: refused')} wrong versions and bundles refused.")


def measure(args, item, work):
    name, source, inputs = item
    row = {}
    for kind, flags in (("front", ["--rules", "front"]), ("all", [])):
        out = work / name.replace("/", "-") / kind
        out.parent.mkdir(exist_ok=True)
        try:
            report, log = optimize(args, source, out, *flags)
            line = [x for x in log.splitlines() if x.startswith("front: ") and "different programs" in x]
            row[kind] = {"rewrites": report["rewrites"], "words": report["words"],
                         "estimated_gas": report["estimated_gas"], "entries": len(report["never_dearer"]["entries"]),
                         "search": line[0].removeprefix("front: "),
                         "refused": log.count("front: refused"), "calls": compare(args, out, inputs)}
        except (ValueError, Failed, subprocess.TimeoutExpired) as error:
            row[kind] = {"error": " ".join(str(error).split())[-300:]}
    print(name, json.dumps({k: v.get("error") or [v["estimated_gas"], v["rewrites"]] for k, v in row.items()}),
          file=sys.stderr, flush=True)
    return name, row


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for binary in ("hc", "oracle", "hs", "checker", "vm"):
        parser.add_argument(binary, type=lambda p: Path(p).resolve(strict=True))
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--jobs", type=int, default=int(os.getenv("HC_CHECK_JOBS", "2")))
    args = parser.parse_args()
    validate_runner(args.vm, UPSTREAM_VERSION)
    with tempfile.TemporaryDirectory(prefix="hc-versions-") as tmp:
        work = Path(tmp)
        if not args.all:
            gate(args, work)
            return
        cases = [("curve", CURVE, INPUTS)]
        cases += [("corpus/" + p.parent.name, p, [[]]) for p in sorted(CORPUS.glob("*/program.cairo"))]
        cases += [("o1/" + n, ROOT / f"bench/o1/workloads/{n}.cairo", sample_inputs("o1/" + n)) for n in sorted(LOOPS)]
        with ThreadPoolExecutor(args.jobs) as pool:
            rows = dict(pool.map(lambda c: measure(args, c, work), cases))
    if args.report:
        args.report.write_text(json.dumps({"format": "hc-versions/v1", "cairo": UPSTREAM_VERSION,
                                           "programs": rows}, indent=1, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
