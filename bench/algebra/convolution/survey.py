"""Necessary ABI condition for whole-call substitution on pinned contract traces."""
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CONTRACTS = HERE.parents[1] / "contracts"
sys.path[:0] = [str(HERE), str(CONTRACTS)]
from clob_cases import workloads  # noqa: E402
from run import SIZES, oracle  # noqa: E402
from workloads import WORKLOADS, step, text  # noqa: E402


def scan():
    # A matched observation is a candidate for review, never an authority to rewrite.
    sources = {**WORKLOADS, **workloads(step, text)}
    for family in ("ekubo", "clob", "ecosystem"):
        report = json.loads((CONTRACTS / f"{family}-repriced.json").read_bytes())
        for name, entry in report["contracts"].items():
            calls = entry["calls"]
            _, inputs = sources[name]
            if [c["name"] for c in calls] != [c["name"] for c in inputs]:
                raise ValueError(f"workload drift in {name}")
            successes = shapes = 0
            matches = []
            for j, (args, result) in enumerate(zip(inputs, calls)):
                if result["status"] != "success":
                    continue
                successes += 1
                n = len(result["values"])
                if n not in SIZES or len(args["calldata"]) != 2*n:
                    continue
                shapes += 1
                data = [int(str(x), 0) for x in args["calldata"]]
                if oracle(n, data[:n], data[n:]) == list(map(int, result["values"])):
                    matches.append(j)
            yield dict(contract=name, calls=len(calls), successes=successes, shapes=shapes,
                       matches=matches, recorded_steps=sum(c["steps"][0] for c in calls))


def source_screen():
    """Conservative discovery aid, no claim of completeness for inlined operations."""
    root = HERE.parents[2]
    paths = subprocess.check_output(["git", "ls-files", "*.cairo"], cwd=root, text=True).splitlines()
    names = re.compile(r"convol|butterfl|(?:^|_)(?:i?fft|i?ntt)(?:$|_)|cyclic|root_of_unity|twiddle", re.I)
    functions = re.compile(r"\bfn\s+(\w+)\s*\(([^()]*)\)\s*->\s*\(([^()]*)\)")
    identifiers, signatures = [], []
    for path in paths:
        text = (root / path).read_text()
        if any(names.search(s) for s in re.findall(r"\w+", text)):
            identifiers.append(path)
        for name, args, rets in functions.findall(text):
            n = rets.count("felt252")
            if n in SIZES and args.count("felt252") == 2*n:
                signatures.append([path, name])
    return dict(files=len(paths), benchmarks=sum(p.startswith("bench/") for p in paths),
                named_candidates=identifiers, tuple_candidates=signatures)


if __name__ == "__main__":
    print(json.dumps(dict(calls=list(scan()), sources=source_screen()), indent=2))
