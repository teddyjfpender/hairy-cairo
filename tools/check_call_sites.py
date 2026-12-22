#!/usr/bin/env python3
"""Check the meaning of direct calls on compiled programs.

Lean resolves the evidence at every function_call, then replays the calls of
sampled executions with all premises. The executions proposed here are not
trusted. They contain recursion, mutual recursion and calls that panic.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from outcome_image import Arithmetic, RC, RET  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "build/targets/2.22.0/corpus"
GAS = [2**40]
# Function index, arguments, returned group at the outermost call of each run.
# The second run of recursion_fib runs out of gas inside the recursion.
RUNS = {
    "recursion_fib": [(0, [[RC], GAS, [5]]), (0, [[RC], [12000], [5]])],
    "mutual_recursion": [(0, [[RC], GAS, [4]]), (1, [[RC], GAS, [3]])],
    "u32_math": [(0, [[RC], [1], [2]]), (0, [[RC], [1000], [1]])],
}


class Recorder(Arithmetic):
    """Record each call together with the number of steps of its callee."""

    def record(self, index, sites):
        calls, open_calls, steps = [], [], 0
        while not (self.fp == self.frame and self.read(self.pc) == RET):
            if steps > 3000 or self.ap >= RC:
                raise ValueError(f"execution {index} is too long")
            if self.pc in sites:
                open_calls.append(dict(site=sites[self.pc], pc=self.pc, ap=self.ap, fp=self.fp, start=steps + 1))
            elif self.read(self.pc) == RET and open_calls and self.fp == open_calls[-1]["ap"] + 2:
                done = open_calls.pop()
                calls.append(dict(done, steps=steps - done.pop("start")))
            self.step()
            steps += 1
        if open_calls:
            raise ValueError("open call at the end")
        return dict(cells=sorted(self.mem.items()), calls=calls)


def run(*argv):
    result = subprocess.run([str(x) for x in argv], capture_output=True, text=True, timeout=600)
    if result.returncode:
        raise ValueError(f"{argv[1]} failed\n{result.stdout[-600:]}{result.stderr[:900]}")
    return result.stdout


def lean(*argv):
    result = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true", "--run",
                             "../tools/check_call_sites.lean", *map(str, argv)],
                            cwd=ROOT / "checker", capture_output=True, text=True, timeout=600)
    if result.returncode:
        raise ValueError(result.stdout[-600:] + result.stderr[:900])
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("--corpus", type=Path, default=CORPUS)
    parser.add_argument("--all", action="store_true", help="also resolve the evidence of every other corpus program")
    args = parser.parse_args()
    names = sorted(p.parent.name for p in args.corpus.glob("*/program.sierra.json")) if args.all else []
    total = observed = 0
    with tempfile.TemporaryDirectory(prefix="hc-calls-") as directory:
        for name in [*RUNS, *(n for n in names if n not in RUNS)]:
            base, work = args.corpus / name, Path(directory) / name
            work.mkdir()
            si, casm = base / "program.sierra.json", base / "program.casm.json"
            files = [work / "cert.json", work / "meta.json", work / "costs.json"]
            for path, kind in zip(files, (("cert", "--claims", "registry"), ("gas-meta",), ("gas-costs",)), strict=True):
                run(args.oracle.resolve(), kind[0], si, *kind[1:], "-o", path)
            extra = []
            if name in RUNS:
                code, cert = json.loads(casm.read_bytes()), json.loads(files[0].read_bytes())
                sites = {row["pc"] + 1: i for i, row in enumerate(cert["statements"]) if row["impl"] == "function_call"}
                trials = [Recorder(code, cert["functions"][i]["entry_pc"], xs).record(i, sites) for i, xs in RUNS[name]]
                extra = [work / "runs.json"]
                extra[0].write_text(json.dumps(trials))
            out = lean(si, casm, *files, *extra).splitlines()
            words = out[0].split()
            if words[0] != "hc-call/returned/v1" or words[1] != words[3]:
                raise ValueError(f"{name}: {out[0]}")
            total += int(words[1])
            calls = [line for line in out if line.startswith("call ")]
            observed += len(calls)
            if extra and len(calls) != sum(len(t["calls"]) for t in trials):
                raise ValueError(f"{name}: unreplayed call")
            if extra:
                print(f"{name}: {words[1]} call sites, {len(calls)} replayed calls")
                deepest = max(calls, key=lambda x: int(x.split()[5]))
                print("  " + deepest)
                if name == "recursion_fib" and not any(int(x.split()[7]) >= 2 for x in calls):
                    raise ValueError("no nested recursion was replayed")
                if name == "recursion_fib":
                    # A variant tag of 1 is the panic arm of PanicResult.
                    panics = [x for x in calls if json.loads(x.split(" → ")[1])[-1][0] == 1]
                    if not panics:
                        raise ValueError("no panicking call was replayed")
                    print("  " + panics[-1])
    print(f"Resolved {total} function_call sites and replayed {observed} returned calls with every premise.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        raise SystemExit(f"[OBL-CALL] {error}") from None
