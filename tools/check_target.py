"""Measure the target classes on the corpus and test accepted runs.

For each corpus program and compiler route this makes memory images and calls
check_target.lean. One image per input is a correct execution. The others come
from a prover that lies: it changes the output of one hint and then fills the
remaining cells so that every instruction still holds. Lean decides which images
are accepted runs and compares what they show with the Sierra evaluator.

Nothing here is trusted. Needs the artifacts of `make conform`.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import charged_image  # noqa: E402
import charged_network_image  # noqa: E402
from construct_entries import inhabit  # noqa: E402
import outcome_image  # noqa: E402
from outcome_image import Arithmetic, K, P  # noqa: E402
from stone_image import RET, require  # noqa: E402
import typed_image  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "build/targets/2.22.0/corpus"
ARTIFACTS = ROOT / "build/conform/differential"
CHECKER = ROOT / "checker"
ROUTES = ("rust", "haskell")
LIES = (1, -1, K)
MAX_LIES = 24
IMPOSSIBLE = (ValueError, KeyError, ZeroDivisionError, OverflowError)


class Prover(Arithmetic):
    """Execute hints, and lie about the first output of hint number `lie[0]`."""

    def __init__(self, *args, lie=None):
        super().__init__(*args)
        self.lie, self.count = lie, 0

    def hint(self, hint):
        before = set(self.mem)
        if self.lie is None or self.lie[0] != self.count:
            super().hint(hint)
        else:
            honest = self.mem
            self.mem = dict(honest)
            super().hint(hint)
            new = [a for a in self.mem if a not in before]
            require(new, "no output to change")
            self.mem[new[0]] = (self.mem[new[0]] + self.lie[1]) % P
        self.count += 1

    def finish(self):
        for _ in range(5000):
            if self.fp == self.frame and self.read(self.pc) == RET:
                self.write(self.frame - 2, self.ap, self.ap)
                return sorted(self.mem.items())
            self.step()
        raise ValueError("too long")


def inputs(name, route, sierra, widths):
    """Reviewed inputs where a table has them, and one input per function."""
    if name in charged_image.PROGRAMS:
        yield from charged_image.cases(name)
    elif name in charged_network_image.INPUTS:
        for i, args, _, _ in charged_network_image.examples(name, route == "haskell"):
            yield i, args
    else:
        for table in (typed_image.cases, lambda n: outcome_image.cases(n, len(sierra["funcs"]))):
            try:
                yield from table(name)
            except (KeyError, ValueError):
                pass
    types = {d["id"]["id"]: d["long_id"] for d in sierra["type_declarations"]}
    for i, f in enumerate(sierra["funcs"]):
        try:
            yield i, [inhabit(types, widths, t) for t in f["signature"]["param_types"]]
        except IMPOSSIBLE:
            pass


def base(sierra, function, args):
    """The first cell of the range-check segment, as this input fixes it."""
    names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in sierra["type_declarations"]}
    for t, v in zip(function["signature"]["param_types"], args, strict=True):
        if names[t["id"]] == "RangeCheck":
            return v[0]
    return outcome_image.RC


def images(name, route, checker):
    source = CORPUS / name / "program.sierra.json"
    sierra = json.loads(source.read_bytes())
    casm = json.loads((ARTIFACTS / f"{name}.{route}.casm.json").read_bytes())
    entries = json.loads((ARTIFACTS / f"{name}.{route}.cert.json").read_bytes())["functions"]
    out = subprocess.run([checker, "type-sizes", source], capture_output=True, check=True, timeout=120)
    widths = json.loads(out.stdout)
    rows, seen = [], set()
    for i, args in inputs(name, route, sierra, widths):
        key = json.dumps([i, args])
        if key in seen:
            continue
        seen.add(key)
        entry = entries[i]["entry_pc"]
        rc = base(sierra, sierra["funcs"][i], args)

        def run(lie):
            m = Prover(casm, entry, args, lie=lie)
            return dict(index=i, rc=rc, honest=lie is None, args=args, cells=m.finish()), m.count

        try:
            row, hints = run(None)
        except IMPOSSIBLE:
            continue
        rows.append(row)
        for k in range(min(hints, MAX_LIES)):
            for change in LIES:
                try:
                    rows.append(run((k, change))[0])
                except IMPOSSIBLE:
                    # The instructions already contradict this value.
                    pass
    return rows, len(sierra["funcs"])


def check(job):
    name, route, options = job
    member = f"{ARTIFACTS / name}.{route}"
    files = [CORPUS / name / "program.sierra.json", f"{member}.casm.json", f"{member}.cert.json",
             ARTIFACTS / f"{name}.costs.json", CORPUS / name / "run.json"]
    command = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../tools/check_target.lean"]
    env = dict(os.environ, LEAN_NUM_THREADS="1")

    def lean(*more):
        done = subprocess.run([*command, *map(str, files), *more], cwd=CHECKER, env=env, text=True,
                              capture_output=True, timeout=1800)
        if done.returncode:
            raise ValueError(f"{name} {route}: {(done.stderr + done.stdout)[-600:]}")
        return json.loads(done.stdout.strip().splitlines()[-1])

    result = lean()
    if result["class"] != "refused" and options.images:
        with tempfile.TemporaryDirectory() as scratch:
            rows, functions = images(name, route, options.checker)
            path = Path(scratch) / "images.json"
            path.write_text(json.dumps(rows))
            result = lean(str(path))
        result["functions"] = functions
        result["reached"] = len({x["index"] for x in rows if x["honest"]})
    return name, route, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", nargs="*")
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("HC_CHECK_JOBS", "2")))
    parser.add_argument("--no-images", dest="images", action="store_false")
    parser.add_argument("--checker", type=Path, default=CHECKER / ".lake/build/bin/hc-check")
    parser.add_argument("--json", type=Path)
    options = parser.parse_args()
    names = options.programs or sorted(p.name for p in CORPUS.iterdir() if p.is_dir())
    require(names, "no corpus")
    results, failures = {}, []
    with ThreadPoolExecutor(options.jobs) as pool:
        for future in [pool.submit(check, (n, r, options)) for n in names for r in ROUTES]:
            try:
                name, route, result = future.result()
                results.setdefault(name, {})[route] = result
                print(name, route, json.dumps(result), file=sys.stderr, flush=True)
            except (ValueError, subprocess.SubprocessError, OSError) as error:
                failures.append(str(error))
                print("FAILED", error, file=sys.stderr, flush=True)
    summary = {}
    for route in ROUTES:
        rows = [r[route] for r in results.values() if route in r]
        tally = Counter()
        for r in rows:
            tally.update(r.get("images", {}))
        summary[route] = dict(programs=len(rows), classes=Counter(r["class"] for r in rows),
                              refused_control=Counter(r["control"] for r in rows if "control" in r),
                              planned=sum(r.get("planned", False) for r in rows),
                              missing=Counter(x for r in rows for x in r.get("missing", ())),
                              images=tally, functions=sum(r.get("functions", 0) for r in rows),
                              reached=sum(r.get("reached", 0) for r in rows))
    text = json.dumps(dict(summary=summary, failures=failures, results=results), indent=1, sort_keys=True)
    if options.json:
        options.json.write_text(text + "\n")
    print(json.dumps(dict(summary=summary, failures=len(failures)), indent=1, sort_keys=True))
    if failures or len(results) != len(names):
        raise SystemExit("target check failed")


if __name__ == "__main__":
    main()
