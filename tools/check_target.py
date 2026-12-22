"""Measure the target classes on the corpus and test accepted runs.

For each corpus program and compiler route this makes memory images and calls
check_target.lean. One image per input is a correct execution. The others come
from a prover that lies: it changes the output of one hint and then fills the
remaining cells so that every instruction still holds. Lean decides which images
are accepted runs and compares what they show with the Sierra evaluator.

Two further tests use the pinned 2.22.0 implementation:

- Lean executes its reference prover on calls that the 2.22.0 runner has made,
  for every function of a planned program, and compares results, panic words
  and the number of range checks.
- Each program of a class is compiled again in two variants: under another crate
  name, and with one more function that nobody calls. A general class would keep
  both, so every program that leaves its class is reported.

tools/target_classes.json records the result for each program. A full run
fails if anything differs. Use --update after a reviewed change.

Nothing here is trusted. Needs the artifacts of `make conform`.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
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
EXPECTED = ROOT / "tools/target_classes.json"
# Each variant is a crate name and source text to append.
CRATE = "program"
VARIANTS = {
    "renamed": ("renamed", b""),
    "extended": (CRATE, b"\n#[inline(never)]\nfn added(x: felt252) -> felt252 { x + 1 }\n"),
}
SEGMENT = 2**62  # The range-check base of check_target.lean's `rehearse`.
IMPLICIT = {"RangeCheck"}
WORDS = {"felt252": (0, P - 1), **{f"u{n}": (0, 2**n - 1) for n in (8, 16, 32, 64, 128)},
         **{f"i{n}": (-2**(n - 1), 2**(n - 1) - 1) for n in (8, 16, 32, 64, 128)}}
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


def execute(*command, env=None):
    done = subprocess.run([str(x) for x in command], capture_output=True, text=True, timeout=600, env=env)
    require(done.returncode == 0, f"{command}: {done.stderr[-600:]}")
    return done.stdout


def edges(rng, names):
    """Extreme and random values for a list of integer parameters."""
    ranges = [WORDS[n] for n in names]
    yield [lo for lo, _ in ranges]
    yield [hi for _, hi in ranges]
    yield [0 for _ in ranges]
    yield [1 for _ in ranges]
    for flip in (0, 1):
        yield [r[(k + flip) % 2] for k, r in enumerate(ranges)]
    for _ in range(4):
        yield [rng.randint(lo, min(hi, lo + 2**rng.randrange(1, 252))) for lo, hi in ranges]


def calls(name, route, options):
    """Results of the 2.22.0 runner, on the same inputs as the images and on extreme values.

    Two kinds of function are left out. For the helpers that only build a panic the runner reports
    addresses instead of the payload. The payload is compared in their callers. The runner sets a
    gas counter itself, so a function that takes one cannot be given the same input.
    """
    source = CORPUS / name / "program.sierra.json"
    sierra = json.loads(source.read_bytes())
    widths = json.loads(execute(options.checker, "type-sizes", source))
    generic = {d["id"]["id"]: d["long_id"]["generic_id"] for d in sierra["type_declarations"]}
    kinds = [[generic[t["id"]] for t in f["signature"]["param_types"]] for f in sierra["funcs"]]
    wanted = [(i, [v for t, v in zip(kinds[i], args, strict=True) if t not in IMPLICIT])
              for i, args in inputs(name, route, sierra, widths)]
    left_out = {i for i, f in enumerate(sierra["funcs"]) if "GasBuiltin" in kinds[i] or
                any("<core::panics::Panic, " in t["debug_name"] for t in f["signature"]["ret_types"])}
    for i, kind in enumerate(kinds):
        words = [t for t in kind if t not in IMPLICIT]
        if words and all(t in WORDS for t in words):
            wanted += [(i, [[x % P] for x in row]) for row in edges(random.Random(f"{name} {i}"), words)]
    rows, seen = [], set()
    for i, given in wanted:
        if i in left_out or (key := json.dumps([i, given])) in seen:
            continue
        seen.add(key)
        flags = [f"--arg={x}" for v in given for x in v]
        out = json.loads(execute(options.oracle, "run", "--entry", sierra["funcs"][i]["id"]["debug_name"],
                                 *flags, source))
        builtins = out["resources"]["builtins"]
        require(set(builtins) <= {"range_check_builtin"}, "unexpected builtin")
        rest = iter(given)
        rows.append(dict(index=i, rc=SEGMENT, args=[[SEGMENT] if t in IMPLICIT else next(rest) for t in kinds[i]],
                         panics=out["status"] == "panic", values=[int(x) for x in out["values"]],
                         checks=builtins.get("range_check_builtin", 0)))
    return rows


def variant(name, route, kind, scratch, options):
    """Compile a variant of the source, from Cairo to CASM."""
    crate, more = VARIANTS[kind]
    source, sierra = scratch / f"{crate}.cairo", scratch / "s.json"
    source.write_bytes((CORPUS / name / "program.cairo").read_bytes() + more)
    execute(options.oracle, "compile", source, "-o", sierra)
    costs, meta, casm, cert, run = (scratch / f"{x}.json" for x in ("costs", "meta", "casm", "cert", "run"))
    execute(options.oracle, "gas-costs", sierra, "-o", costs)
    tool = [options.rust, "compile"] if route == "rust" else [options.hs, "compile-sierra"]
    execute(*tool, sierra, "-o", casm, "--cert-v1", cert, "--claims", "registry", "--gas-meta", meta,
            "--target-cairo", "2.22.0")
    record = json.loads((CORPUS / name / "run.json").read_bytes())
    record["entry"] = record["entry"].replace(f"{CRATE}::{CRATE}::", f"{crate}::{crate}::")
    run.write_text(json.dumps(record))
    return [sierra, casm, cert, costs, run]


def check(job):
    name, route, options = job
    member = f"{ARTIFACTS / name}.{route}"
    files = [CORPUS / name / "program.sierra.json", f"{member}.casm.json", f"{member}.cert.json",
             ARTIFACTS / f"{name}.costs.json", CORPUS / name / "run.json"]
    command = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../tools/check_target.lean"]
    env = dict(os.environ, LEAN_NUM_THREADS="1")

    def lean(files, *more):
        done = subprocess.run([*command, *map(str, files), *more], cwd=CHECKER, env=env, text=True,
                              capture_output=True, timeout=1800)
        if done.returncode:
            raise ValueError(f"{name} {route}: {(done.stderr + done.stdout)[-600:]}")
        return json.loads(done.stdout.strip().splitlines()[-1])

    result = lean(files)
    if result["class"] == "refused":
        return name, route, result
    with tempfile.TemporaryDirectory() as scratch:
        variants = {}
        for kind in VARIANTS:
            other = lean(variant(name, route, kind, Path(scratch), options))
            variants[kind] = {k: other[k] for k in ("class", "planned", "typing") if k in other}
        result["variants"] = variants
        if options.tests:
            rows, functions = images(name, route, options.checker)
            runner = calls(name, route, options) if result.get("planned") else []
            path = Path(scratch) / "tests.json"
            path.write_text(json.dumps(dict(images=rows, calls=runner)))
            result = dict(lean(files, str(path)), variants=variants)
            require(result.get("calls", 0) == len(runner), "the runner calls were not compared")
            result["panics"] = sum(x["panics"] for x in runner)
            result["functions"] = functions
            result["reached"] = len({x["index"] for x in rows if x["honest"]})
    return name, route, result


def recorded(result):
    """What tools/target_classes.json keeps about one program on one route."""
    if result["class"] == "refused":
        return {"class": "refused", "control": result["control"]}
    keep = {"class": result["class"], "planned": result.get("planned", False)}
    # The result of the repriced artifact exists for the classes without a counter premise.
    if result.get("repriced"):
        keep["repriced"] = True
    for kind, x in result["variants"].items():
        other = {"class": x["class"], "planned": x.get("planned", False)}
        if other != {k: keep[k] for k in other}:
            keep[kind] = other
    return keep


def variant_counts(rows, kind):
    """How many programs of a class, and planned ones, stay so in a variant."""
    kept = [r for r in rows if r["class"] != "refused" and r["variants"][kind]["class"] != "refused"]
    return dict(in_class=len(kept),
                planned=sum(r.get("planned", False) and r["variants"][kind].get("planned", False) for r in kept))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", nargs="*")
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("HC_CHECK_JOBS", "2")))
    parser.add_argument("--no-tests", dest="tests", action="store_false",
                        help="skip the memory images and the calls of the 2.22.0 runner")
    parser.add_argument("--update", action="store_true", help="rewrite tools/target_classes.json")
    parser.add_argument("--checker", type=Path, default=CHECKER / ".lake/build/bin/hc-check")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--rust", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--hs", type=Path, required=True)
    parser.add_argument("--json", type=Path)
    options = parser.parse_args()
    names = options.programs or sorted(p.name for p in CORPUS.iterdir() if p.is_dir())
    require(names, "no corpus")
    require(not options.update or not options.programs, "--update needs the whole corpus")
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
                              variants={kind: variant_counts(rows, kind) for kind in VARIANTS},
                              repriced=sum(r.get("repriced", False) for r in rows),
                              runner_calls=sum(r.get("calls", 0) for r in rows),
                              runner_panics=sum(r.get("panics", 0) for r in rows),
                              missing=Counter(x for r in rows for x in r.get("missing", ())),
                              images=tally, functions=sum(r.get("functions", 0) for r in rows),
                              reached=sum(r.get("reached", 0) for r in rows))
    found = {n: {route: recorded(x) for route, x in r.items()} for n, r in results.items()}
    if options.update and not failures:
        EXPECTED.write_text(json.dumps(found, indent=1, sort_keys=True) + "\n")
    expected = json.loads(EXPECTED.read_bytes())
    if not options.programs and set(expected) != set(found):
        failures.append("the corpus differs from tools/target_classes.json")
    failures += [f"{n}: {found[n]}, recorded {expected.get(n)}" for n in sorted(found) if found[n] != expected.get(n)]
    text = json.dumps(dict(summary=summary, failures=failures, results=results), indent=1, sort_keys=True)
    if options.json:
        options.json.write_text(text + "\n")
    print(json.dumps(dict(summary=summary, failures=len(failures)), indent=1, sort_keys=True))
    if failures or len(results) != len(names):
        raise SystemExit("\n".join(["target check failed", *failures]))


if __name__ == "__main__":
    main()
