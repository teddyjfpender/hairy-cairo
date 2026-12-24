"""Measure the target classes on the corpus and test accepted runs.

For each corpus program and compiler route this makes memory images and calls
check_target.lean. One image per input is a correct execution. The others come
from a prover that lies: it changes the output of one hint and then fills the
remaining cells so that every instruction still holds. Lean decides which images
are accepted runs and compares what they show with the Sierra evaluator.

Three further tests use the pinned 2.22.0 implementation:

- Lean executes its reference prover on calls that the 2.22.0 runner has made,
  for every function of a planned program, and compares results, panic words
  and the number of range checks.
- Each program of a class is compiled again in variants: under another crate
  name, and with one more function that nobody calls. A general class would keep
  all of them, so every program that leaves its class is reported.
- `shapes` are programs of one line, the same operation on every integer type and
  several result types. The corpus cannot show that a class depends on the type.
  The reference prover runs on those that are planned.
- `CONTROLS` are programs for one question each: user enums with the form of a
  panic result, and several panics in nested calls with words made at run time.

For each program of a class the report also names the strongest end-to-end claim
that Lean established (`segment`), and the bound on the number of steps.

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
from construct_entries import inhabit, integer  # noqa: E402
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
    # Like `extended`, but the function takes and returns a range-check pointer.
    "compared": (CRATE, b"\n#[inline(never)]\nfn added(x: u64, y: u64) -> bool { x < y }\n"),
}
UNSIGNED = ("u8", "u16", "u32", "u64", "u128", "u256")
SIGNED = ("i8", "i16", "i32", "i64", "i128")


def shapes():
    """Name and source of each program of one line."""
    for name, params, out, body in lines():
        yield name, f"fn f({params}) -> {out} {{ {body} }}\n"


def lines():
    """Name, parameters, result type and body of each program of one line."""
    for t in UNSIGNED + SIGNED:
        for op in "+-*/%" if t in UNSIGNED else "+-*":
            yield f"{t} {op} {t}", f"x: {t}, y: {t}", t, f"x {op} y"
        yield f"{t} < {t}", f"x: {t}, y: {t}", "bool", "x < y"
        yield f"{t} + 1", f"x: {t}", t, "x + 1"
        yield f"felt252 -> Option<{t}>", "x: felt252", f"Option<{t}>", "x.try_into()"
    # The same possible panic in front of other result types.
    for t, result in (("felt252", "z.into()"), ("bool", "z == 7"), ("()", "assert!(z != 7)"),
                      ("(u32, u32)", "(z, x)"), ("(u8, u64)", "(1, z.into())"), ("Option<u32>", "Option::Some(z)")):
        yield f"u32 + u32 -> {t}", "x: u32, y: u32", t, f"let z = x + y; {result}"
    yield "u32 -> Option<u8>", "x: u32", "Option<u8>", "x.try_into()"
    yield "i16 -> Option<i8>", "x: i16", "Option<i8>", "x.try_into()"


FORM = "(felt252, felt252), Err: (core::panics::Panic, Array<felt252>) }\n"
CONTROLS = {
    # The runner shows the selector and the padding of the first two, and removes them from the third.
    "user enum of the form of a panic result":
        f"enum Mine {{ Ok: {FORM}fn f(x: felt252) -> Mine {{ Mine::Ok((x + 1, 5)) }}\n",
    "user enum named PanicResult":
        f"enum PanicResult {{ Ok: {FORM}fn f(x: felt252) -> PanicResult {{ PanicResult::Ok((x + 1, 5)) }}\n",
    "corelib panic result as a value":
        "fn f(x: felt252) -> core::panics::PanicResult<((felt252, felt252),)> {\n"
        "    core::panics::PanicResult::Ok(((x + 1, 5),))\n}\n",
    "nested panics": """#[inline(never)]
fn inner(x: u32, y: u32) -> u32 { assert(x != 7, 'inner seven'); assert(y != 9, 'inner nine'); x + y }
#[inline(never)]
fn middle(x: u32, y: u32) -> u32 {
    let a = inner(x, y);
    assert(a != 20, 'middle twenty');
    let b = inner(a, 1);
    b * 2
}
fn f(x: u32, y: u32) -> u32 { let r = middle(x, y); assert(r != 100, 'outer hundred'); r - 5 }
""",
    "panic words made at run time": """#[inline(never)]
fn low(x: u32, w: felt252) -> u32 { assert(x != 3, w); assert(x != 4, w + 1); x * 2 }
#[inline(never)]
fn mid(x: u32, w: felt252) -> u32 { let a = low(x, w * 3); assert(a != 10, w - 2); low(a, w) }
fn f(x: u32, w: felt252) -> u32 { let r = mid(x, w + 7); assert(r != 28, w); r * 2 }
""",
}
# Arguments that reach each panic of a control.
REACH = {
    "nested panics": [[7, 1], [1, 9], [11, 9], [19, 1], [6, 1], [25, 24], [1, 1], [0, 1], [2**32 - 1, 1], [2**31, 3]],
    "panic words made at run time": [[3, 5], [4, 5], [3, 0], [4, P - 8], [5, 9], [2, 9], [7, 1234], [1, 0], [2**31, 1]],
}


SEGMENT = 2**62  # The range-check base of check_target.lean's `rehearse`.
IMPLICIT = {"RangeCheck"}
ADDRESS = (0, 2**251 - 257)
WORDS = {"felt252": (0, P - 1), **{f"u{n}": (0, 2**n - 1) for n in (8, 16, 32, 64, 128)},
         **{f"i{n}": (-2**(n - 1), 2**(n - 1) - 1) for n in (8, 16, 32, 64, 128)},
         "bytes31": (0, 2**248 - 1), "ClassHash": ADDRESS, "ContractAddress": ADDRESS,
         "StorageAddress": ADDRESS, "StorageBaseAddress": ADDRESS}
LIES = (1, -1, K)
MAX_LIES = 24
RANDOM = 10  # Random argument vectors for each function.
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


def member(types, widths, ref, pick):
    """One value of a type. `pick(lo, hi)` chooses every integer and every enum variant."""
    decl, width = types[ref["id"]], widths[str(ref["id"])]
    op, args = decl["generic_id"], decl["generic_args"]
    if op in WORDS:
        value = [pick(*WORDS[op]) % P]
    elif op == "BoundedInt":
        value = [pick(*map(integer, args)) % P]
    elif op == "Struct":
        value = [x for a in args[1:] for x in member(types, widths, a["Type"], pick)]
    elif op == "Enum":
        variants = args[1:]
        k = pick(0, len(variants) - 1)
        payload = member(types, widths, variants[k]["Type"], pick)
        # Larger enums use relative jump offsets. The payload is right-aligned.
        tag = k if len(variants) <= 2 else 2 * (len(variants) - k) - 1
        value = [tag] + [0] * (width - 1 - len(payload)) + payload
    elif op == "NonZero":
        value = member(types, widths, args[0]["Type"], pick)
        if not any(value):
            value = member(types, widths, args[0]["Type"], lambda lo, hi: min(max(1, lo), hi))
    else:
        raise ValueError(f"no sampler for {op}")
    require(len(value) == width, f"wrong width for {op}")
    return value


def edges(rng, types, widths, refs):
    """Extreme and random arguments for a list of parameter types."""
    def clamp(x):
        return lambda lo, hi: min(max(x, lo), hi)

    def alternate(flip):
        turn = iter(range(flip, 10**6))
        return lambda lo, hi: (lo, hi)[next(turn) % 2]

    def draw(lo, hi):
        return rng.randint(lo, min(hi, lo + 2**rng.randrange(1, 252)))

    pickers = [lambda lo, hi: lo, lambda lo, hi: hi, clamp(0), clamp(1), alternate(0), alternate(1)]
    for pick in pickers + [draw] * RANDOM:
        yield [member(types, widths, t, pick) for t in refs]


def calls(name, source, given, options):
    """Results of the 2.22.0 runner, on the `given` arguments and on extreme and random ones.

    Two kinds of function are left out. For the helpers that only build a panic the runner reports
    addresses instead of the payload. The payload is compared in their callers. The runner sets a
    gas counter itself, so a function that takes one cannot be given the same input.
    """
    sierra = json.loads(source.read_bytes())
    widths = json.loads(execute(options.checker, "type-sizes", source))
    types = {d["id"]["id"]: d["long_id"] for d in sierra["type_declarations"]}
    kinds = [[types[t["id"]]["generic_id"] for t in f["signature"]["param_types"]] for f in sierra["funcs"]]
    wanted = [(i, [v for t, v in zip(kinds[i], args, strict=True) if t not in IMPLICIT])
              for i, args in given(sierra, widths)]
    left_out = {i for i, f in enumerate(sierra["funcs"]) if "GasBuiltin" in kinds[i] or
                any("<core::panics::Panic, " in t["debug_name"] for t in f["signature"]["ret_types"])}
    for i, f in enumerate(sierra["funcs"]):
        refs = [t for t, kind in zip(f["signature"]["param_types"], kinds[i], strict=True) if kind not in IMPLICIT]
        if refs and i not in left_out:
            wanted += [(i, row) for row in edges(random.Random(f"{name} {i}"), types, widths, refs)]
    rows, seen = [], set()
    for i, row in wanted:
        if i in left_out or (key := json.dumps([i, row])) in seen:
            continue
        seen.add(key)
        flags = [f"--arg={x}" for v in row for x in v]
        out = json.loads(execute(options.oracle, "run", "--entry", sierra["funcs"][i]["id"]["debug_name"],
                                 *flags, source))
        builtins = out["resources"]["builtins"]
        require(set(builtins) <= {"range_check_builtin"}, "unexpected builtin")
        rest = iter(row)
        rows.append(dict(index=i, rc=SEGMENT, args=[[SEGMENT] if t in IMPLICIT else next(rest) for t in kinds[i]],
                         panics=out["status"] == "panic", values=[int(x) for x in out["values"]],
                         checks=builtins.get("range_check_builtin", 0)))
    return rows


def build(text, crate, route, entry, scratch, options):
    """Compile Cairo source to CASM. The files are the arguments of check_target.lean."""
    source, sierra = scratch / f"{crate}.cairo", scratch / "s.json"
    source.write_bytes(text)
    execute(options.oracle, "compile", source, "-o", sierra)
    costs, meta, casm, cert, run = (scratch / f"{x}.json" for x in ("costs", "meta", "casm", "cert", "run"))
    execute(options.oracle, "gas-costs", sierra, "-o", costs)
    tool = [options.rust, "compile"] if route == "rust" else [options.hs, "compile-sierra"]
    execute(*tool, sierra, "-o", casm, "--cert-v1", cert, "--claims", "registry", "--gas-meta", meta,
            "--target-cairo", "2.22.0")
    run.write_text(json.dumps(entry))
    return [sierra, casm, cert, costs, run]


def variant(name, route, kind, scratch, options):
    """A variant of a corpus program."""
    crate, more = VARIANTS[kind]
    record = json.loads((CORPUS / name / "run.json").read_bytes())
    record["entry"] = record["entry"].replace(f"{CRATE}::{CRATE}::", f"{crate}::{crate}::")
    return build((CORPUS / name / "program.cairo").read_bytes() + more, crate, route, record, scratch, options)


def lean(label, files, *more):
    command = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../tools/check_target.lean"]
    done = subprocess.run([*command, *map(str, files), *more], cwd=CHECKER, text=True, capture_output=True,
                          timeout=1800, env=dict(os.environ, LEAN_NUM_THREADS="1"))
    if done.returncode:
        raise ValueError(f"{label}: {(done.stderr + done.stdout)[-600:]}")
    return json.loads(done.stdout.strip().splitlines()[-1])


def rehearsed(label, files, scratch, rows, runner):
    """Run check_target.lean with memory images and calls of the 2.22.0 runner."""
    path = scratch / "tests.json"
    path.write_text(json.dumps(dict(images=rows, calls=runner)))
    result = lean(label, files, str(path))
    require(result.get("calls", 0) == len(runner), f"{label}: the runner calls were not compared")
    result["panics"] = sum(x["panics"] for x in runner)
    if result.get("segment") == "exact with panic words":
        require(result["arrays"] == result["panics"], f"{label}: the array theorem misses a panic")
    return result


def check(job):
    """One corpus program on one route."""
    name, route, options = job
    member = f"{ARTIFACTS / name}.{route}"
    source = CORPUS / name / "program.sierra.json"
    files = [source, f"{member}.casm.json", f"{member}.cert.json", ARTIFACTS / f"{name}.costs.json",
             CORPUS / name / "run.json"]
    label = f"{name} {route}"
    result = lean(label, files)
    if result["class"] == "refused":
        return name, route, result
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        variants = {}
        for kind in VARIANTS:
            other = lean(f"{label} {kind}", variant(name, route, kind, scratch, options))
            variants[kind] = {k: other[k] for k in ("class", "planned", "typing", "control") if k in other}
        if options.tests:
            rows, functions = images(name, route, options.checker)
            runner = calls(name, source, lambda *x: inputs(name, route, *x), options) if result.get("planned") else []
            result = rehearsed(label, files, scratch, rows, runner)
            result["functions"] = functions
            result["reached"] = len({x["index"] for x in rows if x["honest"]})
        result["variants"] = variants
    return name, route, result


def check_shape(job):
    """One of `shapes` or `CONTROLS` on one route."""
    (name, text), route, options = job
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        files = build(text.encode(), CRATE, route, {"entry": f"{CRATE}::{CRATE}::f"}, scratch, options)
        result = lean(f"{name} {route}", files)
        if options.tests and result.get("planned"):
            def given(sierra, _):
                names = [f["id"]["debug_name"] for f in sierra["funcs"]]
                f = names.index(f"{CRATE}::{CRATE}::f")
                types = {d["id"]["id"]: d["long_id"]["generic_id"] for d in sierra["type_declarations"]}
                kinds = [types[t["id"]] for t in sierra["funcs"][f]["signature"]["param_types"]]
                for row in REACH.get(name, ()):
                    rest = iter(row)
                    yield f, [[SEGMENT] if t in IMPLICIT else [next(rest)] for t in kinds]

            result = rehearsed(f"{name} {route}", files, scratch, [], calls(name, files[0], given, options))
    return name, route, result


def recorded(result):
    """What tools/target_classes.json keeps about one program on one route."""
    if result["class"] == "refused":
        return {"class": "refused", "control": result["control"], "typed": result["view"] != "none"}
    keep = {"class": result["class"], "planned": result.get("planned", False), "segment": result["segment"]}
    # The result of the repriced artifact exists for the classes without a counter premise.
    if result.get("repriced"):
        keep["repriced"] = True
    # A program of a stronger class that a gate with a counter premise accepts too.
    if "metered" in result:
        keep["metered"] = result["metered"]
    for kind, x in result.get("variants", {}).items():
        other = {"class": x["class"], "planned": x.get("planned", False)}
        if other != {k: keep[k] for k in other}:
            keep[kind] = other
    return keep


def variant_counts(rows, kind):
    """How many programs of a class, and planned ones, stay so in a variant."""
    kept = [r for r in rows if r["class"] != "refused" and r["variants"][kind]["class"] != "refused"]
    return dict(in_class=len(kept),
                planned=sum(r.get("planned", False) and r["variants"][kind].get("planned", False) for r in kept))


def collect(pool, work, jobs, failures):
    """Results by name and route."""
    results = {}
    for future in [pool.submit(work, job) for job in jobs]:
        try:
            name, route, result = future.result()
            results.setdefault(name, {})[route] = result
            print(name, route, json.dumps(result), file=sys.stderr, flush=True)
        except (ValueError, subprocess.SubprocessError, OSError) as error:
            failures.append(str(error))
            print("FAILED", error, file=sys.stderr, flush=True)
    return results


def summarize(results, route):
    rows = [r[route] for r in results.values() if route in r]
    tally = Counter()
    for r in rows:
        tally.update(r.get("images", {}))
    return dict(programs=len(rows), classes=Counter(r["class"] for r in rows),
                refused_control=Counter(r["control"] for r in rows if "control" in r),
                metered=Counter(r["metered"] for r in rows if "metered" in r),
                planned=sum(r.get("planned", False) for r in rows),
                segments=Counter(r.get("segment", "none") for r in rows),
                bounded=sum(r.get("bounded", False) for r in rows),
                longest=max((x for r in rows for x in r.get("bounds", ())), default=0),
                repriced=sum(r.get("repriced", False) for r in rows),
                redeclared=sum(r.get("redeclared", 0) for r in rows),
                misspoken=[sum(x) for x in zip(*(r["misspoken"] for r in rows if r.get("misspoken")))],
                runner_calls=sum(r.get("calls", 0) for r in rows),
                runner_panics=sum(r.get("panics", 0) for r in rows),
                list_panics=sum(r.get("arrays", 0) for r in rows),
                missing=Counter(x for r in rows for x in r.get("missing", ())),
                images=tally, functions=sum(r.get("functions", 0) for r in rows),
                reached=sum(r.get("reached", 0) for r in rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", nargs="*", help="corpus programs. The default is all of them, and `shapes`")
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
    lines = [] if options.programs else list(shapes())
    controls = [] if options.programs else list(CONTROLS.items())
    failures = []
    with ThreadPoolExecutor(options.jobs) as pool:
        corpus = collect(pool, check, [(n, r, options) for n in names for r in ROUTES], failures)
        small = collect(pool, check_shape, [(x, r, options) for x in lines for r in ROUTES], failures)
        special = collect(pool, check_shape, [(x, r, options) for x in controls for r in ROUTES], failures)
    summary = {}
    for route in ROUTES:
        summary[route] = summarize(corpus, route)
        rows = [r[route] for r in corpus.values() if route in r]
        summary[route]["variants"] = {kind: variant_counts(rows, kind) for kind in VARIANTS}
        summary[route]["shapes"] = summarize(small, route)
        summary[route]["controls"] = summarize(special, route)
    found = {part: {n: {route: recorded(x) for route, x in r.items()} for n, r in results.items()}
             for part, results in (("corpus", corpus), ("shapes", small), ("controls", special))}
    if options.update and not failures:
        EXPECTED.write_text(json.dumps(found, indent=1, sort_keys=True) + "\n")
    expected = json.loads(EXPECTED.read_bytes())
    for part, rows in found.items():
        if not options.programs and set(expected.get(part, {})) != set(rows):
            failures.append(f"the {part} programs differ from tools/target_classes.json")
        failures += [f"{n}: {rows[n]}, recorded {expected.get(part, {}).get(n)}"
                     for n in sorted(rows) if rows[n] != expected.get(part, {}).get(n)]
    if options.tests and not options.programs:
        failures += [f"{route}: no wrong panic word was tested" for route in ROUTES
                     if not all(summary[route]["misspoken"]) or not summary[route]["images"].get("wordsRefused")]
    text = json.dumps(dict(summary=summary, failures=failures, corpus=corpus, shapes=small, controls=special), indent=1, sort_keys=True)
    if options.json:
        options.json.write_text(text + "\n")
    print(json.dumps(dict(summary=summary, failures=len(failures)), indent=1, sort_keys=True))
    if failures or len(corpus) != len(names) or len(small) != len(lines) or len(special) != len(controls):
        raise SystemExit("\n".join(["target check failed", *failures]))


if __name__ == "__main__":
    main()
