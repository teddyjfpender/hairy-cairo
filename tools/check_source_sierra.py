"""Run the source-to-Sierra check on the corpus, and require that it refuses wrong programs.

For each corpus program and front end this compiles the Cairo file without gas, and runs
`hc-check source-sierra` on the file and the Sierra. If the check accepts, the Sierra is compiled to
CASM and `hc-check source-casm` decides the claim from the source bytes to the CASM.

| Route | Front end | Backend |
| --- | --- | --- |
| upstream | the pinned 2.22.0 compiler | `hc` (Rust) |
| native | `hc-hs` | `hc-hs` |

`CONTROLS` are pairs of texts that differ in one place. The Sierra of each text must be accepted for
its own text and refused for the other one. `edits` changes the Sierra itself.

tools/source_sierra.json records the result for each program, and a full run fails if anything
differs. Use --update after a review. This tool only reports. The proofs are in
checker/HairyCairoChecker/SourceSierra. Needs `make corpus lean hs rs`.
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
import time

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "build/targets/2.22.0/corpus"
EXPECTED = ROOT / "tools/source_sierra.json"
ROUTES = ("upstream", "native")
SUB = "fn f(x: u8, y: u8) -> u8 {\n    x - y\n}\n"
WORD = "fn f(x: u8, y: u8) -> u8 {\n    assert(x < y, 'zero');\n    x\n}\n"
CALLS = ("fn a(x: felt252) -> felt252 {\n    x + 1\n}\nfn b(x: felt252) -> felt252 {\n    x + 2\n}\n"
         "fn f(x: felt252) -> felt252 {\n    a(x) * 3 + b(x)\n}\n")
CHECKED = "use core::num::traits::WrappingAdd;\nfn f(x: u32, y: u32) -> u32 {\n    x + y\n}\n"
SIGNED = "fn f(x: i64, y: i64) -> i64 {\n    x - y\n}\n"
# The first text of each pair is the original.
CONTROLS = {
    "swapped operands": (SUB, SUB.replace("x - y", "y - x")),
    "swapped signed operands": (SIGNED, SIGNED.replace("x - y", "y - x")),
    "changed constant": (CALLS, CALLS.replace("x + 2", "x + 4")),
    "wrong panic word": (WORD, WORD.replace("zero", "Zero")),
    "wrong operation": (CHECKED, CHECKED.replace("+", "-")),
    "dropped overflow check": (CHECKED, CHECKED.replace("x + y", "x.wrapping_add(y)")),
    "dropped assertion": (WORD, WORD.replace("    assert(x < y, 'zero');\n", "")),
    "weaker comparison": ("fn f(x: u8, y: u8) -> bool {\n    x < y\n}\n",
                          "fn f(x: u8, y: u8) -> bool {\n    x <= y\n}\n"),
    "exchanged functions of equal type": (CALLS, CALLS.replace("fn a", "fn c").replace(
        "fn b", "fn a").replace("fn c", "fn b")),
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def run(*command):
    done = subprocess.run(list(map(str, command)), text=True, capture_output=True, timeout=600)
    require(done.returncode == 0, f"{Path(command[0]).name} failed: {(done.stderr + done.stdout)[-400:]}")


def sierra(route, source, out, options):
    if route == "upstream":
        run(options.oracle, "compile", source, "-o", out, "--no-gas")
    else:
        run(options.hs, "compile-cairo", source, "-o", out, "--no-gas")


def verdict(options, command, *files):
    """The answer of the checker. Any end other than an answer is an error."""
    done = subprocess.run([str(options.checker), command, *map(str, files), "--no-gas", "--json"],
                          text=True, capture_output=True, timeout=600)
    lines = done.stdout.strip().splitlines()
    require(done.returncode in (0, 1) and len(lines) == 1, f"{command}: {(done.stderr + done.stdout)[-400:]}")
    answer = json.loads(lines[0])
    require((answer["result"] == "accepted") == (done.returncode == 0), f"{command}: unclear answer")
    return answer


def short(answer):
    if answer["result"] == "accepted":
        return answer["policy"]
    return "refused: " + answer["reason"].split(" (exact policy")[0].replace("\n", " ")[:160]


def casm(route, source, program, scratch, options):
    """From the bytes to the CASM of one backend."""
    out, cert, costs = (scratch / x for x in ("casm.json", "cert.json", "costs.json"))
    if route == "upstream":
        run(options.rust, "compile", program, "-o", out, "--cert-v1", cert, "--no-gas", "--claims", "registry")
    else:
        run(options.hs, "compile-sierra", program, "-o", out, "--cert-v1", cert, "--no-gas", "--claims", "registry")
    run(options.oracle, "gas-costs", program, "-o", costs)
    return verdict(options, "source-casm", source, program, out, cert, costs)


def check(job):
    name, route, options = job
    source = CORPUS / name / "program.cairo"
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        scratch = Path(directory)
        program = scratch / "program.sierra.json"
        try:
            sierra(route, source, program, options)
        except ValueError:
            # A program can need gas. The recorded result shows any other failure.
            return name, route, {"sierra": "refused: the compiler refuses it without gas"}, 0.0
        start = time.monotonic()
        answer = verdict(options, "source-sierra", source, program)
        seconds = time.monotonic() - start
        result = {"sierra": short(answer)}
        if answer["result"] == "accepted":
            result["casm"] = short(casm(route, source, program, scratch, options))
    return name, route, result, seconds


def edits(program):
    """Changes of a Sierra program whose first function takes a range check and returns one."""
    f = program["funcs"][0]
    require("RangeCheck" in f["signature"]["param_types"][0]["debug_name"], "no range check")

    def moved(p):
        """The range check comes second, with every type at its variable."""
        g = p["funcs"][0]
        for row in (g["params"], g["signature"]["param_types"]):
            row[0], row[1] = row[1], row[0]

    def returned(p):
        """The results are exchanged."""
        at = p["funcs"][0]["entry_point"]
        row = next(s["Return"] for s in p["statements"][at:] if "Return" in s)
        require(len(row) == 2, "two results expected")
        row.reverse()

    def branches(p):
        """The first statement with two exits has them exchanged."""
        row = next(s["Invocation"]["branches"] for s in p["statements"]
                   if "Invocation" in s and len(s["Invocation"]["branches"]) == 2)
        row[0]["results"], row[1]["results"] = row[1]["results"], row[0]["results"]

    for change in (moved, returned, branches):
        copy = json.loads(json.dumps(program))
        change(copy)
        require(copy != program, "no change")
        yield change.__name__, copy


def control(job):
    """One pair of texts, or the edits, on one route. Returns the number of refusals."""
    name, route, options = job
    count = 0
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        folder = Path(directory)
        texts = CONTROLS.get(name, (CHECKED,))
        for i, text in enumerate(texts):
            # Both have the same file name, so that the names of the functions agree.
            (folder / str(i)).mkdir()
            (folder / str(i) / "program.cairo").write_text(text)
            sierra(route, folder / str(i) / "program.cairo", folder / f"{i}.json", options)
        for i in range(len(texts)):
            for j in range(len(texts)):
                answer = verdict(options, "source-sierra", folder / str(i) / "program.cairo", folder / f"{j}.json")
                require((answer["result"] == "accepted") == (i == j),
                        f"{name} {route}: text {i}, Sierra of text {j}: {short(answer)}")
                count += i != j
        if name not in CONTROLS:
            for change, program in edits(json.loads((folder / "0.json").read_bytes())):
                (folder / "edited.json").write_text(json.dumps(program))
                answer = verdict(options, "source-sierra", folder / "0/program.cairo", folder / "edited.json")
                require(answer["result"] == "refused", f"{name} {route}: accepted: {change}")
                count += 1
    return count


def summarize(results, route):
    rows = [r[route] for r in results.values() if route in r]
    kept = [r for r in rows if "casm" in r]
    return dict(programs=len(rows), sierra=Counter(r["sierra"].split(":")[0] for r in rows),
                casm=Counter(r["casm"].split(":")[0] for r in kept))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("programs", nargs="*", help="corpus programs. The default is all of them")
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("HC_CHECK_JOBS", "2")))
    parser.add_argument("--update", action="store_true", help="rewrite tools/source_sierra.json")
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--rust", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--hs", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, help="folder for temporary files")
    options = parser.parse_args()
    names = options.programs or sorted(p.name for p in CORPUS.iterdir() if p.is_dir())
    require(names, "no corpus")
    require(not options.update or not options.programs, "--update needs the whole corpus")
    results, failures, refused, slowest = {}, [], 0, 0.0
    with ThreadPoolExecutor(options.jobs) as pool:
        rows = [pool.submit(check, (n, r, options)) for n in names for r in ROUTES]
        tests = [pool.submit(control, (n, r, options)) for n in (*CONTROLS, "edits") for r in ROUTES]
        for future in rows:
            try:
                name, route, result, seconds = future.result()
                results.setdefault(name, {})[route] = result
                slowest = max(slowest, seconds)
            except (ValueError, subprocess.SubprocessError, OSError) as error:
                failures.append(str(error))
        for future in tests:
            try:
                refused += future.result()
            except (ValueError, subprocess.SubprocessError, OSError, StopIteration) as error:
                failures.append(f"control: {error}")
    if options.update and not failures:
        EXPECTED.write_text(json.dumps(results, indent=1, sort_keys=True) + "\n")
    expected = json.loads(EXPECTED.read_bytes()) if EXPECTED.exists() else {}
    if not options.programs and set(expected) != set(results):
        failures.append("the programs differ from tools/source_sierra.json")
    failures += [f"{n}: {results[n]}, recorded {expected.get(n)}"
                 for n in sorted(results) if results[n] != expected.get(n)]
    print(json.dumps(dict(summary={r: summarize(results, r) for r in ROUTES}, wrong_programs_refused=refused,
                          slowest_seconds=round(slowest, 2), failures=len(failures)), indent=1, sort_keys=True))
    if failures:
        raise SystemExit("\n".join(["source-to-Sierra check failed", *failures]))


if __name__ == "__main__":
    sys.exit(main())
