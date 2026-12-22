#!/usr/bin/env python3
"""Apply the dictionary theorem to recorded runs of the Cairo 2.22.0 corpus.

`Dictionaries.enforced` (checker/HairyCairoChecker/SierraCasm/DictionaryRun.lean)
says that a recorded run which passes a list of tests meets every premise of the
dictionary theorem: `Automatic.Run`, `ArenaCondition`, and no ill-typed
invocation. Its conclusion is that each read of a dictionary returned the last
value written to its key in that dictionary.

This test runs every corpus program that uses a dictionary behind upstream's
executable wrapper, which checks the segment arena after the program returned.
It does so on both routes: the pinned reference compiler, and the native
compiler. The wrapper wants the signature of an executable, so a function that
calls `main` and serializes its result is added to each source. The values must
be the ones pinned for `main`. Every run must pass every test, and every forged
run must be refused.

A pass is evidence for these runs and for nothing else. The wrapper itself is
upstream's and is not verified. `conformance/dictionary-runs.json` pins the
result of every program.

Usage: python3 -I tools/check_dictionary_runs.py --oracle <hc-oracle> --hc <hc> --hs <hc-hs>
           [--corpus DIR] [--report FILE] [--write-pin FILE]
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RELEASE = "2.22.0"
PIN = ROOT / "conformance" / "dictionary-runs.json"
CORPUS = 100
PROGRAMS = ("account_multisig", "dict_entries", "dict_entry", "dict_felt", "erc20_allowance",
            "erc20_transfer", "tx_nonce_hash")
ROUTES = ("reference", "native")
ENTRY = "run_executable"
SHIM = f"""
fn {ENTRY}(input: Span<felt252>, mut output: Array<felt252>) -> Array<felt252> {{
    core::serde::Serde::serialize(@main(), ref output);
    output
}}
"""
# Each forgery, with tests that must be among those that refuse it.
FORGED = {
    "changed final counter": {"trace"}, "changed first counter": {"trace", "opened"},
    "changed table end": {"trace"}, "changed dictionary record": {"trace"}, "changed register": {"trace"},
    "check entered late": {"accepted"}, "check left early": {"accepted"}, "no check": {"accepted"},
    "another arena cell": {"returned arena"}, "changed argument": {"entry"}, "early return": {"return"},
    "late return": {"live"}, "another load address": {"image"}, "frame above 2^64": {"bounded"},
    "no statements": {"table"},
}
SEVERAL = {"dictionaries apart": {"trace"}}  # Needs two dictionaries.


def run(*command, cwd=ROOT, env=None):
    result = subprocess.run([str(part) for part in command], cwd=cwd, env=env, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(f"{' '.join(map(str, command))}\n{result.stdout}{result.stderr}")
    return result.stdout


def uses_dictionary(sierra):
    names = {row["long_id"]["generic_id"] for row in json.loads(sierra.read_bytes())["libfunc_declarations"]}
    return "felt252_dict_new" in names


def record(options, name, route, work):
    """Compile one program on this route, and run it on the VM behind the wrapper."""
    work = work / route / name
    work.mkdir(parents=True)
    file = {kind: work / f"{kind}.json" for kind in ("sierra", "casm", "cert", "meta", "run")}
    file["cairo"] = work / f"{name}.cairo"
    source = options.corpus / name
    file["cairo"].write_text((source / "program.cairo").read_text() + SHIM)
    if route == "reference":
        run(options.oracle, "compile", file["cairo"], "-o", file["sierra"])
        run(options.oracle, "casm", file["sierra"], "-o", file["casm"])
        run(options.oracle, "cert", "--claims", "registry", file["sierra"], "-o", file["cert"])
        run(options.oracle, "gas-meta", file["sierra"], "-o", file["meta"])
    else:
        # The native compiler must not reach the reference compiler or its library.
        env = {k: v for k, v in os.environ.items() if k not in {"HC_CORELIB", "HC_SCARB_METADATA"}}
        env.update(HC_HS=str(options.hs), HC_ORACLE=str(work / "absent"))
        run(options.hc, "compile-cairo", file["cairo"], "--frontend", "native", "--target-cairo", RELEASE,
            "-o", file["sierra"], "--casm", file["casm"], "--cert-v1", file["cert"], "--gas-meta", file["meta"],
            env=env)
    run(options.oracle, "vm-run", "--executable", "--entry", f"::{ENTRY}", file["sierra"],
        "--casm", file["casm"], "-o", file["run"])
    report = json.loads(file["run"].read_bytes())
    pinned = json.loads((source / "run.json").read_bytes())
    outcome = report["outcome"]
    if (report["producer"] != f"cairo-lang {RELEASE}" or outcome["outcome"] != "returned"
            or outcome["values"] != pinned["values"]):
        raise SystemExit(f"{name} ({route}): the recorded run does not give the pinned values: {outcome}")
    return [f"{name}/{route}", *(str(file[kind]) for kind in ("run", "sierra", "casm", "cert", "meta"))]


def judge(name, result):
    """The problems of one result."""
    if result["holds"] is not True:
        return [f"{name}: the run fails the tests {', '.join(result['failing'])}"]
    expected = FORGED | (SEVERAL if result["rows"] > 1 else {})
    forged = result["forged"]
    problems = [f"{name}: {key} is refused by {tests}, expected at least {sorted(expected.get(key, ()))}"
                for key, tests in forged.items() if not tests or not expected.get(key, {None}) <= set(tests)]
    if set(forged) != set(expected):
        problems.append(f"{name}: unexpected forgeries {sorted(forged)}")
    calls = result["calls"]
    if not 0 < calls["new"] == calls["squash"] == result["rows"] or not 0 < calls["get"] == calls["finalize"]:
        problems.append(f"{name}: unexpected dictionary calls {calls}")
    return problems


def pin(results):
    """One short row for each run."""
    head = {"format": "hc-test/dictionary-runs-pin/v1", "upstream": RELEASE,
            "columns": ["steps", "dictionaries", "reads", "forgeries_refused"]}
    rows = {route: {name: [r["steps"], r["rows"], r["calls"]["get"], len(r["forged"])]
                    for name, r in sorted(rows.items())} for route, rows in results.items()}
    body = ",\n".join(f' "{route}": {{\n' + ",\n".join(f'  "{name}": {json.dumps(row)}' for name, row in table.items())
                      + "\n }" for route, table in rows.items())
    text = json.dumps(head)[:-1] + ",\n" + body + "\n}\n"
    json.loads(text)
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for tool in ("oracle", "hc", "hs"):
        parser.add_argument(f"--{tool}", type=Path, required=True)
    parser.add_argument("--corpus", type=Path, default=ROOT / "build/targets" / RELEASE / "corpus")
    parser.add_argument("--report", type=Path, help="write every result as JSON")
    parser.add_argument("--write-pin", type=Path, help="write a proposal for conformance/dictionary-runs.json")
    options = parser.parse_args()
    for tool in ("oracle", "hc", "hs", "corpus"):
        setattr(options, tool, getattr(options, tool).resolve())
    if RELEASE not in run(options.oracle, "version"):
        raise SystemExit(f"the reference compiler is not {RELEASE}")
    corpus = sorted(path.parent for path in options.corpus.glob("*/program.cairo"))
    if len(corpus) != CORPUS:
        raise SystemExit(f"expected {CORPUS} corpus programs, found {len(corpus)}")
    found = tuple(path.name for path in corpus if uses_dictionary(path / "program.sierra.json"))
    if found != PROGRAMS:
        raise SystemExit(f"the corpus programs with a dictionary are {found}")
    results = {route: {} for route in ROUTES}
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        manifest = work / "manifest.json"
        manifest.write_text(json.dumps([record(options, name, route, work) for route in ROUTES for name in PROGRAMS]))
        out = run(os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true", "--run",
                  "../tools/check_dictionary_runs.lean", manifest, cwd=ROOT / "checker")
    for line in out.splitlines():
        entry = json.loads(line)
        name, route = entry["name"].rsplit("/", 1)
        results[route][name] = entry["result"]
    if options.report:
        options.report.write_text(json.dumps({"format": "hc-test/dictionary-runs/v1", "upstream": RELEASE,
                                              "results": results}, indent=1, sort_keys=True) + "\n")
    problems = []
    for route, rows in results.items():
        if tuple(sorted(rows)) != PROGRAMS:
            raise SystemExit(f"{route}: missing results")
        problems += [why for name, row in rows.items() for why in judge(f"{name} ({route})", row)]
    if not problems:
        text = pin(results)
        if options.write_pin:
            options.write_pin.write_text(text)
        elif text != PIN.read_text():
            problems.append("the results differ from conformance/dictionary-runs.json: review a --write-pin proposal")
    if problems:
        raise SystemExit("\n".join(problems))
    for route, rows in results.items():
        print(f"{route}: {len(rows)} runs, {sum(r['steps'] for r in rows.values())} steps, "
              f"{sum(r['calls']['get'] for r in rows.values())} reads, "
              f"{sum(len(r['forged']) for r in rows.values())} forgeries refused")
    print("Every run meets every premise of the dictionary theorem, and every forgery was refused.")


if __name__ == "__main__":
    main()
