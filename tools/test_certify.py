"""Check that `hc certify` never reports more than the checker said.

Usage: python3 -I tools/test_certify.py HC_ORACLE HC HC_HS HC_CHECK [HC_OPT] [--only GROUP,...] [--list]
        [--class-check SCRIPT --class-file CLASS --host-run HOST_RUN]

A stand-in (tools/_stand_in.py) replaces one tool at a time. It gives forged, stale and truncated answers,
crashes or hangs. The check `finished-calls` also gets files that do not belong together.
The class options test the adapter for the claim `contract-class` with a real program, which this repository does not
have yet.

HC_CHECK_JOBS programs run at the same time (2 if it is not set). `--only` is for work on one part. It takes groups,
patterns such as `forged-*` and the areas that `--list` shows. The gate runs all groups.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION, upstream_crate  # noqa: E402
from _groups import Pool, Selection  # noqa: E402
from _stand_in import altered, require  # noqa: E402
import _payment_fees as fees  # noqa: E402
from _storage_safe import storage_safe  # noqa: E402
from check_class_binding import fixture_root  # noqa: E402
from fetch_scarb import executable as scarb_program  # noqa: E402

CORPUS = REPO / "conformance/corpus"
LOOP = CORPUS / "loop_sum/program.cairo"
CLASS_FILE = fixture_root(UPSTREAM_VERSION) / "hello_starknet__hello_starknet.contract_class.json"
PREFIX = "HairyCairoChecker.V1.SourceSierra."
TOP = {"format", "hc", "cairo", "input", "frontend", "suggestion", "result", "exit_code", "reasons", "notes", "claims", "required", "code", "next",
       "reject_external", "source_covered", "production", "units", "not_covered", "overrides", "programs"}
UNIT = {"name", "metered", "edition", "warnings", "refusal", "functions", "statements", "entry_points", "sources", "sha256",
        "official_refusal", "compiled_class_hash", "proved", "assumptions", "checks"}
CHECK = {"id", "status", "reason", "help", "place", "receipt", "claims", "offers"}
# Only with `--source`: what the comparison with the Cairo source says. It is no claim.
ASKED_SOURCE = {"status", "experimental", "proved", "meaning", "help", "files", "contract", "entries", "required", "not_in_source", "unread",
                "requested_scope", "complete"}
PROVED = {"claim", "strength", "checked_by", "proved", "limits", "functions", "parts", "headroom", "gas_per_site",
          "runs", "theorem", "premises", "entry_points"}
ENTRY = {"kind", "selector", "name", "false_name", "function", "function_id", "statement", "offset", "finished_calls", "reason",
         "open_assumptions"}
PLACE = {"file", "line", "column", "function", "inside"}
ASSUMED = {"name", "count", "text", "external", "closed", "places"}
SITE = {"function", "function_index", "operation", "file", "lines", "statements", "count", "closed"}
CODES = {"certified": 0, "not-certified": 1, "error": 2}
# The claims about Sierra. The official front end allows no other one.
BACK = {"sierra-to-casm", "typed", "typed-family", "safe-typing"}
# Facts that only the checker knows. A checker that lies about them is outside this test.
FREE = {"proof_scopes", "program", "search_nodes", "direct_calls", "result", "range_segment"}


# --- the tests ------------------------------------------------------------------------------------

class Tests:
    """What the cases of one group need. The groups run at the same time and share the directory."""

    # next() gives no number twice, also in several threads.
    numbers, cases = itertools.count(1), itertools.count(1)

    def __init__(self, args, work: Path, pool: Pool, group: str):
        self.args, self.work, self.pool, self.group = args, work, pool, group
        self.class_file = CLASS_FILE

    def tools(self, **changes) -> dict[str, str]:
        base = {k: v for k, v in os.environ.items() if not k.startswith("HC_") or k == "HC_CORELIB"}
        return base | {"HC_HS": self.args.hs, "HC_CHECK": self.args.checker,
                       "HC_ORACLE": self.args.oracle} | changes

    def tool(self, *args) -> None:
        subprocess.run([self.args.oracle, *map(str, args)], capture_output=True, check=True)

    def fake(self, real: str, code: int = 0, **modes) -> str:
        """A program that behaves like `real`, except for the named commands."""
        number = next(self.numbers)
        plan = self.work / f"plan{number}.json"
        names = {k.replace("_", "-"): v for k, v in modes.items()}
        plan.write_text(json.dumps({"real": real, "modes": names}))
        script = self.work / f"fake{number}"
        # Only the commands that the plan names go through the stand-in, and Python starts only to change an answer.
        change = shlex.join(map(str, [sys.executable, "-I", "-S", Path(__file__).with_name("_stand_in.py"), plan]))
        lines = ["#!/bin/sh", 'case "$1" in']
        for name, mode in names.items():
            kind, _, text = mode.partition(" ")
            action = {"crash": "kill -KILL $$", "hang": "exec sleep 60", "exit": f"exit {text}",
                      "error": f"printf '%s\\n' {shlex.quote(text)} >&2; exit 1",
                      "print": f"printf '%s\\n' {shlex.quote(text)}; exit {code}"}.get(kind, f'exec {change} "$@"')
            lines.append(f"""{"''" if name == "usage" else shlex.quote(name)}) {action};;""")
        script.write_text("\n".join([*lines, f'*) exec {shlex.quote(real)} "$@";;', "esac", ""]))
        script.chmod(0o755)
        return str(script)

    def certify(self, *args, result: str, env=None):
        env = env or self.tools()
        command = [self.args.hc, "certify", *map(str, args)]
        done = subprocess.run([*command, "--json"], env=env, capture_output=True, text=True, timeout=600)
        where = f"{shlex.join(map(str, args))}: "
        report = json.loads(done.stdout)
        require(done.returncode == CODES[result] == report["exit_code"] and report["result"] == result,
                f"{where}expected {result}, got {done.returncode}: {report['result']} {report['reasons']}")
        require(set(report) == TOP and report["format"] == "hc-certify/v1", f"{where}JSON fields")
        require(report["production"] is False, f"{where}production")
        require((report["code"] is not None) == (result == "error"), f"{where}code")
        # The next step of a refusal is its advice. An error without a cause of its own has none.
        given = [u["refusal"]["help"] for u in report["units"] if u["refusal"]]
        require(result == "certified" and report["next"] is None or result == "error"
                or not given or report["next"] == given[0]
                or report["suggestion"] and report["next"].endswith(report["suggestion"]["command"]),
                f"{where}next step: {report['next']}")
        require(result != "error" or report["next"] or report["code"] == "other", f"{where}no next step")
        for unit in report["units"]:
            told = unit.get("contract_source")
            require(set(unit) - {"contract_source"} == UNIT and (told is not None) == ("--source" in args), f"{where}unit fields")
            require(told is None or set(told) == ASKED_SOURCE and told["experimental"] is True and told["proved"] is False
                    and "NOT proved" in told["meaning"], f"{where}the comparison with the source: {told}")
            # Only a class has this hash, and only a class whose certified code is known.
            compiled = unit["compiled_class_hash"]
            if not unit["entry_points"] or not unit["proved"]:
                require(not (compiled or {}).get("blake2s"), f"{where}a hash of code that is not certified")
            places = [unit["refusal"]] if unit["refusal"] else []
            for check in unit["checks"]:
                require(set(check) == CHECK, f"{where}check fields")
                require(set(check["claims"]) <= set(check["offers"]), f"{where}claims of {check['id']}")
                if check["status"] != "accepted":
                    require(not check["claims"], f"{where}{check['id']} gives a claim without acceptance")
                places.append(check)
            require(all(p["place"] is None or set(p["place"]) == PLACE for p in places), f"{where}place")
            require(all(set(p) == PROVED for p in unit["proved"]), f"{where}proof fields")
            # A row names the claim about shapes only in a run that reached it.
            typed = {"claim"} if any(p["claim"] == "storage-safe" for p in unit["proved"]) else set()
            require(all(set(e) == ENTRY | typed and e.get("claim", "storage-safe") == "storage-safe"
                        for e in unit["entry_points"]), f"{where}entry point fields")
            for assumed in unit["assumptions"]:
                sites, count = assumed["places"], assumed["count"]
                require(set(assumed) == ASSUMED and all(set(p) == SITE for p in sites), f"{where}assumption fields")
                require((assumed["closed"], sites) == (None, []) if count is None else
                        [sum(p[key] for p in sites) for key in ("count", "closed")] == [count, assumed["closed"]],
                        f"{where}the places of {assumed['name']} do not add up")
            left = {a["name"]: a["count"] - a["closed"] for a in unit["assumptions"] if a["count"]}
            for point in unit["entry_points"]:
                reached = point["open_assumptions"]
                require((reached is None) == (not left), f"{where}assumptions of {point['name']}")
                require(all(0 < n <= left[name] for name, n in (reached or {}).items()),
                        f"{where}{point['name']} has more assumptions than its class")
            given = {claim for check in unit["checks"] for claim in check["claims"]}
            require({row["claim"] for row in unit["proved"]} <= given, f"{where}text without a check")
            require(set(report["claims"]) <= given, f"{where}a claim without a check")
        if "upstream" in args:
            require(report["frontend"] == "upstream" and not report["source_covered"], f"{where}front end")
            offered = {claim for unit in report["units"] for check in unit["checks"] for claim in check["offers"]}
            require(offered <= BACK, f"{where}a check about the source: {offered - BACK}")
            require(report["suggestion"] is None, f"{where}a suggestion")
        if result == "error":
            empty = not report["claims"] and not any(
                u["proved"] or any(c["claims"] or c["receipt"] for c in u["checks"])
                or any(e["finished_calls"] for e in u["entry_points"]) or u.get("contract_source", {}).get("entries") for u in report["units"])
            require(empty and report["reasons"], f"{where}an error must prove nothing")
        return report

    def later(self, action, *args, **options) -> None:
        """One case. It runs when a worker is free."""
        next(self.cases)
        self.pool.submit(self.group, action, *args, **options)


def row(report, name):
    found = [c for c in report["units"][0]["checks"] if c["id"] == name]
    require(len(found) == 1, f"expected one check {name}")
    return found[0]


def program(work: Path, name: str, text: str) -> Path:
    path = work / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return path


def forgeries(tests: dict[str, Tests], path: Path, flags: list[str]) -> None:
    """The accepted answers of the named checks on one program, each one changed in every way."""
    honest = next(iter(tests.values())).certify(path, *flags, result="certified")
    for name, t in tests.items():
        check = row(honest, name)
        require(check["status"] == "accepted", f"{path}: {name} is {check['status']}: {check['reason']}")
        receipt = check["receipt"]
        receipt = receipt[0] if isinstance(receipt, list) else receipt
        modes = ["truncated", "twice", "extra text", "extra field", "noise", "exit 0", "print {}"]
        modes += [f"field {key}" for key in receipt if key not in FREE]
        if name == "sierra-casm-complete":
            # The list of premises comes with the receipt, and must have as many as the receipt counts.
            modes += ["field proof_scopes", "field premises", "field closed", "premise closed"]
            # Only a program with premises has one to change.
            modes += ["premise outside", "premise renamed"] if receipt["proof_scopes"] else []
        for mode in modes:
            checker = t.fake(t.args.checker, **{name: mode})
            t.later(untrusted, t, path, flags, name, mode, checker)


def untrusted(t, path, flags, name, mode, checker) -> None:
    try:
        report = t.certify(path, *flags, result="error", env=t.tools(HC_CHECK=checker))
        found = row(report, name)
        require(found["status"] == "untrusted answer", f"wrong status: {found['status']}: {found['reason']}")
    except ValueError as e:
        raise ValueError(f"{name} with {mode}: {e}") from e


def no_answers(t: Tests, path: Path) -> None:
    """A check that crashes, hangs or gives no reason takes its claim away and nothing more."""
    modes = ["crash", "exit 1", "exit 2", "exit 3", "error Segmentation fault",
             "error PANIC: rejected: OBL-X: no"]
    for mode in [*modes, "hang"]:
        limit = ["--timeout", "4"] if mode == "hang" else []
        base = t.tools(HC_CHECK=t.fake(t.args.checker, sierra_casm_complete=mode))
        t.later(t.certify, path, *limit, result="error", env=base)
        other = t.tools(HC_CHECK=t.fake(t.args.checker, sierra_casm_semantic=mode, sierra_casm_safe=mode))
        t.later(absent, t, path, limit, other)
        t.later(t.certify, path, *limit, "--require", "typed-family", result="error", env=other)
        source = t.tools(HC_CHECK=t.fake(t.args.checker, source_sierra=mode, source_casm=mode))
        t.later(sourceless, t, path, limit, source)
        # Without the names of the functions, no claim about the source counts.
        names = t.tools(HC_CHECK=t.fake(t.args.checker, source_names=mode))
        t.later(sourceless, t, path, limit, names)
        t.later(t.certify, path, *limit, "--require", "source-to-casm", result="error", env=names)
        t.later(t.certify, path, *limit, "--require", "source-to-casm", result="error", env=source)
        back = t.tools(HC_HS=t.fake(t.args.hs, compile=mode))
        t.later(t.certify, path, *limit, result="error", env=back)
        front = t.tools(HC_HS=t.fake(t.args.hs, compile_cairo=mode))
        t.later(t.certify, path, *limit, result="error", env=front)
    refuse = t.tools(HC_CHECK=t.fake(t.args.checker, sierra_casm_complete="error x: rejected: OBL-X: no"))
    t.later(t.certify, path, result="not-certified", env=refuse)
    for name in ("HC_CHECK", "HC_HS", "HC_ORACLE"):
        t.later(t.certify, path, result="error", env=t.tools(**{name: "/nonexistent/tool"}))


def absent(t, path, limit, env) -> None:
    report = t.certify(path, *limit, result="certified", env=env)
    for name in ("sierra-casm-semantic", "sierra-casm-safe"):
        require(row(report, name)["status"] == "failed", f"{name} did not fail")
    require(not {"typed", "typed-family", "safe-typing"} & set(report["claims"]), "a claim without a check")


def sourceless(t, path, limit, env) -> None:
    report = t.certify(path, *limit, result="certified", env=env)
    for name in ("source-sierra", "source-casm"):
        require(row(report, name)["status"] == "failed", f"{name} did not fail")
    require(not report["source_covered"], "a claim about the source without a check")


def mismatches(t: Tests, path: Path) -> None:
    """Files that belong to another program, and a source that changes under our hands."""
    for flag, key in (("-o", "bytecode"), ("--cert-v1", "statements"), ("--gas-meta", "gas")):
        hs = t.fake(t.args.hs, compile=f"file {flag} {key}")
        t.later(t.certify, path, result="error", env=t.tools(HC_HS=hs))
    for flag, key in (("--lir", "functions"), ("--lir-cert", "functions"), ("--lir-cert", "sierra_sha256")):
        hs = t.fake(t.args.hs, compile_cairo=f"file {flag} {key}")
        t.later(not_certified, t, path, t.tools(HC_HS=hs))
    oracle = t.fake(t.args.oracle, gas_costs="file -o sierra_sha256")
    t.later(t.certify, path, result="error", env=t.tools(HC_ORACLE=oracle))
    copy = program(t.work, "edited.cairo", path.read_text())
    hs = t.fake(t.args.hs, compile_cairo="edit source")
    t.later(t.certify, copy, result="error", env=t.tools(HC_HS=hs))


def not_certified(t, path, env) -> None:
    """A wrong lowered form must never give the claim that depends on it."""
    command = [t.args.hc, "certify", str(path), "--json", "--require", "lowered-to-sierra"]
    done = subprocess.run(command, env=env, capture_output=True, text=True, timeout=600)
    report = json.loads(done.stdout)
    require(done.returncode in (1, 2) and "lowered-to-sierra" not in report["claims"],
            f"a changed lowered form was accepted: {report['reasons']}")


def refusals(t: Tests) -> None:
    """A refusal is an answer: it has a reason and a place."""
    cases = [
        ("type.cairo", "fn main() -> u32 {\n    let x: felt252 = 1; x\n}\n", (2, 25), "FE-SEM-1"),
        ("syntax.cairo", "fn main() -> u32 {\n    1 +\n}\n", (3, 1), "FE-SYN"),
        ("empty.cairo", "", None, "FE-SEM-0"),
        ("generic.cairo", "fn f<T, +Drop<T>>(x: T) {}\n", None, "FE-SEM-0"),
        ("module.cairo", "mod absent;\nfn main() {}\n", (1, 1), "FE-SYN-6"),
    ]
    for name, text, place, code in cases:
        path = program(t.work, f"refused/{name}", text)
        report = t.certify(path, result="not-certified")
        why = report["units"][0]["refusal"]
        require(why["reason"].startswith(code) and why["help"], f"{name}: {why}")
        require(("nothing to compile" in why["help"]) == (code == "FE-SEM-0"), f"{name}: {why['help']}")
        found = why["place"] and (why["place"]["line"], why["place"]["column"])
        require(place is None or found == place, f"{name}: expected {place}, got {why}")
        require(place is None or why["place"]["file"] == str(path), f"{name}: wrong file")
    # The report names the edition of the run. Another edition may accept the same file.
    path = program(t.work, "refused/type.cairo", cases[0][1])
    unit = t.certify(path, result="not-certified")["units"][0]
    require(unit["edition"] == "2023_01" and "compiles in edition" not in unit["refusal"]["help"],
            f"edition: {unit}")
    point = "#[derive(Copy, Drop)]\nstruct P { x: u32 }\nfn get(p: @P) -> u32 { STAR }\n" \
            "fn main() -> u32 { get(@P { x: 3 }) }\n"
    for body, wrong, right in (("p.x", "2023_01", "2025_12"), ("*p.x", "2025_12", "2024_07")):
        path = program(t.work, f"refused/edition-{wrong}.cairo", point.replace("STAR", body))
        unit = t.certify(path, "--edition", wrong, result="not-certified")["units"][0]
        require(unit["edition"] == wrong and f"compiles in edition {right}" in unit["refusal"]["help"],
                f"another edition: {unit}")
        t.certify(path, "--edition", right, result="certified")
    # The error is in the second file, and the front end names only the first one.
    text = "\npub fn f(x: u32) -> felt252 {\n  let a = array![x];\n  (*a.at(0)).into()\n}\n"
    other = program(t.work, "two/inner.cairo", text.replace("(*a.at(0))", "a.at(0)"))
    main = program(t.work, "two/main.cairo", "mod inner;\nfn main(x: u32) -> felt252 { inner::f(x) }\n")
    why = t.certify(main, result="not-certified")["units"][0]["refusal"]
    require(why["place"] and why["place"]["file"] == str(other) and why["place"]["line"] == 4, str(why))
    other.write_text(text)
    report = t.certify(main, result="certified")
    require(set(report["units"][0]["sources"]) == {str(other), str(main)}, "sources of two files")
    require(not report["source_covered"], "a check of one file covers two files")
    for name in ("source-check-metered", "source-sierra", "source-casm"):
        require(row(report, name)["status"] == "not applicable", f"{name} with two source files")


def printed(t: Tests, *args) -> str:
    """The report for people, as one line."""
    done = subprocess.run([t.args.hc, "certify", *map(str, args)], env=t.tools(), capture_output=True, text=True)
    return " ".join(done.stdout.split())


def warnings(t: Tests) -> None:
    """A warning does not stop a program, as in Scarb. An error comes before the warning that it causes."""
    path = program(t.work, "hints/unused.cairo", "fn main() -> u32 {\n    let count = 2;\n    1\n}\n")
    place = {"file": str(path), "line": 2, "column": 9, "function": None, "inside": None}
    unit = t.certify(path, result="certified")["units"][0]
    require(unit["warnings"] == [{"text": "unused variable count", "place": place}], f"warnings: {unit['warnings']}")
    require(f"unused variable count, at {path}:2:9" in printed(t, path), "the text hides a warning")
    many = "".join(f"    let x{n} = {n}_u32;\n" for n in range(12))
    path = program(t.work, "hints/many.cairo", f"fn main() -> u32 {{\n{many}    1\n}}\n")
    require(len(t.certify(path, result="certified")["units"][0]["warnings"]) == 12, "all warnings in JSON")
    shown = printed(t, path)
    require("unused variable x9" in shown and "x10" not in shown and "and 2 more" in shown, f"many warnings: {shown}")
    path = program(t.work, "hints/typo.cairo", "fn main() -> u32 {\n    let count = 2;\n    conut\n}\n")
    why = t.certify(path, result="not-certified")["units"][0]["refusal"]
    require("conut" in why["reason"] and why["place"]["line"] == 3, f"a warning hides the error: {why}")
    # The help blames the program only because the official compiler refuses it too.
    require("refuses it too: error[" in why["help"], f"blame: {why['help']}")
    alone = t.certify(path, result="not-certified", env=t.tools(HC_ORACLE="/usr/bin/false"))["units"][0]["refusal"]
    require("Correct the program" not in alone["help"] and "hc-oracle compile" in alone["help"], f"blame: {alone['help']}")
    moved = "fn f(a: Array<u32>) -> u32 {\n    let b = a;\n    a.len() + b.len()\n}\nfn main() -> u32 { f(array![1]) }\n"
    why = t.certify(program(t.work, "hints/moved.cairo", moved), result="not-certified")["units"][0]["refusal"]
    require(why["place"]["line"] == 3 and "`a`, moved at 2:13" in why["reason"], f"place of a move: {why}")
    # The other commands keep the strict default of the official compiler, and have an option.
    for front in ("native", "upstream"):
        source, sierra = t.work / "hints/unused.cairo", t.work / f"hints/{front}.json"
        command = [t.args.hc, "compile-cairo", source, "-o", sierra, "--frontend", front]
        done = subprocess.run(command, env=t.tools(), capture_output=True, text=True)
        require(done.returncode == 1 and not sierra.exists(), f"{front}: a warning without the option: {done}")
        done = subprocess.run([*command, "--allow-warnings"], env=t.tools(), capture_output=True, text=True)
        require(done.returncode == 0 and sierra.exists(), f"{front}: an allowed warning: {done}")
        require("warning" in done.stderr.lower() and "count" in done.stderr, f"{front} hides a warning: {done.stderr}")
    env = t.tools(HC_SCARB=str(scarb_program(UPSTREAM_VERSION)))
    root = t.work / "hints/project"
    program(root, "src/lib.cairo", "fn main() -> u32 {\n    let count = 2;\n    1\n}\n")
    program(root, "Scarb.toml", PACKAGE.format("p"))
    unit = t.certify(root, result="certified", env=env)["units"][0]
    require(len(unit["warnings"]) == 1 and unit["edition"] == "2024_07", f"a project: {unit}")
    program(root, "Scarb.toml", PACKAGE.format("p") + "\n[cairo]\nallow-warnings = false\n")
    why = t.certify(root, result="not-certified", env=env)["units"][0]["refusal"]
    require("allow-warnings = false" in why["help"], f"a strict project: {why}")


def first_lines(t: Tests) -> None:
    """The report says at the top which code and which edition it is about, and what a new user can do."""
    private = "mod bank {\n    fn secret() -> u32 { 7 }\n}\nfn main() -> u32 { bank::secret() }\n"
    path = program(t.work, "first/private.cairo", private)
    report = t.certify(path, result="certified")
    notes = " ".join(report["notes"])
    require(report["units"][0]["edition"] == "2023_01" and "--edition" in notes and "`pub`" in notes, f"edition: {notes}")
    require("hc made the code that was checked" in notes and "Scarb" in notes, f"whose code: {notes}")
    shown = printed(t, path)
    require(shown.index("hc made the code") < shown.index("What is proved"), "the note comes too late")
    why = t.certify(path, "--edition", "2025_12", result="not-certified")["units"][0]["refusal"]
    require("private" in why["reason"] and why["place"]["line"] == 4, f"a later edition: {why}")
    public = program(t.work, "first/public.cairo", private.replace("fn secret", "pub fn secret"))
    report = t.certify(public, "--edition", "2025_12", "-o", t.work / "first/out", result="certified")
    require(report["units"][0]["edition"] == "2025_12" and len(report["notes"]) == 1, f"notes: {report['notes']}")
    require(str(t.work / "first/out") in report["notes"][0], f"the directory of the code: {report['notes']}")
    contract = "#[starknet::contract]\nmod c {\n    #[storage]\n    struct Storage { x: u32 }\n" \
               "    #[external(v0)]\n    fn f(self: @ContractState) -> u32 { 1 }\n}\n"
    notes = " ".join(t.certify(program(t.work, "first/contract.cairo", contract), result="certified")["notes"])
    require("NOT about the class" in notes and ".contract_class.json" in notes, f"a contract: {notes}")
    printing = 'fn main() -> u32 {\n    let x = 5_u32;\n    println!("Hello, {x}!");\n    x\n}\n'
    t.certify(program(t.work, "first/hello.cairo", printing), result="certified")
    # `scarb new` makes an executable.
    env = t.tools(HC_SCARB=str(scarb_program(UPSTREAM_VERSION)))
    root = t.work / "first/executable"
    manifest = '[package]\nname = "hello"\nversion = "0.1.0"\nedition = "2025_12"\n\n[executable]\n\n[cairo]\n' \
               'enable-gas = false\n\n[dependencies]\ncairo_execute = "2.22.0"\n'
    program(root, "Scarb.toml", manifest)
    program(root, "src/lib.cairo", '#[executable]\nfn main() {\n    println!("Hello, World!");\n}\n')
    gaps = t.certify(root, result="certified", env=env)["not_covered"]
    require(any("#[executable]" in gap for gap in gaps), f"an executable: {gaps}")
    done = subprocess.run([t.args.hc, "build", "--manifest-path", root / "Scarb.toml", "-o", t.work / "first/built"], env=env, capture_output=True, text=True)
    require(done.returncode != 0 and "[lib]" in done.stderr and "is an executable" in done.stderr, f"hc build: {done}")
    # The advice works.
    program(root, "Scarb.toml", manifest.replace("[executable]", "[lib]").replace('cairo_execute = "2.22.0"\n', ""))
    program(root, "src/lib.cairo", 'fn main() {\n    println!("Hello, World!");\n}\n')
    t.certify(root, result="certified", env=env)
    for args in ((root, "--edition", "2024_07"),):
        reasons = t.certify(*args, result="error", env=env)["reasons"]
        require("Scarb.toml" in " ".join(reasons), f"the edition of a project: {reasons}")


def places(t: Tests) -> None:
    """A refused statement leads to the user's line, also when library code holds it."""
    report = t.certify(CORPUS / "loop_sum/program.cairo", "--require", "typed", result="not-certified")
    require(report["required"] == [{"claim": "typed", "reached": False}], "required claims")
    text = (CORPUS / "uint_narrow/program.cairo").read_text().splitlines()
    place = row(t.certify(CORPUS / "uint_narrow/program.cairo", result="certified"),
                "sierra-casm-semantic")["place"]
    require(place and place["file"].endswith("program.cairo") and 0 < place["line"] <= len(text), str(place))


def premises(t: Tests) -> None:
    """Each counted assumption has its places, and says which of them the checker proves."""
    def assumed(unit, name):
        found = [a for a in unit["assumptions"] if a["name"] == name]
        require(len(found) == 1, f"no assumption {name}")
        return found[0]

    def shown(path) -> str:
        text = subprocess.run([t.args.hc, "certify", path], env=t.tools(), capture_output=True, text=True).stdout
        return " ".join(text.split())

    # Here a function returns numbers whose range its caller has to check.
    path = CORPUS / "blake_guarantees/program.cairo"
    row = assumed(t.certify(path, result="certified")["units"][0], "deferred")
    (place,) = row["places"]
    lines = [n for n, line in enumerate(path.read_text().splitlines(), 1) if "u128_to_u32_guarantees(" in line]
    require((row["count"], row["closed"], place["function"], place["operation"]) ==
            (4, 0, "program::program::message", "u128_to_u32_guarantees"), f"an open check: {row}")
    require(place["file"].endswith("program.cairo") and set(place["lines"]) <= set(lines), f"lines: {place} {lines}")
    text = shown(path)
    require("In: u128_to_u32_guarantees 4x, program::program::message, " in text, "no place in the text")
    require("Closed: " not in text, "the text closes a check that the program leaves open")
    # Here the program finishes all of them itself.
    path = CORPUS / "u512_divmod/program.cairo"
    row = assumed(t.certify(path, result="certified")["units"][0], "deferred")
    require(row["count"] == row["closed"] > 1, f"closed checks: {row}")
    require("Closed: the checker proves it for all of these places" in shown(path), "a closed check in the text")
    # The checker proves that a print changes nothing in the program. That is not a proof about the output.
    path = CORPUS / "debug_branch/program.cairo"
    row = assumed(t.certify(path, result="certified")["units"][0], "external_debug")
    require(row["count"] > row["closed"] == 0 and "Closed: " not in shown(path), f"debug output: {row}")
    # A class has no names in its program, but its debug data name the functions.
    unit = t.certify(t.class_file, result="certified")["units"][0]
    calls = assumed(unit, "external_system")["places"]
    require({p["operation"] for p in calls} >= {"storage_read_syscall", "storage_write_syscall"}, f"calls: {calls}")
    require(all("hello_starknet" in p["function"] for p in calls), f"functions: {calls}")
    points = {p["name"]: p["open_assumptions"]["external_system"] for p in unit["entry_points"]}
    reads = {name: sum(p["count"] for p in calls if p["function"].endswith(f"::{name}")) for name in points}
    require(all(points[name] >= n for name, n in reads.items()) and any(reads.values()), f"{points} {reads}")
    require(points["get_balance"] < points["increase_balance"], f"assumptions of the entry points: {points}")
    require("can reach the assumptions " in shown(t.class_file), "the entry points in the text")


def projects(t: Tests) -> None:
    """A workspace gives one entry for each target, and only the claims that all of them have."""
    scarb = {"HC_SCARB": str(scarb_program(UPSTREAM_VERSION))}
    package = PACKAGE
    root = t.work / "workspace"
    program(root, "Scarb.toml", '[workspace]\nmembers = ["one", "two"]\n')
    program(root, "one/Scarb.toml", package.format("one"))
    program(root, "one/src/lib.cairo", "fn main(x: felt252) -> felt252 { x + 1 }\n")
    program(root, "two/Scarb.toml", package.format("two"))
    program(root, "two/src/lib.cairo", "mod part;\nfn main(x: u32) -> u32 { part::f(x) }\n")
    part = program(root, "two/src/part.cairo", "pub fn f(x: u32) -> u32 {\n    x + 1\n}\n")
    env = t.tools(**scarb)
    report = t.certify(root, result="certified", env=env)
    require([u["name"] for u in report["units"]] == ["one.lib.one", "two.lib.two"], "targets")
    require("source-to-casm" in {c for k in report["units"][0]["checks"] for c in k["claims"]}
            and not report["source_covered"], "one covered target covers the workspace")
    require(set(report["units"][1]["sources"]) == {str(part), str(part.with_name("lib.cairo"))}, "sources")
    t.certify(root / "Scarb.toml", "-p", "one", "--require", "source-to-casm", result="certified", env=env)
    t.certify(root, "-p", "three", result="error", env=env)
    t.certify(root, result="error", env=t.tools(HC_SCARB="/bin/echo"))
    part.write_text("pub fn f(x: u32) -> u32 {\n    x + y\n}\n")
    report = t.certify(root, result="not-certified", env=env)
    place = report["units"][1]["refusal"]["place"]
    require(place and (place["file"], place["line"]) == (str(part), 2), f"place in a project: {place}")
    contract = t.work / "contract"
    program(contract, "Scarb.toml", package.format("c").replace("[lib]\nsierra = true", "[dependencies]\n"
            'starknet = "2.22.0"\n\n[[target.starknet-contract]]'))
    program(contract, "src/lib.cairo", "#[starknet::contract]\nmod c { #[storage] struct Storage {} }\n")
    why = t.certify(contract, result="not-certified", env=env)["units"][0]["refusal"]
    require("contract_class.json" in why["help"], f"help for a contract: {why}")


PACKAGE = '[package]\nname = "{}"\nversion = "0.1.0"\nedition = "2024_07"\n\n[lib]\nsierra = true\n'
TEN, TWELVE = (f"fn main(x: felt252) -> felt252 {{ x + {n} }}\n" for n in (10, 12))


def bank(t, lib, old=TWELVE, **more) -> Path:
    """A project whose src/old.cairo is a file of its own, which only `lib` can make a part of the program."""
    root = own_folder(t)
    for name, text in {"Scarb.toml": PACKAGE.format("bank"), "src/lib.cairo": lib, "src/old.cairo": old, **more}.items():
        program(root, name, text)
    return root


def lying_projects(t: Tests) -> None:
    """hc finds the files of a project from Scarb and the text. The list from the front end must fit."""
    other = {"two/Scarb.toml": PACKAGE.format("two"), "two/src/lib.cairo": "pub fn main(x: felt252) -> felt252 { x + 12 }\n"}
    depends = {**other, "Scarb.toml": PACKAGE.format("bank") + '\n[dependencies]\ntwo = { path = "two" }\n'}
    members = {**other, "Scarb.toml": PACKAGE.format("bank") + '\n[workspace]\nmembers = ["two"]\n'}
    lib, old, two = "src/lib.cairo", "src/old.cairo", "two/src/lib.cairo"
    lacks, stray = "the first file, and the list lacks it", "no `mod` line leads to it"
    # The files, the texts that the front end compiles, the files that it hides and adds, and a part of the error.
    cases = [
        ("omitted root", (TEN, TWELVE, {}), {lib: "mod old;\n"}, [lib], [], lacks),
        ("no file at all", (TEN, TWELVE, {}), {lib: TWELVE}, [lib], [], lacks),
        ("omitted root with a declared module", ("mod old;\n" + TEN, TWELVE, {}), {lib: "mod old;\n"}, [lib], [], lacks),
        ("stray file", (TEN, TWELVE, {}), {lib: "mod old;\n"}, [], [], stray),
        ("stray file in a comment", ("// mod old;\n" + TEN, TWELVE, {}), {lib: "mod old;\n"}, [], [], stray),
        ("stray file beside the right program", (TEN, TWELVE, {}), {}, [], [old], stray),
        ("stray file in another corelib/src", (TEN, TWELVE, {"src/corelib/src/x.cairo": TWELVE}), {}, [],
         ["src/corelib/src/x.cairo"], stray),
        ("hidden stray file", (TEN, TWELVE, {}), {lib: "mod old;\n"}, [old], [], None),
        ("another text", (TEN, TWELVE, {}), {lib: TWELVE}, [], [], None),
        ("declared module", ("mod old;\n" + TEN, TWELVE, {}), {}, [], [], None),
        ("hidden module", ("mod old;\n" + TEN, TWELVE, {}), {lib: TWELVE}, [old], [], None),
        ("hidden module below a path", ('#[path("old.cairo")]\nmod x;\n' + TEN, TWELVE, {}), {lib: TWELVE}, [old], [], None),
        ("module in the file", ("mod old { fn f() {} }\n" + TEN, TWELVE, {}), {lib: TEN}, [], [], None),
        ("second component", (TEN, TWELVE, depends), {}, [], [], None),
        ("hidden second component", (TEN, TWELVE, depends), {lib: TWELVE}, [two], [], None),
        ("second component as the program", (TEN, TWELVE, depends), {lib: other[two]}, [lib], [two], lacks),
        ("other target", (TEN, TWELVE, members), {lib: other[two]}, [lib], [two], "unbound native source"),
    ]
    env = t.tools(HC_SCARB=str(scarb_program(UPSTREAM_VERSION)))
    for flags in ([], ["--no-gas"]):
        for case in cases:
            t.later(lying_project, t, env, flags, *case)
        t.later(honest_project, t, env, flags)
        for restore in ("front end", "second backend", None):
            t.later(writing_front_end, t, env, flags, "one", "two", restore)
        t.later(writing_front_end, t, env, flags, "two", "one", None)
        t.later(late_change, t, env, flags)
    t.later(module_files, t, env)
    t.later(scarb_messages, t, env)


def lying_project(t, env, flags, label, given, texts, hide, show, error) -> None:
    lib, old, more = given
    root = bank(t, lib, old, **more)
    plan = program(root, "plan.json", json.dumps({"texts": {str(root / name): text for name, text in texts.items()},
                                                  "hide": [str(root / name) for name in hide],
                                                  "show": [str(root / name) for name in show]}))
    env = env | {"HC_HS": t.fake(t.args.hs, compile_cairo=f"project {plan}")}
    where = f"{label} {flags}"
    for claim in ("source-to-sierra", "source-to-casm", "source-to-casm-exact", None):
        required = ["--require", claim] if claim else []
        result = "error" if error else "not-certified" if claim else "certified"
        report = t.certify(root, "-p", "bank", *flags, *required, result=result, env=env)
        require(not report["source_covered"], f"{where}: {report['claims']}")
        require(not error or error in " ".join(report["reasons"]), f"{where}: {report['reasons']}")
    if not error:
        require(all(c["status"] in ("refused", "not applicable") for c in report["units"][0]["checks"]
                    if c["id"] in SOURCE_CHECKS), f"{where}: a check about the source accepts")


def writing_front_end(t, env, flags, during, member, restore) -> None:
    """hc reads all members before the front end runs, and compares them after the last program."""
    root = own_folder(t)
    program(root, "Scarb.toml", '[workspace]\nmembers = ["one", "two"]\n')
    for name in ("one", "two"):
        program(root, f"{name}/Scarb.toml", PACKAGE.format(name))
        program(root, f"{name}/src/lib.cairo", TEN)
    path = root / member / "src/lib.cairo"
    plan = program(root, "plan.json", json.dumps({"path": str(path), "state": str(root / "compiled"), "during": during,
                                                  "restore": restore, "old": TEN, "new": TWELVE}))
    env = env | {"HC_HS": t.fake(t.args.hs, compile_cairo=f"member {plan}", compile=f"member {plan}")}
    # Only this one leaves the right text at each comparison. hc then has the right text, and refuses the program.
    hidden = restore == "front end"
    for claim in ("source-to-casm-exact", None):
        path.write_text(TEN)
        (root / "compiled").unlink(missing_ok=True)
        required = ["--require", claim] if claim else []
        result = "error" if not hidden else "not-certified" if claim else "certified"
        report = t.certify(root, *flags, *required, result=result, env=env)
        where = f"{member} changed during {during}, restored by {restore}, {flags}"
        require(not report["source_covered"], f"{where}: {report['claims']}")
        require(hidden or "changed during the run" in " ".join(report["reasons"]), f"{where}: {report['reasons']}")
        if hidden:
            unit = next(u for u in report["units"] if u["name"] == f"{member}.lib.{member}")
            require(path.read_text() == TEN and unit["sources"] == {str(path): hashlib.sha256(TEN.encode()).hexdigest()},
                    f"{where}: the report names another text")
            require(all(c["status"] in ("refused", "not applicable") for c in unit["checks"] if c["id"] in SOURCE_CHECKS),
                    f"{where}: a check about the source accepts")


def late_change(t, env, flags) -> None:
    """The last programs change the input. Every kind of input is compared after them."""
    root, alone = bank(t, TEN), program(own_folder(t), "p.cairo", TEN)
    for given, path in ((root, root / "src/lib.cairo"), (root, root / "Scarb.toml"),
                        (alone, alone)):
        checker = t.fake(t.args.checker, source_casm=f"append {path}")
        reasons = " ".join(t.certify(given, *flags, result="error", env=env | {"HC_CHECK": checker})["reasons"])
        require("changed during the run" in reasons, f"{path}: {reasons}")


def scarb_messages(t, env) -> None:
    """Scarb prints warnings before its answer. HC_CORELIB cannot be used with a project."""
    root = bank(t, TEN)
    with (root / "Scarb.toml").open("a") as file:
        file.write('path = "src/other.cairo"\n\n[experimental-features]\n')
    done = subprocess.run([t.args.hc, "certify", root, "--require", "source-to-casm-exact", "--json"], env=env,
                          capture_output=True, text=True)
    require(done.returncode == 0 and json.loads(done.stdout)["result"] == "certified", f"warnings of Scarb: {done}")
    require("unknown manifest field `lib.path`" in done.stderr, f"hc hides the warnings of Scarb: {done.stderr}")
    library = str(corelib())
    reasons = " ".join(t.certify(bank(t, TEN), result="error", env=env | {"HC_CORELIB": library})["reasons"])
    require("unset HC_CORELIB" in reasons, f"a project with HC_CORELIB: {reasons}")
    t.certify(bank(t, TEN), *OFFICIAL, result="error", env=env | {"HC_CORELIB": library})
    missing = " ".join(t.certify(bank(t, TEN), result="error", env=env | {"HC_SCARB": "/nowhere/scarb"})["reasons"])
    require("A project needs Scarb 2.22.0" in missing, f"no Scarb: {missing}")
    broken = bank(t, TEN)
    with (broken / "Scarb.toml").open("a") as file:
        file.write("broken = [\n")
    reasons = " ".join(t.certify(broken, result="error", env=env)["reasons"])
    require("Scarb metadata failed: error: failed to parse manifest" in reasons, f"a broken Scarb.toml: {reasons}")


def honest_project(t, env, flags) -> None:
    root = bank(t, TEN)
    report = t.certify(root, *flags, "--require", "source-to-casm-exact", result="certified", env=env)
    require(set(report["units"][0]["sources"]) == {str(root / "src/lib.cairo")}, f"files: {report['units'][0]['sources']}")
    require(row(report, "source-names")["receipt"]["module"] == "bank", "the module of a project")


def module_files(t, env) -> None:
    """Every way to name a file. The front end must read the files that hc finds."""
    lib = 'mod a;\nmod b { pub mod c; #[path("odd/d.cairo")] pub mod d; }\n#[path("odd/e.cairo")]\nmod e;\n' \
          "fn main(x: u32) -> u32 { a::f::f(b::c::f(b::d::f(e::f(x)))) }\n"
    add = "pub fn f(x: u32) -> u32 { x + 1 }\n"
    files = {"src/a.cairo": "pub mod f;\n", "src/a/f.cairo": add, "src/b/c.cairo": add, "src/odd/d.cairo": add,
             "src/odd/e.cairo": add}
    root = bank(t, lib, add, **files)
    report = t.certify(root, result="certified", env=env)
    wanted = {str(root / name) for name in [*files, "src/lib.cairo"]}
    require(set(report["units"][0]["sources"]) == wanted, f"files: {report['units'][0]['sources']}")
    # The official front end finds each file in its place, so it makes the same functions.
    size = t.certify(root, *OFFICIAL, result="certified", env=env)["units"][0]["functions"]
    require(size == report["units"][0]["functions"], f"{size} functions from the official front end")
    alone = t.certify(root / "src/lib.cairo", *OFFICIAL, result="certified")
    require(set(alone["units"][0]["sources"]) == wanted, f"files without Scarb: {alone['units'][0]['sources']}")
    alone = t.certify(root / "src/lib.cairo", result="certified")
    require(set(alone["units"][0]["sources"]) == wanted, f"files without Scarb: {alone['units'][0]['sources']}")


OFFICIAL = ("--frontend", "upstream")
# Our front end does not know `pow`.
POW = 'use core::num::traits::Pow;\n\n'
HELLO = POW + 'fn main() {\n    println!("{}", 2_u32.pow(10));\n}\n'


def official(t: Tests) -> None:
    """Programs that only the official front end compiles. Nothing is ever claimed about their source."""
    hello = program(t.work, "official/it's hello.cairo", HELLO)
    report = t.certify(hello, result="not-certified")
    require(report["frontend"] == "native" and "does not support" in report["units"][0]["refusal"]["help"], f"hello: {report}")
    offer = report["suggestion"]
    require("official Cairo" in offer["text"] and "none about the source" in offer["text"], f"offer: {offer}")
    # The command works as it is, and the text report has it on one line.
    words = shlex.split(offer["command"])
    require(words == [t.args.hc, "certify", str(hello), "--json", *OFFICIAL], f"command: {words}")
    done = subprocess.run(words, env=t.tools(), capture_output=True, text=True, check=True)
    require(json.loads(done.stdout)["claims"] == ["sierra-to-casm"], "the command in the offer")
    text = subprocess.run([t.args.hc, "certify", hello], env=t.tools(), capture_output=True, text=True).stdout
    require(any(shlex.split(line)[-2:] == list(OFFICIAL) for line in text.splitlines() if "--frontend" in line), text)
    kept = t.work / "official/kept"
    report = t.certify(hello, *OFFICIAL, "--require", "sierra-to-casm", "-o", kept, result="certified")
    names = {path.name for path in kept.iterdir()}
    require(names == {f"{x}.json" for x in ("sierra", "casm", "cert", "gas", "costs", "report")}, f"kept: {names}")
    require(any("official Cairo" in gap and "source" in gap for gap in report["not_covered"]), report["not_covered"])
    text = subprocess.run([t.args.hc, "certify", hello, *OFFICIAL], env=t.tools(), capture_output=True, text=True).stdout
    require("  The Cairo source is NOT covered.\n" in text and "Front end: official" in text, text)
    # Our front end reaches every claim about this one.
    simple = program(t.work, "official/simple.cairo", TEN)
    t.certify(simple, "--require", "source-to-casm-exact", result="certified")
    require(set(t.certify(simple, *OFFICIAL, result="certified")["claims"]) <= BACK, "a claim about the source")
    for claim in ("source-to-casm", "source-to-casm-honest", "source-to-sierra", "lowered-to-sierra"):
        reasons = " ".join(t.certify(simple, *OFFICIAL, "--require", claim, result="error")["reasons"])
        require("no claim about the source" in reasons, f"{claim}: {reasons}")
        offer = t.certify(hello, "--require", claim, result="not-certified")["suggestion"]
        require(offer is None, f"an offer that cannot reach {claim}")
    # A warning stops neither front end. The official one reads the files that hc found.
    program(t.work, "official/part.cairo", "pub fn f() -> u32 {\n    let x = 5;\n    7\n}\n")
    warned = program(t.work, "official/main.cairo", "mod part;\nfn main() -> u32 { part::f() }\n")
    for flags in ((), OFFICIAL):
        unit = t.certify(warned, *flags, result="certified")["units"][0]
        require(len(unit["sources"]) == 2, f"sources: {unit['sources']}")
        given = [(Path(row["place"]["file"]).name, row["place"]["line"]) for row in unit["warnings"]]
        require(given == [("part.cairo", 2)], f"a warning {flags}: {unit['warnings']}")
    # The edition is the one of the option. `one` is private only in a later edition.
    hidden = program(t.work, "official/hidden.cairo", "mod m {\n    fn one() -> u32 { 1 }\n}\nfn main() -> u32 { m::one() }\n")
    require(t.certify(hidden, *OFFICIAL, result="certified")["units"][0]["edition"] == "2023_01", "the first edition")
    why = t.certify(hidden, *OFFICIAL, "--edition", "2024_07", result="not-certified")["units"][0]["refusal"]
    require("not visible" in why["reason"], f"a later edition: {why}")
    # Both front ends refuse these, so there is nothing to offer.
    wrong = program(t.work, "official/wrong.cairo", "fn main() -> u32 {\n    y\n}\n")
    report = t.certify(wrong, result="not-certified")
    help_ = report["units"][0]["refusal"]["help"]
    require("refuses it too: error[E0006]" in help_ and f"{wrong}:2:5" in help_, f"both refuse: {help_}")
    require(report["suggestion"] is None, "an offer for a wrong program")
    why = t.certify(wrong, *OFFICIAL, result="not-certified")["units"][0]["refusal"]
    require((why["place"]["file"], why["place"]["line"], why["place"]["column"]) == (str(wrong), 2, 5), f"place: {why}")
    contract = program(t.work, "official/contract.cairo", "#[starknet::contract]\nmod c {\n    #[storage]\n"
                       "    struct Storage { n: u32 }\n    #[external(v0)]\n    fn get(self: @ContractState) -> u32 "
                       "{ self.n.read() }\n}\n")
    generic = program(t.work, "official/generic.cairo", "fn f<T, +Drop<T>>(x: T) {}\n")
    for path, text in ((contract, "contract_class.json"), (generic, "nothing to compile")):
        for flags in ((), OFFICIAL):
            report = t.certify(path, *flags, result="not-certified")
            require(text in report["units"][0]["refusal"]["help"] and not report["suggestion"], f"{path}: {report}")


def official_projects(t: Tests) -> None:
    """A new Scarb project is an executable that prints. The settings of its crates are used."""
    env = t.tools(HC_SCARB=str(scarb_program(UPSTREAM_VERSION)))
    root = t.work / "executable"
    manifest = '[package]\nname = "hello"\nversion = "0.1.0"\nedition = "2025_12"\n\n[executable]\n\n[cairo]\n' \
               'enable-gas = false\n\n[dependencies]\ncairo_execute = "2.22.0"\nhelp = { path = "../help" }\n'
    program(root, "Scarb.toml", manifest)
    lib = program(root, "src/lib.cairo", POW + '#[executable]\nfn main() {\n    println!("{}", help::one().pow(2));\n}\n')
    program(t.work, "help/Scarb.toml", PACKAGE.format("help"))
    program(t.work, "help/src/lib.cairo", "pub fn one() -> u32 {\n    1\n}\n")
    report = t.certify(root, result="not-certified", env=env)
    require(report["suggestion"] and "does not support" in report["units"][0]["refusal"]["help"], f"an executable: {report}")
    report = t.certify(root, *OFFICIAL, result="certified", env=env)
    unit = report["units"][0]
    require(not unit["metered"] and len(unit["sources"]) == 2, f"an executable: {unit}")
    require(any("#[executable]" in gap for gap in report["not_covered"]), report["not_covered"])
    # Without the output, our front end compiles it too.
    lib.write_text("#[executable]\nfn main() -> u32 {\n    help::one()\n}\n")
    report = t.certify(root, "--require", "lowered-to-sierra", result="certified", env=env)
    require(any("#[executable]" in gap for gap in report["not_covered"]), report["not_covered"])
    # A contract as a plain file is not the contract that Scarb builds, and a call of one is no contract.
    for source, noted in (("docs/guide/examples/counter/src/lib.cairo", True),
                          ("conformance/corpus/sn_calls/program.cairo", False)):
        notes = t.certify(REPO / source, result="certified")["notes"]
        require(any("has a Starknet contract" in note for note in notes) == noted, f"{source}: {notes}")
    # `one` is private in an edition that has private items, and the other crate has such an edition.
    program(t.work, "help/src/lib.cairo", "fn one() -> u32 {\n    1\n}\n")
    why = t.certify(root, *OFFICIAL, result="not-certified", env=env)["units"][0]["refusal"]
    require("not visible" in why["reason"], f"an edition: {why}")


def optimizing(t: Tests) -> None:
    """hc optimize and hc verify offer the official front end too, and name a wrong path as the user typed it."""
    require(t.args.opt, "the group optimizing needs HC_OPT")
    env = t.tools(HC_OPT=t.args.opt, HC_SCARB=str(scarb_program(UPSTREAM_VERSION)))

    def run(*args, status=0) -> str:
        done = subprocess.run([str(arg) for arg in args], cwd=t.work, env=env, capture_output=True, text=True)
        require(done.returncode == status, f"{args}: exit code {done.returncode}: {done.stderr}")
        return done.stderr

    def offered(text: str) -> list[str]:
        """The command after `next:`, which works as it is."""
        lines = [line for line in text.splitlines() if line.startswith("next: ") and "--frontend" in line]
        require(len(lines) == 1, f"no command: {text}")
        return shlex.split(lines[0].split(": ", 2)[2])

    hello = program(t.work, "optimize/it's hello.cairo", HELLO)
    out = t.work / "optimize/out"
    rest = ["--against", hello, "--no-gas"]
    text = run(t.args.hc, "optimize", hello, "--no-gas", "-o", out, status=3)
    words = offered(text)
    require(words[-2:] == list(OFFICIAL), f"optimize: {text}")
    require(not out.exists(), "files of a refused program")
    run(*words)
    text = run(t.args.hc, "verify", out, *rest, status=3)
    words = offered(text)
    require(words == [str(arg) for arg in (t.args.hc, "verify", out, *rest, *OFFICIAL)], f"verify: {text}")
    run(*words)
    # The bundle of another program.
    other = program(t.work, "optimize/other.cairo", HELLO.replace("pow(10)", "pow(11)"))
    run(t.args.hc, "verify", out, "--against", other, "--no-gas", *OFFICIAL, status=1)
    wrong = program(t.work, "optimize/wrong.cairo", "fn main() -> u32 {\n    y\n}\n")
    text = run(t.args.hc, "optimize", wrong, "--no-gas", "-o", t.work / "none", status=2)
    require("refuses it too: error[E0006]" in text and "--frontend" not in text, f"both refuse: {text}")
    program(t.work, "two/Scarb.toml", '[workspace]\nmembers = ["a", "b"]\n')
    for name in "ab":
        program(t.work, f"two/{name}/Scarb.toml", PACKAGE.format(name))
        program(t.work, f"two/{name}/src/lib.cairo", TEN)
    text = run(t.args.hc, "optimize", "two", "--no-gas", *OFFICIAL, "-o", "none", status=2)
    require("two/Scarb.toml has 2 targets" in text and "a.lib.a, b.lib.b" in text, f"two targets: {text}")
    text = run(t.args.hc, "optimize", "two", "--no-gas", "-o", "none", status=3)
    require("Give its directory" in text and "--frontend" not in text, f"two packages: {text}")
    run(t.args.hc, "optimize", "two/a", "--no-gas", *OFFICIAL, "-o", "one")
    (t.work / "bare").mkdir()
    program(t.work, "data.json", "{}")
    program(t.work, "c.contract_class.json", "{}")
    for path, wanted in (("absent.cairo", "opening absent.cairo: No such file"), ("absent", "opening absent: No such file"),
                         ("bare", "bare has no Scarb.toml"), ("data.json", "add --sierra"),
                         ("c.contract_class.json", "add --contract")):
        for flags in ((), OFFICIAL):
            text = run(t.args.hc, "optimize", path, "--no-gas", *flags, "-o", "none", status=2)
            require(wanted in text and "FE-" not in text, f"{path}: {text}")
    text = run(t.args.hc, "verify", "absent", *rest, status=2)
    require("opening absent: No such file" in text, f"no bundle: {text}")
    require(not (t.work / "none").exists(), "files after an error")


def broken_official(t: Tests, hello: Path, mode) -> None:
    """Without an answer from hc-oracle there is no offer, and the run with the option proves nothing."""
    env = t.tools(HC_ORACLE=t.fake(t.args.oracle, **mode))
    report = t.certify(hello, result="not-certified", env=env)
    require(report["suggestion"] is None, f"{mode}: an offer without an answer")
    t.certify(hello, *OFFICIAL, result="error", env=env)


def lying_official(t: Tests) -> None:
    """hc-oracle fails, contradicts itself or changes a file."""
    hello = program(t.work, "lying/hello.cairo", HELLO)
    for mode in ({"compile_crates": "crash"}, {"compile_crates": "exit 1"}, {"compile_crates": "exit 0"},
                 {"compile_crates": "error panicked"}, {"compile_crates": "status 0 1"}, {"version": "print cairo-lang 2.21.0"}):
        t.later(broken_official, t, hello, mode)
    wrong = program(t.work, "lying/wrong.cairo", "fn main() -> u32 {\n    y\n}\n")
    env = t.tools(HC_ORACLE=t.fake(t.args.oracle, compile_crates="status 1 0"))
    t.certify(wrong, *OFFICIAL, result="error", env=env)
    env = t.tools(HC_ORACLE=t.fake(t.args.oracle, compile_crates=f"append {hello}"))
    reasons = " ".join(t.certify(hello, *OFFICIAL, result="error", env=env)["reasons"])
    require("changed during the run" in reasons, f"a file that changes: {reasons}")


def usage(t: Tests, class_file: Path) -> None:
    path = CORPUS / "loop_sum/program.cairo"
    other = program(t.work, "other.json", "{}")
    t.certify("/nonexistent.cairo", result="error")
    for args in [[t.work], [other], [REPO / "README.md"], [class_file, "--no-gas"],
                 [class_file, "--frontend", "native"], [CORPUS / "loop_sum/program.sierra.json"],
                 [class_file.with_name(class_file.name.replace(".contract_class", ".compiled_contract_class"))]]:
        report = t.certify(*args, result="error")
        require(report["code"] == "usage" and report["next"], f"{args}: {report['code']}: {report['reasons']}")
    reasons = " ".join(t.certify(CORPUS / "loop_sum/program.sierra.json", result="error")["reasons"])
    require("is a Sierra program and not a contract class" in reasons, f"a Sierra file: {reasons}")
    for args in [["--require", "everything"], ["--timeout", "0"], ["--frontend", "compare"]]:
        done = subprocess.run([t.args.hc, "certify", path, *args], capture_output=True)
        require(done.returncode == 2, f"usage error {args}")
    external = CORPUS / "sn_calls/program.cairo"
    t.certify(external, result="certified")
    report = t.certify(external, "--reject-external", result="not-certified")
    require("external_system" in " ".join(report["reasons"]), "external reason")


def files(t: Tests) -> None:
    """The kept files replay with the checker alone, and an uncertified run leaves none."""
    path, out, saved = CORPUS / "loop_sum/program.cairo", t.work / "kept", t.work / "report.json"
    report = t.certify(path, "-o", out, "--report", saved, result="certified")
    require(json.loads(saved.read_text()) == report == json.loads((out / "report.json").read_text()),
            "saved reports differ")
    names = [out / f"{n}.json" for n in ("sierra", "casm", "cert")]
    gas = ["--meta", out / "gas.json", "--costs", out / "costs.json", "--json"]
    lowered = ["--lir", out / "lir.json", out / "lir-cert.json"]
    for name, more in (("sierra-casm-complete", []), ("sierra-casm-semantic", lowered)):
        replay = subprocess.run([t.args.checker, name, *names, *more, *gas], capture_output=True, check=True)
        require(json.loads(replay.stdout) == row(report, name)["receipt"], f"{name} says something else")
    t.certify(path, "-o", out, result="error")
    # This is known before the first program starts, so nobody waits for it.
    late = t.certify(path, "-o", out, result="error", env=t.tools(HC_HS="/usr/bin/false", HC_CHECK="/usr/bin/false"))
    require("destination already exists" in " ".join(late["reasons"]), f"an existing directory: {late['reasons']}")
    # A report replaces no module, no manifest and no input, also if only the text of the program names it.
    root = t.work / "modules"
    root.mkdir()
    texts = {"lib.cairo": "mod other;\nfn main() -> felt252 { other::one() }\n",
             "other.cairo": "pub fn one() -> felt252 { 1 }\n", "Scarb.toml": "[package]\n"}
    for name, text in texts.items():
        (root / name).write_text(text)
    for name in texts:
        reasons = t.certify(root / "lib.cairo", "--report", root / name, result="error")["reasons"]
        require("would replace a" in " ".join(reasons), f"--report took {name}: {reasons}")
        require(all((root / n).read_text() == text for n, text in texts.items()), f"--report changed {name}")
    withheld = t.work / "withheld"
    t.certify(path, "--require", "source-to-casm-exact", "-o", withheld, result="not-certified")
    require(not withheld.exists(), "files of an uncertified run")
    for file, headline, covered in ((CORPUS / "array_ops/program.cairo", "Sierra to CASM", False),
                                    (path, "Cairo source to CASM (sound-only-words)", True)):
        text = subprocess.run([t.args.hc, "certify", file], env=t.tools(),
                              capture_output=True, text=True, check=True).stdout
        require(text.startswith(f"CERTIFIED: {headline}\n"), f"the headline of {file} is not {headline}")
        require(("The Cairo source is NOT covered." in text) != covered, f"{file}: the line about the source")


def capabilities(t: Tests) -> None:
    """Inventory never invokes an override, and hashes the same programs as a fresh report."""
    def read(env, tools=True):
        cmd = [t.args.hc, "version", "--json"]
        return json.loads(subprocess.check_output(cmd + (["--tools"] if tools else []), env=env))

    env = t.tools()
    result = read(env, tools=False)
    require(result["format"] == "hc-version/v1" and "programs" not in result, "version without inventory")
    require(result["cairo"] == [UPSTREAM_VERSION] and result["error_format"] == "hc-error/v1", "targets")
    require(result["certify"]["format"] == "hc-certify/v1", "certificate format")
    require("certify.casm" in result["certify"]["capabilities"], "compiled class comparison")
    require({"typed", "source-to-sierra", "source-to-sierra-transfer", "sierra-to-casm"}
            <= set(result["certify"]["claims"]), "claims")
    policies = ("transfer", "split", "surcharge")
    require(all(f"source-to-sierra-{p}" in result["certify"]["claims"] for p in policies), "recorded claims")
    command = [t.args.checker, "capabilities"]
    probe = subprocess.run([*command, "--json"], check=True, capture_output=True)
    expected = {"format": "hc-check-capabilities/v1", "commands": [f"source-sierra-{p}" for p in policies]}
    require(not probe.stderr and json.loads(probe.stdout) == expected, "checker capabilities")
    for bad in ([], ["--yaml"], ["--json", "--json"], ["--json", "extra.json"]):
        refused = subprocess.run([*command, *bad], capture_output=True)
        require(refused.returncode == 2 and not refused.stdout and b"usage: hc-check capabilities --json" in
                refused.stderr, f"bad checker capabilities arguments: {bad}")

    text = subprocess.check_output([t.args.hc, "version"], text=True)
    require(f"commit {result['commit'] or 'unknown'}" in text, "version without known revision")

    missing = str(t.work / "absent-checker")
    programs = read(t.tools(HC_CHECK=missing, HC_ORACLE=missing, O2_RUN=missing))["programs"]
    require({p["name"] for p in programs} == {"hc", "hc-check", "hc-oracle", "o2-run"}, "tool list")
    for p in programs:
        if p["name"] != "hc":
            require(not p["available"] and p["sha256"] is None and p["path"] is None, "missing tool")

    checker = t.fake(t.args.checker)
    runner = program(t.work, "inventory-runner", "#!/bin/sh\nexit 2\n")
    runner.chmod(0o755)
    env = t.tools(HC_CHECK=checker, O2_RUN=str(runner))
    rows = {p["name"]: p for p in read(env)["programs"]}
    require(rows["hc-check"]["path"] == checker and rows["o2-run"]["path"] == str(runner), "override")
    for p in rows.values():
        require(p["available"] and p["sha256"] == hashlib.sha256(Path(p["path"]).read_bytes()).hexdigest(),
                f"tool digest for {p['name']}")
    path = program(t.work, "inventory.cairo", "fn main(x: felt252) -> felt252 { x + x }\n")
    fresh = t.certify(path, "--no-gas", "--require", "typed", result="certified", env=env)
    require({p["name"] for p in fresh["programs"]} == set(rows) - {"o2-run"}, "runner in certification")
    for p in fresh["programs"]:
        require(p["sha256"] == rows[p["name"]]["sha256"], f"inventory disagrees with {p}")


def public_function(t: Tests) -> None:
    """The source claim names the checked item and binds even tokens erased in the core program."""
    digests = []
    for visibility, expr in [("", "x + x"), ("pub ", "x + x"), ("pub ", "x + 1")]:
        body = f"{visibility}fn main(x: felt252) -> felt252 {{ {expr} }}\n"
        path = program(t.work, "exported/main.cairo", body)
        report = t.certify(path, "--no-gas", "--require", "typed,source-to-sierra,source-to-casm-honest",
                           result="certified")
        unit = report["units"][0]
        digest = hashlib.sha256(body.encode()).hexdigest()
        require(unit["sha256"]["program.cairo"] == digest, "substituted source")
        for name in ["source-sierra", "source-casm"]:
            receipt = row(report, name)["receipt"]
            require(receipt["source_sha256"] == digest, f"{name} has a stale digest")
            proved = [p["functions"] for p in unit["proved"] if p["checked_by"] == name]
            require(proved and all(names == ["main::main::main"] for names in proved), f"{name} checked {proved}")
        proved = [(p["claim"], p["premises"]) for p in unit["proved"] if p["checked_by"] == "source-casm"]
        # The claim holds for every placement of memory, so it needs no premise about it. Its weaker form keeps
        # the row and the premise that it always had, because other programs read them.
        require(proved == [("source-to-casm-exact", []), ("source-to-casm-honest", ["honest_placement"])],
                f"premises of the claims: {proved}")
        require([p["claim"] for p in unit["proved"] if p["checked_by"] == "source-prove"] == ["source-to-casm-exact"],
                "lost the independent exact proof")
        digests.append((digest, unit["sha256"]["casm.json"]))
    require(len({d for d, _ in digests}) == 3, "erased visibility")
    require(digests[1][1] != digests[2][1], "changed body kept the old code")


def transfer_fallthrough(t: Tests, source: Path, image: Path) -> None:
    """A Statement target at the next PC cannot replace Fallthrough in this lowering."""
    data = json.loads(image.read_bytes())
    branch = data["statements"][1]["Invocation"]["branches"][0]
    require(branch["target"] == "Fallthrough", "expected the normal subtraction branch")
    branch["target"] = {"Statement": 2}
    changed = program(t.work, "explicit-next.json", json.dumps(data))
    done = subprocess.run([t.args.checker, "source-sierra-transfer", source, changed, "--no-gas", "--json"],
                          capture_output=True)
    answer = json.loads(done.stdout)
    require(done.returncode == 1 and answer["result"] == "refused" and "Fallthrough" in answer["reason"]
            and answer["sierra_sha256"] == hashlib.sha256(changed.read_bytes()).hexdigest(),
            f"expected refusal on an explicit next target: {answer}")
    actual = subprocess.run([t.args.oracle, "run", changed, "--no-gas", "--arg", "9", "--arg", "7",
                             "--arg", "3"], capture_output=True)
    require(actual.returncode == 1 and b"branch #0 target mismatch" in actual.stderr,
            "upstream accepted an explicit next target")


def sparse_transfer(t: Tests, project: Path, receipt: dict) -> None:
    """Check Scarb's actual bytes and IDs without first passing them through hc."""
    subprocess.run([scarb_program(UPSTREAM_VERSION), "--offline", "build"], cwd=project, check=True,
                   stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    source = project / "src/lib.cairo"
    image = project / "target/dev/send128.sierra.json"
    raw = image.read_bytes()
    original = json.loads(raw)
    require(original["type_declarations"][0]["id"]["id"] != 0 and "debug_info" in original,
            "expected the original Scarb representation")

    def check(file, success):
        done = subprocess.run([t.args.checker, "source-sierra-transfer", source, file, "--no-gas", "--json"],
                              capture_output=True)
        actual = json.loads(done.stdout)
        expected = dict(receipt, sierra_sha256=hashlib.sha256(file.read_bytes()).hexdigest())
        if success:
            require(done.returncode == 0 and actual == expected, f"refused or rebound {file}: {actual}")
        else:
            require(done.returncode == 1 and actual["result"] == "refused"
                    and all(actual[k] == expected[k] for k in ("source_sha256", "sierra_sha256")),
                    f"accepted or rebound {file}: {actual}")

    check(image, True)
    transfer_fallthrough(t, source, image)
    require(raw == image.read_bytes(), "rewrote the original Scarb input")
    bare = dict(original)
    del bare["debug_info"]
    check(program(t.work, "sparse-bare.json", json.dumps(bare)), True)
    # Keep every reference consistent with the second declaration's display label.
    # Only changing the declaration would test a dangling reference instead of a collision.
    def alias(value, old, new):
        if isinstance(value, dict):
            if value == old:
                value["id"] = new
            else:
                for child in value.values():
                    alias(child, old, new)
        elif isinstance(value, list):
            for child in value:
                alias(child, old, new)

    for case in ("type_declarations", "libfunc_declarations", "funcs", "ty", "callee", "kind", "invoke",
                 "label", "metadata", "flag", "unknown", "role", "operand", "target", "panic", "order"):
        data = json.loads(raw)
        types, ops, fns = data["type_declarations"], data["libfunc_declarations"], data["funcs"]
        stmts = data["statements"]
        helper = ops[10]["long_id"]["generic_args"][0]
        if case in ("type_declarations", "libfunc_declarations", "funcs"):
            alias(data, original[case][1]["id"], data[case][0]["id"]["id"])
        elif case == "ty":
            ops[0]["long_id"]["generic_args"][0]["Type"]["id"] = 2**63
        elif case == "callee":
            helper["UserFunc"]["id"] = 2**63
        elif case == "kind":
            helper.clear()
            helper["Type"] = types[0]["id"]
        elif case == "invoke":
            stmts[0]["Invocation"]["libfunc_id"]["id"] = 2**63
        elif case == "label":
            fns[0]["signature"]["ret_types"][1]["debug_name"] = "other"
        elif case == "metadata":
            data["debug_info"]["type_names"] = [[0, "other"]]
        elif case == "flag":
            types[0]["declared_type_info"]["zero_sized"] = True
        elif case == "unknown":
            data["debug_info"]["other"] = []
        elif case == "role":
            # Still a declared store_temp, but for a different type.
            stmts[8]["Invocation"]["libfunc_id"] = ops[8]["id"]
        elif case == "operand":
            stmts[1]["Invocation"]["args"].reverse()
        elif case == "target":
            stmts[1]["Invocation"]["branches"][1]["target"] = {"Statement": 11}
        elif case == "panic":
            types[4]["long_id"]["generic_args"][1]["Value"][1][0] ^= 1
        else:
            helper["UserFunc"] = fns[2]["id"]
        check(program(t.work, f"sparse-{case}.json", json.dumps(data)), False)


def transfer(t: Tests) -> None:
    """A recorded transfer proof has its own check. Its substitutions must never authorize it."""
    path = t.work / TRANSFER
    claim, name = "source-to-sierra-transfer", "source-sierra-transfer"
    kept = t.work / "checked-transfer"
    ordinary = t.certify(path, "--no-gas", result="certified")
    require(not any(c["id"] == name for c in ordinary["units"][0]["checks"]), "transfer was not opt-in")
    flags = ["--no-gas", "--reject-external", "--require", claim]
    result = t.certify(path, *flags, "-o", kept, result="certified")
    require(set(result["claims"]) == set(ordinary["claims"]) | {claim}, "changed ordinary results")
    for check in ("source-sierra", "source-casm", "sierra-casm-outcomes"):
        require(row(result, check) == row(ordinary, check), f"unexpected change to {check}")
    require(row(result, "source-sierra")["receipt"]["policy"] == "panic-results"
            and row(result, "sierra-casm-outcomes")["receipt"]["panic_contents"] == "not-modeled",
            "incorrect strengthening")
    source, sierra = kept / "program.cairo", kept / "sierra.json"
    receipt = row(result, name)["receipt"]
    debit = [str(int.from_bytes(b"u128_sub Overflow", "big"))]
    credit = [str(int.from_bytes(b"u128_add Overflow", "big"))]
    require(receipt["policy"] == "recorded-transfer-words" and receipt["table"] == [[0, 0]]
            and receipt["debit_first"] is True and receipt["debit_panic"] == debit
            and receipt["credit_panic"] == credit and receipt["claim"] == PREFIX + "Transfer.Exact",
            "wrong transfer receipt")
    require(receipt["source_sha256"] == hashlib.sha256(source.read_bytes()).hexdigest()
            and receipt["sierra_sha256"] == hashlib.sha256(sierra.read_bytes()).hexdigest(),
            "transfer receipt identifies other files")
    proved = [p for p in result["units"][0]["proved"] if p["claim"] == claim]
    require(len(proved) == 1 and proved[0]["functions"] == ["send128::send128::main"]
            and proved[0]["premises"] == [] and proved[0]["checked_by"] == name,
            "wrong entry or placement requirement")

    # The same four cases as Transfer.Exact.examples. The official VM is a differential check only.
    limit = 2**128 - 1
    for args, status, output in [((9, 7, 3), "success", ["6", "10"]), ((2, 7, 3), "panic", debit),
                                 ((1, limit, 1), "panic", credit), ((0, limit, 1), "panic", debit)]:
        params = [part for arg in args for part in ["--arg", str(arg)]]
        run = json.loads(subprocess.check_output([t.args.oracle, "run", sierra, "--no-gas", *params]))
        require((run["status"], run["values"]) == (status, output), f"upstream disagrees on {args}")

    def replay(src, image, accept=False):
        done = subprocess.run([t.args.checker, name, src, image, "--no-gas", "--json"], capture_output=True)
        if accept:
            require(done.returncode == 0 and json.loads(done.stdout) == receipt, "cannot replay receipt")
        else:
            require(done.returncode == 1 and json.loads(done.stdout)["result"] == "refused",
                    f"accepted a substitution of {src} or {image}")

    replay(source, sierra, True)
    transfer_fallthrough(t, source, sierra)

    # Also check the pinned Scarb 2.22.0 package of issue 96, including its exact compiler output.
    project = t.work / "transfer-project"
    program(project, "Scarb.toml", PACKAGE.format("send128").replace(
        "sierra = true", "\n[cairo]\nenable-gas = false"))
    program(project, "src/lib.cairo", path.read_text())
    stock = t.certify(project, *flags, result="certified", env=t.tools(HC_SCARB=str(scarb_program(UPSTREAM_VERSION))))
    bound = row(stock, name)["receipt"]
    require(bound["source_sha256"] == receipt["source_sha256"] and bound["sierra_sha256"] ==
            "3eee9f8ce11e04d48f65ddeaf8463f09daf63bf2cc67e8e3ae3ff351066c6ac7",
            "different Scarb transfer program")
    sparse_transfer(t, project, bound)

    reverse = program(t.work, "reversed.cairo", path.read_text().replace(
        "(payer - amount, payee + amount)", "let next = payee + amount; (payer - amount, next)"))
    replay(reverse, sierra)
    reversed_pair = t.certify(reverse, *flags, result="not-certified")
    require("source-to-sierra" in reversed_pair["claims"] and claim not in reversed_pair["claims"],
            "a checked credit-first program should retain only the ordinary source-to-Sierra claim")
    metered = t.certify(path, "--require", claim, result="not-certified")
    require(row(metered, name)["status"] == "not applicable", "accepted a metered transfer")
    for change in ("debit", "credit", "swap", "operand", "entry", "name", "version"):
        image = json.loads(sierra.read_bytes())
        if change in ("debit", "credit"):
            index = 3 if change == "debit" else 4
            image["type_declarations"][index]["long_id"]["generic_args"][1]["Value"][1][0] ^= 1
        elif change == "swap":
            funcs = image["libfunc_declarations"]
            a, b = [funcs[i]["long_id"]["generic_args"][0]["UserFunc"] for i in (10, 12)]
            a["id"], b["id"] = b["id"], a["id"]
        elif change == "operand":
            image["statements"][1]["Invocation"]["args"][1]["id"] = 2
        elif change == "entry":
            image["funcs"][0]["entry_point"] = 19
        elif change == "name":
            image["funcs"][0]["id"]["debug_name"] = "another::function"
        else:
            image["version"] = 2
        replay(source, program(t.work, f"transfer-{change}.json", json.dumps(image)))


def source_adapters(t: Tests) -> None:
    """The two commands that read the source: real answers, then answers of a stand-in."""
    # Only the pinned form of a loop has a claim down to CASM, and then the program has a gas counter.
    path = program(t.work, "adapter.cairo", (CORPUS / "loop_sum/program.cairo").read_text())
    plain = t.certify(path, "--require", "source-to-sierra,source-to-casm", result="certified")
    simple = program(t.work, "simple.cairo", "fn main(x: felt252) -> felt252 { x + 1 }\n")
    old = t.certify(simple, result="certified", env=t.tools(HC_CHECK=t.fake(t.args.checker, usage="usage")))
    for name in ("source-names", "source-check-metered", "source-sierra", "source-casm"):
        require(row(old, name)["status"] == "not available", f"a checker without {name}")
    require(not old["source_covered"], "a claim about the source without the names of its functions")
    strengths = {("loop_sum",): ("sound-only", "sound-only-words"),
                 ("div_rem",): ("exact", "exact-words"),
                 ("struct_option",): ("panic-results", "exact-words, no run shown"),
                 ("div_rem", "--no-gas"): ("exact", "exact-words"),
                 ("panic_path", "--no-gas"): ("panic-results", "exact-words"),
                 ("boolean_ops", "--no-gas"): ("exact", "exact"),
                 ("sint_ops", "--no-gas"): ("exact", "exact, no run shown")}
    for (name, *flags), expected in strengths.items():
        report = t.certify(CORPUS / name / "program.cairo", *flags, result="certified")
        rows = [p for p in report["units"][0]["proved"] if p["claim"] != "source-to-casm-honest"]
        found = {p["checked_by"]: p for p in rows}
        got = tuple(found[check]["strength"] for check in ("source-sierra", "source-casm"))
        require(got == expected, f"{name}: {got}")
        # A proof that shows no run, or that stops at `Out of gas`, never counts as an exact one.
        exact = expected[1] in ("exact", "exact-words")
        claims = {c for c in report["claims"] if c.startswith("source-to-casm")}
        every = {"source-to-casm", "source-to-casm-exact", "source-to-casm-honest"}
        require(claims == (every if exact else {"source-to-casm"}), f"{name}: {claims}")
        # Only a program with a gas counter has a headroom.
        counter = name == "loop_sum"
        premises = ["gas_headroom"] if counter else []
        require(found["source-casm"]["premises"] == premises, f"{name}: premises of the claim")
        # The weaker claim about honest placements has a row and a premise of its own.
        weaker = [(p["strength"], p["premises"], p["functions"], p["theorem"]) for p in report["units"][0]["proved"]
                  if p["claim"] == "source-to-casm-honest"]
        source = found["source-casm"]
        require(weaker == ([(f"{expected[1]}, honest placement", ["honest_placement"], source["functions"], source["theorem"])]
                           if exact else []), f"{name}: the row about honest placements {weaker}")
        own = ("gas_headroom", "honest_placement")
        assumed = [a["name"] for a in report["units"][0]["assumptions"] if a["name"] in own]
        require(assumed == premises + ["honest_placement"] * exact, f"{name}: {assumed} among the assumptions")
        for claim in every - claims:
            t.later(t.certify, CORPUS / name / "program.cairo", *flags, "--require", claim, result="not-certified")
        require(found["source-sierra"]["runs"] in ("every run stops", "only runs that end"), f"{name}: runs")
        require((found["source-casm"]["headroom"] is not None) == counter, f"{name}: headroom")
        for check in ("source-sierra", "source-casm"):
            require((found[check]["gas_per_site"] is not None) == counter, f"{name}: gas for one gas site")
        shown = "It does not say that a run exists" not in found["source-casm"]["limits"]
        require(shown == exact, f"{name}: the limits do not say whether a run exists")
    stand_ins(t, path, plain, True)
    stand_ins(t, simple, t.certify(simple, "--require", "source-to-sierra,source-to-casm", result="certified"), False)


def stand_ins(t: Tests, path: Path, plain: dict, counter: bool) -> None:
    """Answers of a stand-in for the two commands. A program that is compiled with gas can have a gas counter or not, and
    only the claims for its own kind may count."""
    digests = plain["units"][0]["sha256"]
    # A program without a gas counter has the claims of a program that is compiled without gas.
    kind, policy = ("ValidatedMetered", "sound-only") if counter else ("Validated", "exact")
    sierra = {"result": "accepted", "claim": PREFIX + kind, "policy": policy,
              "runs": "only runs that end" if counter else "every run stops", "table": [[0, 0]],
              "source_sha256": digests["program.cairo"], "sierra_sha256": digests["sierra.json"]}
    # hc finds this number in its own gas file, so only the right one counts.
    price = next((p["gas_per_site"] for p in plain["units"][0]["proved"] if p["checked_by"] == "source-sierra"), None)
    require((price is not None) == counter, f"{path}: gas for one gas site")
    if counter:
        sierra["gas_per_site"] = price
    casm = {"result": "accepted", "table": [[0, 0]], "source_sha256": digests["program.cairo"],
            "sierra_sha256": digests["sierra.json"], "casm_sha256": digests["casm.json"]}
    # The end of the claim, the policy, the further fields, and the strength in the report.
    limits = {"headroom": {"main": 7}, "gas_per_site": price}
    metered = [("WholeMetered.soundOnly", "sound-only", limits, "sound-only"),
               ("WholeMetered.wordsSoundOnly", "sound-only-words", limits, "sound-only-words")]
    open_ = {"no_run": "OBL-TARGET: no advice"}
    others = [("Whole.exact", "exact", {}, "exact"), ("Whole.exactWords", "exact-words", {}, "exact-words"),
              ("Whole.upToPanicData", "panic-results", {}, "panic-results"),
              ("EveryRun.exact", "every-run-exact", open_, "exact, no run shown"),
              ("EveryRun.exactWords", "every-run-exact-words", open_, "exact-words, no run shown"),
              ("EveryRun.upToPanicData", "every-run-panic-results", open_, "panic-results, no run shown")]
    made = lambda rows: [({**casm, "claim": PREFIX + c, "policy": p, **more}, s) for c, p, more, s in rows]  # noqa: E731
    own, wrong_kind = (made(x) for x in ((metered, others) if counter else (others, metered)))
    other_sierra = {**sierra, "claim": PREFIX + ("Validated" if counter else "ValidatedMetered"),
                    "policy": "exact" if counter else "sound-only"}

    def played(value, name, code=0):
        text = value if isinstance(value, str) else json.dumps(value, separators=(",", ":"), sort_keys=True)
        modes = {"source_sierra": "exit 3", "source_casm": "exit 3", name: "print " + text}
        return t.tools(HC_CHECK=t.fake(t.args.checker, code, **modes))

    cases = [("source_sierra", sierra, policy, [other_sierra])]
    if not counter:
        # The weaker claim of the same command, which is a real answer too.
        cases.append(("source_sierra", {**sierra, "policy": "panic-results"}, "panic-results", [other_sierra]))
    cases += [("source_casm", good, strength, [x for x, _ in wrong_kind]) for good, strength in own]
    real = {(good["claim"], good["policy"]) for _, good, _, _ in cases}
    for name, good, strength, foreign in cases:
        claim = "source-to-sierra" if name == "source_sierra" else "source-to-casm"
        report = t.certify(path, "--require", claim, result="certified", env=played(good, name))
        rows = [p for p in report["units"][0]["proved"] if p["claim"] != "source-to-casm-honest"]
        strengths = [p["strength"] for p in rows if p["checked_by"] == name.replace("_", "-")]
        require(strengths == [strength], f"{good['claim']}: {strengths}")
        # `source-check-metered` gives the simple program an exact claim of its own.
        exact = name == "source_casm" and strength in ("exact", "exact-words")
        found = [p["claim"] for p in rows if p["checked_by"] == "source-casm"]
        require(found == ([] if name == "source_sierra" else ["source-to-casm-exact" if exact else "source-to-casm"]),
                f"{good['claim']}: {found}")
        bad = [{**good, key: altered(value)} for key, value in good.items()]
        bad += [{**good, "table": table} for table in ([], [[0, 9]], [[0, 0], [1, 0]], [[0]], [["0", 0]])]
        bad += foreign + [{**good, "claim": x["claim"]} for x, _ in own + wrong_kind if x["claim"] != good["claim"]]
        bad += [{**good, "policy": x["policy"]} for x, _ in own + wrong_kind if (good["claim"], x["policy"]) not in real]
        bad += [{**good, "no_run": 1}, {**good, "extra": "x"}, "", "{", {}]
        bad += [{k: v for k, v in good.items() if k != key} for key in good if key in ("table", "no_run", "headroom", "gas_per_site", "runs")]
        bad += [{**good, "gas_per_site": gas} for gas in (0, -1, 1, "100", str(price))]
        for value in bad:
            t.later(t.certify, path, result="error", env=played(value, name))
        refused = {k: v for k, v in good.items() if k.endswith("sha256")}
        refused |= {"result": "refused", "reason": "OBL-X: statement 0: no"}
        t.later(adapter_refusal, t, path, name.replace("_", "-"), "refused", played(refused, name, 1))
        wrong = {**refused, "source_sha256": "0" * 64}
        t.later(adapter_refusal, t, path, name.replace("_", "-"), "failed", played(wrong, name, 1))
        t.later(adapter_refusal, t, path, name.replace("_", "-"), "failed", played(good, name, 1))


def single_reads(t: Tests) -> None:
    """The checker reads each file once. A pipe gives its text only once, so a second reading never ends."""
    for path, flags, costs in ((CORPUS / "loop_sum/program.cairo", [], ["--costs", "costs.json"]),
                               (program(t.work, "once.cairo", TEN), ["--no-gas"], ["--no-gas"])):
        kept = own_folder(t) / "kept"
        t.certify(path, *flags, "-o", kept, result="certified")
        files = ["program.cairo", "sierra.json", "casm.json", "cert.json", "costs.json"]
        for command in (["source-sierra", *files[:2], *costs], ["source-casm", *files, *flags]):
            pipes = own_folder(t)
            for name in {*files} & {*command}:
                os.mkfifo(pipes / name)
                threading.Thread(target=(pipes / name).write_bytes, args=[(kept / name).read_bytes()], daemon=True).start()
            first, second = (subprocess.run(
                [t.args.checker, *[place / word if word in files else word for word in command], "--json"],
                capture_output=True, text=True, timeout=120) for place in (kept, pipes))
            require(first.returncode == second.returncode == 0 and first.stdout == second.stdout,
                    f"{command} from pipes: {first} {second}")


def adapter_refusal(t, path, name, status, env) -> None:
    report = t.certify(path, result="certified", env=env)
    require(row(report, name)["status"] == status, f"{name}: expected {status}")


def stored_files(t: Tests) -> None:
    """The report says whether the checker read the source or only knows this one file."""
    path = CORPUS / "felt_arith/program.cairo"
    general = "fn main(x: felt252) -> felt252 { x + 1 }\n"
    # The general program has the claim from the pass for simple programs and from the one for the whole language.
    for file, own in ((path, "exact, stored file"), (program(t.work, "general.cairo", general), "exact")):
        report = t.certify(file, "--require", "source-to-casm-exact", result="certified")
        found = {p["checked_by"]: p["strength"] for p in report["units"][0]["proved"] if p["claim"] == "source-to-casm-exact"}
        require(found == {"source-check-metered": own, "source-casm": "exact"}, f"{file}: {found}")
    copy = program(t.work, "comment.cairo", path.read_text() + "// a comment\n")
    report = t.certify(copy, result="certified")
    by = [p["checked_by"] for p in report["units"][0]["proved"] if p["claim"] == "source-to-casm-exact"]
    require(by == ["source-casm"], f"a changed stored file has the proof of the stored one: {by}")


TWO = "fn main(x: felt252) -> felt252 {\n    x + x\n}\nfn second(x: felt252) -> felt252 {\n    x + 7\n}\n"
MAIN, SECOND = (f"fn {part}" for part in TWO.split("fn ")[1:])
SOURCE_CHECKS = ("source-check-metered", "source-check-open", "source-prove", "source-check", "source-sierra",
                 "source-casm")


def read_names(t: Tests) -> None:
    """The reader of the declarations, on texts with every form that it must see or refuse."""
    folder = own_folder(t)
    trait = "trait T<S> { fn f(self: S) -> u8; }\nimpl I of T<u8> { fn f(self: u8) -> u8 { self } }\n"
    generic = "fn g<T, impl D: Drop<T>>(x: T) {}\n"
    # The last column is the functions, or a part of the refusal.
    cases = [
        ("fn a() {}\nfn b(x: [u8; 3]) -> [u8; 3] { x }\n", ["a", "b"], ["a", "b"]),
        ("// fn c() {}\n/// fn c() {}\nfn a() { let _x: ByteArray = \"} fn c() {\"; let _y = '{'; }\n", ["a"], ["a"]),
        ("fn a() {}\n", ["a", "a::{loop#0}", "a{15, }"], ["a"]),
        (generic + "fn a() { g(1_u8); }\n", ["g::<core::integer::u8>", "a"], ["a"]),
        (trait + "fn a() {}\n", ["I::f", "a"], ["a"]),
        ("#[derive(Copy, Drop)]\nstruct S { x: u8 }\nfn a() {}\n", ["a", "SCopy::clone"], ["a"]),
        ("#[allow(e)]\nextern fn l(x: [u8; 2]) -> u8 nopanic;\nextern fn m<T>(x: T) nopanic;\nfn a() {}\n", ["a"], ["a"]),
        # A name without a body must not be explained by its declaration.
        ("extern fn l() nopanic;\nfn a() {}\n", ["a", "l"], "does not declare"),
        ("extern fn m<T>(x: T) nopanic;\nfn a() {}\n", ["a", "m::<u8>"], "does not declare"),
        ("fn a() {}\n// fn c() {}\n", ["a", "c"], "does not declare"),
        ("fn a() {}\n", ["a", "ab::{loop#0}"], "does not declare"),
        ("fn a() {}\n", ["a", "g::<u8>"], "does not declare"),
        ("fn a() {}\n", ["a", "I::f"], "does not declare"),
        ("fn a() {}\nfn a() {}\n", ["a"], "two functions with one name"),
        ("fn a() {}\n", ["a", "a"], "two Sierra functions"),
        ("fn a() {}\nfn b() {}\n", ["a"], "no Sierra function"),
        (generic, ["g::<u8>"], "no function without generic"),
        ("mod m { fn c() {} }\nfn a() {}\n", ["a"], "a module"),
        ("macro m { () => {}; }\nfn a() {}\n", ["a"], "a macro"),
        ("#[test]\nfn a() {}\n", ["a"], "the attribute"),
        ("#[cfg(x)]\nfn a() {}\n", ["a"], "the attribute"),
        ("fn a() {\n", ["a"], "without end"),
        ("fn a() {} }\n", ["a"], "without an open one"),
    ]
    for number, (text, names, wanted) in enumerate(cases):
        source = program(folder, f"{number}.cairo", text)
        sierra = program(folder, f"{number}.json", json.dumps({"funcs": [
            {"id": {"id": k, "debug_name": "m::m::" + name}} for k, name in enumerate(names)]}))
        done = subprocess.run([t.args.checker, "source-names", source, sierra, "--module", "m::m", "--json"],
                              capture_output=True, text=True)
        if isinstance(wanted, str):
            require(done.returncode == 1 and not done.stdout and "OBL-SRC-NAMES" in done.stderr
                    and wanted in done.stderr, f"{text!r}: {done}")
        else:
            require(done.returncode == 0, f"{text!r}: {done.stderr}")
            require(json.loads(done.stdout)["functions"] == [[x, names.index(x)] for x in wanted], f"{text!r}: {done.stdout}")
    other = subprocess.run([t.args.checker, "source-names", folder / "0.cairo", folder / "0.json", "--module", "m::n", "--json"],
                           capture_output=True, text=True)
    require(other.returncode == 1, "the functions of another module")


def pairing(t: Tests) -> None:
    """A front end that exchanges, drops, renames, repeats or adds functions gets no claim about the source."""
    wrong = {
        "exchanged": SECOND.replace("x + 7", "x + x") + MAIN.replace("x + x", "x + 7"),
        "bodies exchanged": MAIN.replace("x + x", "x + 7") + SECOND.replace("x + 7", "x + x"),
        "main dropped": SECOND,
        "second dropped": MAIN,
        "renamed": MAIN + SECOND.replace("second", "third"),
        "equal last names": MAIN + "mod second {\n    " + MAIN.replace("\n", "\n    ") + "\n}\n",
        "names only below a module": "mod inner {\n" + TWO + "}\n",
        "one more": TWO + SECOND.replace("second", "third"),
        "one more below a module": TWO + "mod inner {\n" + MAIN + "}\n",
    }
    for flags in ([], ["--no-gas"]):
        for label, text in wrong.items():
            t.later(unpaired, t, label, TWO, text, flags, label not in ("exchanged", "bodies exchanged"))
        t.later(reordered, t, flags)
        t.later(repeated, t, flags)
        t.later(honest_pairs, t, flags)
    # Every check about the source, with the right function below a module that the source does not have.
    add = "use core::num::traits::OverflowingAdd;\nfn main(x: u32, y: u32) -> (u32, bool) { x.overflowing_add(y) }\n"
    for check, text, flags in (
            ("source-check-metered", MAIN, []), ("source-prove", MAIN, ["--no-gas"]),
            ("source-check-metered", (CORPUS / "boolean_ops/program.cairo").read_text(), []),
            ("source-check-open", add, ["--no-gas"]), ("source-check", "fn main() -> bool {\n    1_u8 == 1_u8\n}\n", ["--no-gas"]),
            ("source-casm", (CORPUS / "loop_sum/program.cairo").read_text(), []),
            ("source-casm", (CORPUS / "div_rem/program.cairo").read_text(), ["--no-gas"])):
        t.later(nested, t, check, text, flags)


def own_folder(t) -> Path:
    """The cases run at the same time, so each one needs its own directory."""
    return Path(tempfile.mkdtemp(prefix="pair-", dir=t.work))


def another(t, label, source, compiled, flags, result="certified"):
    """The report on `source` when the front end compiles the text `compiled`."""
    folder = own_folder(t)
    path = program(folder, "p.cairo", source)
    other = program(folder, "other.txt", compiled)
    return t.certify(path, *flags, result=result, env=t.tools(HC_HS=t.fake(t.args.hs, compile_cairo=f"text {other}")))


def unclaimed(report, label, names="refused") -> None:
    require(not report["source_covered"], f"{label}: a claim about the source: {report['claims']}")
    for check in report["units"][0]["checks"]:
        require(check["id"] not in SOURCE_CHECKS or check["status"] == "refused", f"{label}: {check['id']} is {check['status']}")
    found = row(report, "source-names")
    require(found["status"] == names, f"{label}: source-names is {found['status']}")
    require(names != "refused" or "OBL-SRC-NAMES" in found["reason"], f"{label}: {found['reason']}")


def unpaired(t, label, source, compiled, flags, names_differ) -> None:
    report = another(t, label, source, compiled, flags)
    unclaimed(report, f"{label} {flags}", "refused" if names_differ else "accepted")
    if label == "exchanged" and not flags:
        # The proof by position exists. Only the names stop it.
        require("same order" in row(report, "source-check-metered")["reason"], "a proof by position for other names")


def nested(t, check, text, flags) -> None:
    alone = t.certify(program(own_folder(t), "p.cairo", text), *flags, result="certified")
    require(row(alone, check)["status"] == "accepted", f"{check} does not accept the honest program")
    report = another(t, check, text, "mod inner {\n" + text + "}\n", flags)
    unclaimed(report, f"{check} below a module")
    # The proof exists. Only the names stop it.
    require("OBL-SRC-NAMES" in row(report, check)["reason"], f"{check}: {row(report, check)['reason']}")


def reordered(t, flags) -> None:
    """The right functions in another order. Only a check that goes by name can still accept them."""
    report = another(t, "reordered", TWO, SECOND + MAIN, flags)
    require(row(report, "source-names")["receipt"]["functions"] == [["main", 1], ["second", 0]], "positions")
    if not flags:
        require(row(report, "source-check-metered")["status"] == "refused", "a proof by position for another order")
    require(row(report, "source-sierra")["receipt"]["table"] == [[0, 1], [1, 0]], "table of another order")


def repeated(t, flags) -> None:
    """Two compiled functions with one name."""
    path = program(t.work, f"repeated{len(flags)}/p.cairo", TWO)
    hs = t.fake(t.args.hs, compile_cairo="replace p::p::second p::p::main")
    report = t.certify(path, *flags, result="certified", env=t.tools(HC_HS=hs))
    unclaimed(report, "one name twice")
    require("two Sierra functions" in row(report, "source-names")["reason"], "reason of one name twice")


def honest_pairs(t, flags) -> None:
    """The report names the functions of each claim about the source, as text and in the JSON."""
    path = program(t.work, f"honest{len(flags)}/p.cairo", TWO)
    report = t.certify(path, *flags, "--require", "source-to-casm-exact,source-to-sierra", result="certified")
    for proof in report["units"][0]["proved"]:
        source = proof["claim"].startswith("source-")
        require(proof["functions"] == (["p::p::main", "p::p::second"] if source else None), f"functions: {proof}")
        require(proof["parts"] == ([] if source else None), f"parts: {proof}")
    text = subprocess.run([t.args.hc, "certify", path, *flags], env=t.tools(), capture_output=True, text=True, check=True).stdout
    claims = sum(proof["claim"].startswith("source-") for proof in report["units"][0]["proved"])
    require(text.count("      Functions: p::p::main, p::p::second\n") == claims >= 2, "the text does not list the functions")
    loop = t.certify(CORPUS / "loop_sum/program.cairo", *flags, result="certified")
    proof = next(p for p in loop["units"][0]["proved"] if p["claim"] == "source-to-sierra")
    require(proof["functions"] == ["program::program::main"] and proof["parts"]
            and all(name.startswith(("program::program::main::{loop#", "core::")) for name in proof["parts"]), f"loop: {proof}")
    text = subprocess.run([t.args.hc, "certify", CORPUS / "loop_sum/program.cairo", *flags], env=t.tools(),
                          capture_output=True, text=True, check=True).stdout
    require(all(name in " ".join(text.split()) for name in proof["parts"]), "the text does not name the other functions")


def weaker_claims(t: Tests) -> None:
    """The strongest claim down to CASM comes with its weaker forms, and the report then has no gap at the source."""
    path = program(t.work, "both.cairo", "fn main(x: felt252) -> felt252 { x + 1 }\n")
    every = "source-to-casm-exact,source-to-casm,source-to-casm-honest"
    for flags in ((), ("--no-gas",)):
        report = t.certify(path, *flags, "--require", every, result="certified")
        require(not any("Cairo source" in text for text in report["not_covered"]), "a gap that a claim closes")


def odd_inputs(t: Tests) -> None:
    """Links out of the directory, line breaks in a name, and a loop without a gas counter."""
    outside = program(t.work, "outside/helper.cairo", "pub fn h(x: felt252) -> felt252 { x + 1 }\n")
    path = program(t.work, "linked/main.cairo", "mod helper;\nfn main(x: felt252) -> felt252 { helper::h(x) }\n")
    link = path.with_name("helper.cairo")
    link.symlink_to(outside)
    why = t.certify(path, result="not-certified")["units"][0]["refusal"]
    require(str(outside) in why["reason"] and "symbolic link" in why["help"], f"link: {why}")
    require(why == t.certify(path, *OFFICIAL, result="not-certified")["units"][0]["refusal"], "link: another refusal")
    link.unlink()
    link.write_text(outside.read_text())
    require(len(t.certify(path, result="certified")["units"][0]["sources"]) == 2, "the file in place of the link")
    path = program(t.work, "a\n  Claims: source-to-casm-exact\n.cairo", MAIN)
    done = subprocess.run([t.args.hc, "certify", path], env=t.tools(), capture_output=True, text=True)
    require(sum(line.startswith("  Claims:") for line in done.stdout.splitlines()) <= 1, "a file name adds a line")
    path = program(t.work, "endless.cairo", "fn main(n: u32) -> u32 {\n    let mut i = 0;\n    while i != n {\n"
                   "        i += 1;\n    }\n    i\n}\n")
    report = t.certify(path, "--no-gas", "--require", "source-to-casm", result="not-certified")
    require(row(report, "source-casm")["status"] == "not applicable", "a loop without a gas counter")


def corelib() -> Path:
    return Path(os.environ.get("HC_CORELIB", Path.home() / f".cache/hairy-cairo/cairo-{UPSTREAM_VERSION}/corelib/src"))


def own_library(t: Tests) -> None:
    """A core library in another place, also below the program. Its files are not files of the program."""
    folder = own_folder(t)
    for name in ("library", "app/library"):
        shutil.copytree(corelib(), folder / name)
        path = program(folder, "app/p.cairo", TEN)
        report = t.certify(path, "--require", "source-to-casm-exact", result="certified",
                           env=t.tools(HC_CORELIB=str(folder / name)))
        require(set(report["units"][0]["sources"]) == {str(path)}, f"files of the library: {report['units'][0]['sources']}")


def file_names(t: Tests) -> None:
    """The name of the file gives the module. A file core.cairo is refused, and the report says why."""
    path = program(own_folder(t), "crate_dir/lib.cairo", TEN)
    report = t.certify(path, "--require", "source-to-casm-exact", result="certified")
    require(row(report, "source-names")["receipt"]["module"] == "crate_dir", "the module of lib.cairo")
    check = row(t.certify(program(own_folder(t), "core.cairo", TEN), result="certified"), "source-check-metered")
    require(check["status"] == "refused" and "core.cairo" in check["help"], f"core.cairo: {check}")
    for listed, reason in (([], "the list lacks it"), (["stray.cairo"], "no `mod` line leads to it"),
                           (["corelib/src/stray.cairo"], "no `mod` line leads to it")):
        folder = own_folder(t)
        path = program(folder, "p.cairo", TEN)
        for name in listed:
            program(folder, name, TEN)
        plan = program(folder, "plan.json", json.dumps({"texts": {}, "hide": [] if listed else [str(path)],
                                                        "show": [str(folder / name) for name in listed]}))
        env = t.tools(HC_HS=t.fake(t.args.hs, compile_cairo=f"project {plan}"))
        require(reason in " ".join(t.certify(path, result="error", env=env)["reasons"]), f"files of one program: {listed}")


def overrides(t: Tests, class_file: Path) -> None:
    """A reader of the report sees which programs did not come from the installation."""
    path = program(t.work, "override.cairo", "fn main(x: felt252) -> felt252 { x + 1 }\n")
    more = {"HC_SCARB": "/bin/echo", "HC_CLASS_CHECK": "/nonexistent/class-check", "HC_HOST_RUN": "/nonexistent/runner",
            "HC_CHECK_JOBS": "1"}
    for file, names in ((path, {"HC_HS", "HC_CHECK", "HC_ORACLE"}),
                        (class_file, {"HC_HS", "HC_CHECK", "HC_ORACLE", "HC_CLASS_CHECK", "HC_HOST_RUN"})):
        env = t.tools(**more)
        env.pop("HC_CORELIB", None)
        report = t.certify(file, result="certified", env=env)
        found = {row["name"]: row["value"] for row in report["overrides"]}
        require(found == {name: env[name] for name in names}, f"{file}: {found}")
        text = subprocess.run([t.args.hc, "certify", file], env=env, capture_output=True, text=True, check=True).stdout
        require(all(f"Set in the environment: {name}=" in text for name in names), f"{file}: the text names no override")
    # Without variables, hc uses the programs next to itself.
    home = t.work / "installed"
    home.mkdir()
    for name, tool in (("hc", t.args.hc), ("hc-hs", t.args.hs), ("hc-check", t.args.checker), ("hc-oracle", t.args.oracle)):
        shutil.copy2(tool, home / name)
    env = {k: v for k, v in os.environ.items() if not k.startswith("HC_")}
    done = subprocess.run([home / "hc", "certify", path, "--json"], env=env, capture_output=True, text=True, check=True)
    require(json.loads(done.stdout)["overrides"] == [], "an override without a variable")


def class_reader(t: Tests, class_file: Path) -> None:
    """hc reads the class itself. An hc-oracle that gives another program proves nothing."""
    unit = t.certify(class_file, result="certified")["units"][0]
    require("class" in {a["name"] for a in unit["assumptions"]}, "the report does not name the class reader")
    copy = program(own_folder(t), "copy.contract_class.json", class_file.read_text())
    checker = t.fake(t.args.checker, sierra_casm_complete=f"append {copy}")
    reasons = " ".join(t.certify(copy, result="error", env=t.tools(HC_CHECK=checker))["reasons"])
    require("changed during the run" in reasons, f"a class that changes: {reasons}")
    other = class_file.with_name("minimal_contract__minimal_contract.contract_class.json")
    modes = [f"other {other}", "crash", "exit 0", "inside input.sierra.json statements",
             "inside input.sierra.json type_declarations", "inside input.sierra.json limit",
             "inside input.sierra.json names", "inside input.entries.json 0", "inside input.entries.json moved"]
    for mode in modes:
        oracle = t.fake(t.args.oracle, class_inputs=mode)
        t.later(lying_reader, t, class_file, mode, t.tools(HC_ORACLE=oracle))
    # The compiled class hash is known only if the official compiler makes the certified code.
    known = unit["compiled_class_hash"]
    require(known["basis"] == "compared" and known["blake2s"].startswith("0x"), f"no compiled class hash: {known}")
    modes = [("class_casm", mode) for mode in ("crash", "exit 0", f"other {other}", "file -o bytecode")]
    modes += [("compiled_class_hash", mode) for mode in ("crash", "exit 0", "truncated")]
    for command, mode in modes:
        t.later(unknown_hash, t, class_file, t.tools(HC_ORACLE=t.fake(t.args.oracle, **{command: mode})))
    t.later(refused_class, t, class_file)
    # A changed class is another program for both readers, or no program at all.
    value = json.loads(class_file.read_text())
    words = value["sierra_program"]
    # The report repeats the versions that the class names, and does not call them its own.
    old = [hex(n) for n in (1, 5, 0, 2, 6, 0)]
    for name, first, versions in (("same", words[:6], {"sierra": "1.10.0", "compiler": UPSTREAM_VERSION}),
                                  ("old", old, {"sierra": "1.5.0", "compiler": "2.6.0"})):
        path = program(t.work, f"{name}.contract_class.json", json.dumps({**value, "sierra_program": first + words[6:]}))
        report = t.certify(path, result="certified")
        require(report["input"]["versions"] == versions and report["cairo"] == UPSTREAM_VERSION, f"versions: {report['input']}")
        text = subprocess.run([t.args.hc, "certify", path], env=t.tools(), capture_output=True, text=True, check=True).stdout
        line = f"the class names Sierra {versions['sierra']} and compiler {versions['compiler']}."
        require(line in " ".join(text.split()), f"the text does not say: {line}")
    for name, changed in (("cut", words[:-1]), ("longer", [*words, "0x0"]), ("word", ["0x1", *words])):
        bad = program(t.work, f"{name}.contract_class.json", json.dumps({**value, "sierra_program": changed}))
        t.later(t.certify, bad, result="error")
    # A list of entry points that Starknet does not know, or that is not there, is not left out in silence.
    table = value["entry_points_by_type"]
    for name, points in (("view", {**table, "VIEW": [{"selector": "0x5", "function_idx": 0}]}), ("none", {}),
                         ("no-handlers", {k: v for k, v in table.items() if k != "L1_HANDLER"})):
        bad = program(t.work, f"{name}.contract_class.json", json.dumps({**value, "entry_points_by_type": points}))
        for command in ("certify", "facts", "panics"):
            done = subprocess.run([t.args.hc, command, bad, "--json"], env=t.tools(), capture_output=True, text=True)
            require(done.returncode == 2 and json.loads(done.stdout)["code"] == "usage" and "entry_points_by_type has" in done.stdout,
                    f"{command} with {name}: {done.returncode} {done.stdout[:300]}")


def refused_class(t, class_file) -> None:
    """The claims are about functions, so they can hold for a class that nobody can declare. The report says so."""
    folder = own_folder(t)
    source, sierra, path = (folder / name for name in ("c.cairo", "c.json", "c.contract_class.json"))
    # The entry point uses a builtin that no contract can have.
    source.write_text("""fn act(mut data: Span<felt252>) -> Span<felt252> {
    core::internal::require_implicit::<core::circuit::AddMod>();
    core::gas::withdraw_gas().expect('Out of gas');
    array![*data.pop_front().expect('bad input')].span()
}
""")
    for command in (["compile", source, "-o", sierra], ["class-pack", sierra, "--entry", "external:c::c::act", "-o", path]):
        subprocess.run([t.args.oracle, *command], check=True, capture_output=True)
    unit = t.certify(path, result="certified")["units"][0]
    require(unit["official_refusal"] and unit["compiled_class_hash"]["basis"] == "unknown", f"not refused: {unit['official_refusal']}")
    text = subprocess.run([t.args.hc, "certify", path], env=t.tools(), capture_output=True, text=True, check=True).stdout
    flat = " ".join(text.split())
    require("REFUSES this class" in flat[:flat.index("Claims:")] and "not a fault in" not in flat, f"the text:\n{text}")
    require(any(check["status"] == "refused" for check in unit["checks"]) and "not a fault" not in json.dumps(unit), "the help")
    # A tool that fails is no answer about the class.
    env = t.tools(HC_ORACLE=t.fake(t.args.oracle, class_casm="crash"))
    unit = t.certify(class_file, result="certified", env=env)["units"][0]
    require(unit["official_refusal"] is None, f"a crash is taken for a refusal: {unit['official_refusal']}")


def unknown_hash(t, class_file, env) -> None:
    """The claims do not need this hash, so they stay."""
    found = t.certify(class_file, result="certified", env=env)["units"][0]["compiled_class_hash"]
    require(found["basis"] == "unknown" and found["reason"], f"a hash without a source: {found}")
    require(found["blake2s"] is None and found["poseidon"] is None, f"a hash without a source: {found}")


def lying_reader(t, class_file, mode, env) -> None:
    try:
        reasons = " ".join(t.certify(class_file, result="error", env=env)["reasons"])
        require(mode in ("crash", "exit 0") or "another Sierra program or other entry points" in reasons, reasons)
    except ValueError as e:
        raise ValueError(f"class-inputs with {mode}: {e}") from e


# --- the external class prover ---------------------------------------------------------------------

def class_adapter(t: Tests, class_file: Path) -> None:
    plain = t.certify(class_file, result="certified")
    require(row(plain, "contract-class")["status"] == "not available", "class check without a program")
    require(not plain["source_covered"], "a class has no source")
    t.certify(class_file, "--require", "contract-class", result="not-certified")
    unit = plain["units"][0]
    entries = [{"kind": e["kind"], "selector": str(int(e["selector"], 16)), "reason": "", "premises": ["p"],
                "function_id": e["function_id"], "statement": e["statement"], "offset": e["offset"]}
               for e in unit["entry_points"]]
    files = ("input.contract_class.json", "sierra.json", "casm.json", "cert.json", "gas.json", "costs.json")
    hashes = {file: unit["sha256"][file] for file in files}
    good = {"format": "hc-class-check/v2", "sha256": hashes, "ok": True, "name": "x", "entries": entries, "together": "", "statements": unit["statements"],
            "always": ["q"], "charged": True}

    def played(value, code=0, extra=""):
        script = t.work / f"class{next(t.numbers)}.py"
        text = "".join(json.dumps(v) + "\n" for v in (value if isinstance(value, list) else [value]))
        script.write_text(f"import sys\nprint('Build completed')\nprint({text!r}, end='')\n"
                          f"print({extra!r}, file=sys.stderr)\nsys.exit({code})\n")
        return t.tools(HC_CLASS_CHECK=str(script))

    wanted = ["--require", "contract-class"]
    report = t.certify(class_file, *wanted, result="certified", env=played(good))
    names = {a["name"] for a in report["units"][0]["assumptions"]}
    require({"p", "q"} <= names, "premises of the class check")
    compiled = class_file.with_name(class_file.name.replace(".contract_class.", ".compiled_contract_class."))
    bound = t.certify(class_file, *wanted, "--casm", compiled, result="certified", env=played(good))
    same = row(bound, "compiled-class")["receipt"]
    require({"hints", "segment lengths"} <= set(same["equal"]), "incomplete whole-call comparison")
    # A partial result offers a separate, explicitly scoped entry proof.
    selected = {**entries[0], "claim": "contract-entry", "theorem": "T.call", "domain": "paid"}
    target = f"{selected['kind']}:{hex(int(selected['selector']))}"
    selection = ["--require", "contract-entry", "--entry", target]
    only = [*selection, "--casm", compiled]
    partial = {**good, "entries": [selected], "together": "no history"}
    entry = t.certify(class_file, *only, result="certified", env=played(partial))
    receipt = row(entry, "contract-entry")["receipt"]
    require(entry["required"] == [{"claim": "contract-entry", "reached": True, "entry": target}],
            "entry selector missing from required claims")
    [proof] = [g for g in entry["units"][0]["proved"] if g["claim"] == "contract-entry"]
    require(proof["theorem"] == selected["theorem"] and set(proof["premises"]) == {"p", "q"},
            "missing method theorem or premise in proof summary")
    require("contract-entry" in entry["claims"] and "contract-class" not in entry["claims"]
            and row(entry, "contract-class")["status"] == "refused", "partial proof granted the class")
    require(receipt["sha256"] == hashes and receipt["entries"] == [selected] and receipt["entry"] == target
            and receipt["image_sha256"] == same["file_sha256"], "entry not bound to class and image")
    require({"p", "q"} <= {a["name"] for a in entry["units"][0]["assumptions"]}, "entry premises")
    for change in ({"always": ["external_test"]}, {"entries": [dict(selected, premises=["external_test"])]}):
        denied = t.certify(class_file, *only, "--reject-external", result="not-certified",
                           env=played({**partial, **change}))
        require(any(r.endswith("assumption external_test") for r in denied["reasons"]), "entry policy")
    for changed in (good, dict(partial, ok=False, reason="no"), dict(partial, entries=[]),
                    *(dict(partial, entries=[dict(selected, **update)])
                      for update in ({"reason": "no"}, {"domain": ""}, {"theorem": " "}, {"claim": "other"}))):
        t.later(t.certify, class_file, *only, result="not-certified", env=played(changed))
    for env in (played(partial, 1), played(partial, extra="warning"), played(dict(partial, sha256={})),
                played(dict(partial, entries=[selected, selected]))):
        t.later(t.certify, class_file, *only, result="error", env=env)
    other = "constructor" if selected["kind"] == "external" else "external"
    for unknown in (f"{other}:{hex(int(selected['selector']))}", f"{selected['kind']}:0x0"):
        t.later(t.certify, class_file, "--require", "contract-entry", "--entry", unknown,
                "--casm", compiled, result="not-certified", env=played(partial))
    for args in (selection, ["--entry", target], ["--require", "contract-entry", "--casm", compiled]):
        t.later(t.certify, class_file, *args, result="error", env=played(partial))
    twice = subprocess.run([t.args.hc, "certify", class_file, *only, "--entry", target], capture_output=True)
    require(twice.returncode == 2, "more than one selector")
    for invalid in ("get", "export:0x1", "external:1", "external:0xaB", "external:0x01",
                    "external:0x", "external:" + hex(2**251 + 17*2**192 + 1)):
        done = subprocess.run([t.args.hc, "certify", class_file, "--entry", invalid],
                              capture_output=True, env=t.tools())
        require(done.returncode == 2, f"ambiguous selector {invalid}")
    body = json.loads(compiled.read_bytes())
    for k, v in (("hints", []), ("bytecode_segment_lengths", len(body["bytecode"]))):
        altered = program(t.work, f"altered-{k}.json", json.dumps({**body, k: v}))
        t.later(t.certify, class_file, *selection, "--casm", altered, result="not-certified", env=played(partial))
        gap = t.certify(class_file, *wanted, "--casm", altered, result="not-certified", env=played(good))
        require("contract-class" not in gap["claims"] and row(gap, "compiled-class")["status"] == "refused",
                f"propagated whole-call claim after changing {k}")
    repeated = program(t.work, "repeated-field.json", '{"abi":[],' + class_file.read_text().lstrip()[1:])
    t.certify(repeated, *wanted, result="error", env=played(good))
    duplicate = t.work / "duplicate-class-key.py"
    text = '{"charged":false,' + json.dumps(good)[1:]
    duplicate.write_text(f"print({text!r})\n")
    t.later(t.certify, class_file, *wanted, result="error", env=t.tools(HC_CLASS_CHECK=str(duplicate)))
    refused = [{**e, "reason": "HOST: no"} if n == 0 else e for n, e in enumerate(entries)]
    for value in ({**good, "entries": refused}, {**good, "together": "no"}, {"ok": False, "reason": "no"},
                  {**good, "entries": entries[1:]}):
        t.later(t.certify, class_file, *wanted, result="not-certified", env=played(value))
    for key in files:
        t.later(t.certify, class_file, *wanted, result="error",
                env=played({**good, "sha256": {**hashes, key: "0" * 64}}))
    for invalid in ("+" + entries[0]["selector"], entries[0]["selector"] + "_", ""):
        changed = {**entries[0], "selector": invalid}
        t.later(t.certify, class_file, *wanted, result="error",
                env=played({**good, "entries": [changed, *entries[1:]]}))
    for key in ("function_id", "statement", "offset", "premises"):
        changed = {**entries[0], key: [None] if key == "premises" else entries[0][key] + 1}
        t.later(t.certify, class_file, *wanted, result="error",
                env=played({**good, "entries": [changed, *entries[1:]]}))
    for changed in ({"format": "hc-class-check/v1"}, {"charged": False}, {"always": "ignored"},
                    {"sha256": None}):
        t.later(t.certify, class_file, *wanted, result="error", env=played({**good, **changed}))
    extra = {"kind": "external", "selector": "5", "reason": ""}
    for value in ([], [good, good], {**good, "statements": 1}, {**good, "entries": [*entries, extra]},
                  {**good, "entries": [*entries, entries[0]]}, {k: v for k, v in good.items() if k != "together"},
                  {k: v for k, v in good.items() if k != "ok"}, {**good, "entries": [{**entries[0], "reason": None}]}):
        t.later(t.certify, class_file, result="error", env=played(value))
    t.later(t.certify, class_file, result="error", env=played(good, code=1))
    external = {**good, "always": ["external_class_test"],
                "entries": [{**entries[0], "premises": ["external_entry_test"]}, *entries[1:]]}
    t.certify(class_file, *wanted, result="certified", env=played(external))
    denied = t.certify(class_file, *wanted, "--reject-external", result="not-certified", env=played(external))
    for name in ("external_class_test", "external_entry_test"):
        require(any(reason.endswith("assumption " + name) for reason in denied["reasons"]), f"missed {name}")
    t.later(t.certify, class_file, *wanted, result="error", env=played({**good, "always": [" external_class_test"]}))
    note = t.certify(class_file, *wanted, result="error", env=played(good, extra="warning: partial result"))
    require("contract-class" not in note["claims"] and row(note, "contract-class")["status"] == "untrusted answer",
            "accepted a class verdict alongside a warning")
    for env in (played(good, code=3), played(good, extra="PANIC at x")):
        t.later(t.certify, class_file, *wanted, result="error", env=env)


# --- calls of a contract --------------------------------------------------------------------------

CALLS = "finished-calls"
WHOLE, SOME = ["finished-calls", "finished-calls-listed"], ["finished-calls-listed"]
# The check runs only if one of its claims is required.
ASKED = ["--require", "finished-calls-listed"]
# The files that the check of a class reads, in the order of its arguments.
PARTS = ("sierra.json", "casm.json", "cert.json", "costs.json", "class-entries.json")


def contracts(t: Tests, folder: Path) -> None:
    """Calls of a contract: what the report claims, forged answers, and files that do not belong together."""
    def named(name):
        return folder / f"{name}.contract_class.json"

    whole, other = named("hello_starknet__hello_starknet"), named("minimal_contract__minimal_contract")
    # Only on request. Without it, a report has no claim about calls and none of their premises.
    for flags in ((), ("--require", "sierra-to-casm")):
        plain = t.certify(whole, *flags, result="certified")
        require(plain["claims"] == ["sierra-to-casm"] and all(c["id"] != CALLS for c in plain["units"][0]["checks"]),
                f"a check of calls that nobody asked for: {plain['claims']}")
        extra = {a["name"] for a in plain["units"][0]["assumptions"]} & {"class_start", "class_addresses", "class_replies",
                                                                        "starknet_os.program_tail", "air.range_check"}
        require(not extra, f"premises about calls in a report without a claim about them: {extra}")
        require(all(e["finished_calls"] is None and e["reason"] is None for e in plain["units"][0]["entry_points"]),
                "a verdict without a check")
        require(any("The rules of a Starknet call" in text for text in plain["not_covered"]), "the gap at the calls")
    report = t.certify(whole, "--require", CALLS, result="certified")
    check, unit = row(report, CALLS), report["units"][0]
    require(check["claims"] == WHOLE and check["reason"] is None, f"a whole class: {check}")
    require(not report["source_covered"], "a class has no source")
    require(all(e["finished_calls"] is True and e["reason"] is None for e in unit["entry_points"]), "entry points of a whole class")
    (proof,) = [p for p in unit["proved"] if p["checked_by"] == CALLS]
    require(proof["claim"] == CALLS and len(proof["entry_points"]) == len(unit["entry_points"]), f"the claim: {proof}")
    premises = {name for answer in check["receipt"]["entries"] for name in answer["premises"]}
    require(set(proof["premises"]) == premises <= {a["name"] for a in unit["assumptions"]}, "the premises of a call")
    require(any("Whether a call ends or succeeds" in text for text in report["not_covered"]), "the limits of a call")
    # Calls that end are not the claim about whole classes. Nothing here can reach that one without its own prover.
    require("contract-class" not in report["claims"] and row(report, "contract-class")["status"] == "not available",
            "a check of calls that end stands for the whole class")
    t.certify(whole, "--require", "contract-class", result="not-certified")
    partly(t, named)
    forged_calls(t, whole, check["receipt"])
    mixed_calls(t, whole, other)


def partly(t: Tests, named) -> None:
    """A class of which only some entry points are covered gets the weaker claim, and the report names them."""
    bridge = named("token_bridge__token_bridge")
    for path, refused in ((bridge, {"l1-handler": "no messages from L1"}),
                          (named("account__account"), {"external": "HOST-TYPE"})):
        report = t.certify(path, "--require", SOME[0], result="certified")
        check, unit = row(report, CALLS), report["units"][0]
        require(check["claims"] == SOME and check["reason"], f"a class in part: {check}")
        require("external" not in refused or check["help"], f"no help for {check['reason']}")
        good = [e for e in unit["entry_points"] if e["finished_calls"]]
        bad = [e for e in unit["entry_points"] if not e["finished_calls"]]
        require(good and {e["kind"] for e in bad} == set(refused), f"{path}: refused {bad}")
        require(all(refused[e["kind"]] in e["reason"] for e in bad), f"{path}: reasons {bad}")
        (proof,) = [p for p in unit["proved"] if p["checked_by"] == CALLS]
        require(proof["claim"] == SOME[0] and "NOTHING about the other entry points" in proof["limits"], f"{proof}")
        require(proof["entry_points"] == [f"{e['kind']} {e['name']}" for e in good], f"{path}: the covered entry points")
        require(any("does not list" in text for text in report["not_covered"]), f"{path}: the gap is not named")
        require(f"{len(good)} of {len(good) + len(bad)} entry points accepted" in check["reason"], check["reason"])
        t.later(t.certify, path, "--require", CALLS, result="not-certified")
        # The checker sees no L1 handler, so its answer about the others can say "every".
        scope = check["receipt"]["scope"]
        require(scope == ("every-entry-point" if path == bridge else "accepted-entry-points"), f"{path}: {scope}")
    mode = "set " + json.dumps([[["scope"], "every-entry-point"]])
    t.later(untrusted, t, named("account__account"), ASKED, CALLS, mode, t.fake(t.args.checker, finished_calls=mode))
    report = t.certify(named("circuit_contract__circuit_contract"), *ASKED, result="not-certified")
    check, unit = row(report, CALLS), report["units"][0]
    require(check["status"] == "refused" and not check["claims"] and "HOST-CLASS" in check["reason"], f"a refused class: {check}")
    require(all(e["finished_calls"] is False and e["reason"] == check["reason"] for e in unit["entry_points"]), "refused as a whole")
    require(any("The rules of a Starknet call" in text for text in report["not_covered"]), "the gap of a refused class")
    # Without an entry point that the model has, nothing is claimed about calls.
    value = json.loads(bridge.read_text())
    value["entry_points_by_type"] |= {"EXTERNAL": [], "CONSTRUCTOR": []}
    report = t.certify(program(t.work, "handler.contract_class.json", json.dumps(value)), *ASKED, result="not-certified")
    check = row(report, CALLS)
    require(check["status"] == "not applicable" and not check["claims"], f"only an L1 handler: {check}")


def forged_calls(t: Tests, path: Path, receipt) -> None:
    """Answers about calls that the files do not support."""
    first, second = receipt["entries"]
    changes = [[["result"], "refused"], [["theorem"], "HairyCairoChecker.V1.Starknet.Certified.sound"],
               [["entries"], [second, first]], [["entries"], [first, first]], [["entries"], [*receipt["entries"], second]],
               [["entries"], []], [["entries"], None], [["reason"], "no entry point is accepted"],
               [["entries", 0], {**first, "reason": "no"}], [["entries", 0, "reason"], ""],
               [["entries", 0], {k: v for k, v in first.items() if k != "premises"}],
               [["entries", 0], {**{k: v for k, v in first.items() if k != "premises"}, "reason": "no"}],
               [["entries", 0, "selector"], second["selector"]], [["entries", 0, "kind"], "constructor"],
               [["entries", 0, "function"], second["function"]], [["entries", 0, "offset"], second["offset"]],
               [["entries", 0, "premises"], [*first["premises"], "air.unknown"]],
               [["entries", 0, "premises"], first["premises"][::-1]], [["entries", 0, "premises"], []]]
    changes += [[["entries", 0, "premises"], [x for x in first["premises"] if x != name]] for name in first["premises"][:4]]
    for change in changes:
        mode = "set " + json.dumps([change])
        t.later(untrusted, t, path, ASKED, CALLS, mode, t.fake(t.args.checker, finished_calls=mode))
    for mode in ("crash", "hang", "exit 1", "exit 2", "error Segmentation fault", "error PANIC: rejected: OBL-X: no"):
        limit = ["--timeout", "4"] if mode == "hang" else []
        t.later(silent, t, path, limit, t.tools(HC_CHECK=t.fake(t.args.checker, finished_calls=mode)))


def silent(t, path, limit, env) -> None:
    """Without an answer about calls the required claim is not reached, and no entry point has a verdict."""
    report = t.certify(path, *limit, *ASKED, result="error", env=env)
    check = row(report, CALLS)
    require(check["status"] == "failed" and check["receipt"] is None, f"{check}")
    require(all(e["finished_calls"] is None for e in report["units"][0]["entry_points"]), "a verdict without an answer")
    # A report that did not ask for this check does not depend on it.
    t.certify(path, *limit, result="certified", env=env)


def mixed_calls(t: Tests, path: Path, other: Path) -> None:
    """Files of two classes. `hc` must not take the answer, and the checker must not accept a mixture."""
    folders = []
    for source in (path, other):
        folder = own_folder(t)
        t.certify(source, *ASKED, result="certified", env=t.tools(HC_CHECK=t.fake(t.args.checker, finished_calls=f"keep {folder}")))
        require(all((folder / name).is_file() for name in PARTS), f"kept files: {sorted(folder.iterdir())}")
        folders.append(folder)
    mine, foreign = folders
    for names in (*PARTS, ",".join(PARTS)):
        env = t.tools(HC_CHECK=t.fake(t.args.checker, finished_calls=f"swap {names} {foreign}"))
        t.later(t.certify, path, "--require", SOME[0], result="error", env=env)

    def ask(**changes):
        """The answer of the real checker, with some files replaced."""
        files = {name: mine / name for name in PARTS}
        for name, new in changes.items():
            name = {"sierra": PARTS[0], "casm": PARTS[1], "cert": PARTS[2], "costs": PARTS[3], "entries": PARTS[4]}[name]
            files[name] = new if isinstance(new, Path) else program(own_folder(t), name, new if isinstance(new, str) else json.dumps(new))
        done = subprocess.run([t.args.checker, CALLS, *files.values(), "--json"], capture_output=True, text=True, timeout=600)
        answer = json.loads(done.stdout)
        require(not done.stderr and done.returncode == (answer["result"] != "accepted"), f"{changes}: {done}")
        require([answer[f"{key}_sha256"] for key in ("sierra", "casm", "certificate", "costs", "entries")]
                == [hashlib.sha256(files[name].read_bytes()).hexdigest() for name in PARTS], "digests of the files")
        return answer

    require(ask()["scope"] == "every-entry-point", "the honest files")
    # Another table of entry points makes another class, so the answer can be yes. It has the digest of
    # that table, and then hc does not take it.
    for name, file in zip(("sierra", "casm", "cert", "costs"), PARTS):
        answer = ask(**{name: foreign / file})
        require(answer["result"] == "refused" and answer["reason"], f"{name} of another class: {answer}")
    # The same program in other bytes is another file, and the costs name the file.
    answer = ask(sierra=(mine / PARTS[0]).read_text() + "\n")
    require("OBL-COST-BIND" in answer["reason"], f"costs of another file: {answer}")
    cert = json.loads((mine / PARTS[2]).read_text())
    tables = json.loads((mine / PARTS[4]).read_text())
    a, b = tables["external"]
    inner = next(k for k in range(len(cert["functions"])) if k not in (a[1], b[1]))
    signature, offset, twice = "does not have the signature", "HOST-CLASS: offset", "same selector comes first"
    for name, rows, wanted in (
            ("offsets of each other", [[a[0], a[1], b[2]], [b[0], b[1], a[2]]], [offset, offset]),
            ("the function of another selector", [[a[0], b[1], a[2]], b], [offset, None]),
            ("an offset inside the function", [[a[0], a[1], a[2] + 2], b], [offset, None]),
            ("an offset after the code", [[a[0], a[1], 10**6], b], [offset, None]),
            ("an internal function", [[a[0], inner, cert["functions"][inner]["entry_pc"]], b], [signature, None]),
            ("no such function", [[a[0], 10**6, a[2]], b], ["HOST-CLASS", None]),
            ("one selector for two functions", [a, [a[0], *b[1:]]], [None, twice])):
        answer = ask(entries={**tables, "external": rows})
        reasons = [x.get("reason") for x in answer["entries"]]
        require(len(reasons) == 2 and all(r is None if w is None else r and w in r for r, w in zip(reasons, wanted)),
                f"{name}: {reasons}")
        require(answer["scope"] == "accepted-entry-points", f"{name}: scope")
        require(all(("premises" in x) != ("reason" in x) for x in answer["entries"]), f"{name}: rows")
    # `hc certify` writes all three lists. An older table has no list of L1 handlers, and it gives the same answers.
    require(tables["l1_handler"] == [], f"the class has no L1 handler: {tables}")
    old = {key: tables[key] for key in ("external", "constructor")}
    for given in (old, {**tables, "l1_handler": [a]}):
        answer = ask(entries=given)
        require(answer["entries"] == ask()["entries"] and answer["scope"] == "every-entry-point", f"with {given}: {answer}")
    for name, bad in (("an unknown table", {**tables, "l2_handler": []}), ("a missing table", {"external": [a, b]}),
                      ("no constructor, but L1 handlers", {"external": [a, b], "l1_handler": []}),
                      ("L1 handlers that are no list", {**tables, "l1_handler": None}), ("a short L1 handler", {**tables, "l1_handler": [a[:2]]}),
                      ("a selector in hex", {**tables, "external": [["0x5", *a[1:]]]}),
                      ("a selector outside the field", {**tables, "external": [[str(2**251 + 17 * 2**192 + 1), *a[1:]]]}),
                      ("a short row", {**tables, "external": [a[:2]]}), ("a long row", {**tables, "external": [[*a, 0]]}),
                      ("a negative offset", {**tables, "external": [[a[0], a[1], -1]]}), ("no table", [])):
        answer = ask(entries=bad)
        require(answer["result"] == "refused" and answer["reason"] and not answer["entries"], f"{name}: {answer}")


FROM_SOURCE = "contract-source"
SECOND_CONTRACT = """
#[starknet::contract]
mod second {
    #[storage]
    struct Storage {}
}
"""


def from_source(t: Tests) -> None:
    """The entry points of a class against the Cairo source of the contract. It is on request, and never a claim."""
    folder, contracts_ = t.class_file.parent, upstream_crate("cairo-lang-starknet") / "cairo_level_tests/contracts"
    hello, text = t.class_file, (contracts_ / "hello_starknet.cairo").read_text()
    source = program(t.work, "source/hello.cairo", text)
    plain = t.certify(hello, result="certified")
    require(all(c["id"] != FROM_SOURCE for c in plain["units"][0]["checks"]), "a comparison that nobody asked for")

    def ask(source, *more, result="certified", of=hello, env=None):
        report = t.certify(of, "--source", source, *more, result=result, env=env)
        check, found = row(report, FROM_SOURCE), report["units"][0]["contract_source"]
        require(check["offers"] == check["claims"] == [] and check["status"] == found["status"], f"a claim: {check}")
        require(not report["source_covered"] and not any(p["checked_by"] == FROM_SOURCE for p in report["units"][0]["proved"]),
                "the comparison counts as a proof about the source")
        named = "--source-entry" in more
        require(found["requested_scope"] == ("named-entry-points" if named else "every-entry-point"), "source request scope")
        if check["receipt"]:
            full = check["receipt"]["result"] == "accepted" and check["receipt"]["scope"] == "every-entry-point"
            require(found["complete"] is full and (named or result != "certified" or full), "source coverage")
        return report, check, found

    # Accepted. The rest of the report is as before, with one row more in the list of what is not covered.
    report, check, found = ask(source, "--source-entry", "get_balance,increase_balance", "-o", t.work / "source/kept")
    require(check["reason"] is None and found["help"] is None and check["receipt"]["scope"] == "every-entry-point", f"accepted: {check}")
    require({e["name"] for e in found["entries"] if e["accepted"]} == {"get_balance", "increase_balance"}
            and all("class_start" in e["premises"] and e["reason"] is None for e in found["entries"]), f"accepted: {found}")
    require({(e["kind"], e["selector"]) for e in found["entries"]}
            == {(e["kind"], e["selector"]) for e in report["units"][0]["entry_points"]}, "the entry points of the class")
    require(found["required"] == [{"name": n, "accepted": True} for n in ("get_balance", "increase_balance")], f"{found['required']}")
    require(found["files"] == [{"module": "crate", "path": str(source), "sha256": hashlib.sha256(text.encode()).hexdigest()}], "files")
    for key in ("claims", "required", "source_covered", "reasons", "result"):
        require(report[key] == plain[key], f"{key} changed: {report[key]}")
    mine, theirs = report["units"][0], plain["units"][0]
    require(all(mine[key] == theirs[key] for key in theirs if key != "checks")
            and mine["checks"] == [*theirs["checks"], check], "the option changes another part of the report")
    require(set(report["not_covered"]) - set(plain["not_covered"]) == {next(x for x in report["not_covered"] if "what our reader" in x)},
            "what is not covered")
    tables = json.loads((t.work / "source/kept/class-entries.json").read_text())
    require(tables["l1_handler"] == [] and len(tables["external"]) == 2 and tables["constructor"] == [], f"the kept table: {tables}")
    shown = subprocess.run([t.args.hc, "certify", hello, "--source", source], env=t.tools(), capture_output=True, text=True, check=True).stdout
    require("The Cairo source is NOT covered." in shown and "accepts 2 of 2 entry points. It is" in shown
            and "Compared with the Cairo source (experimental)" in shown, f"the text: {shown}")

    # A changed source is refused at the entry point that changed, with the name and the reason.
    other = program(t.work, "source/changed.cairo", text.replace("read() + amount", "read() - amount"))
    require(other.read_text() != text, "no change")
    report, check, found = ask(other, result="not-certified")
    rows = {e["name"]: e for e in found["entries"]}
    require(rows["get_balance"]["accepted"] and not rows["increase_balance"]["accepted"]
            and rows["increase_balance"]["reason"].startswith("sierra: "), f"a changed source: {rows}")
    require(check["status"] == "refused" and check["receipt"]["result"] == "accepted" and not found["complete"]
            and "increase_balance: sierra: " in check["reason"] and report["next"] == found["help"], "partial default comparison")
    report, check, found = ask(other, "--source-entry", "get_balance")
    require("1 of 2 entry points" in check["reason"] and not found["complete"], f"an answer in part: {check['reason']}")
    for names, wrong in (("increase_balance", "increase_balance: sierra: "), ("get_balance,nothing", "nothing: the source has no entry point")):
        report, check, found = ask(other, "--source-entry", names, result="not-certified")
        require(wrong in " ".join(report["reasons"]) and wrong in check["reason"] and report["next"] == found["help"], f"{names}: {report['reasons']}")
        require(check["status"] == "refused" and not all(r["accepted"] for r in found["required"]), f"{names}: {found['required']}")
    # No entry point accepted.
    none = program(t.work, "source/none.cairo", other.read_text().replace("            self.balance.read()\n", "            1\n"))
    report, check, _ = ask(none, result="not-certified")
    require(all(f"external {name}: sierra: " in " ".join(report["reasons"]) for name in ("get_balance", "increase_balance")), f"{report['reasons']}")

    # Two contracts in one file: the user has to name one.
    two = program(t.work, "source/two.cairo", text + SECOND_CONTRACT)
    report, _, _ = ask(two, result="not-certified")
    require("contract" in " ".join(report["reasons"]) and "--source-contract" in report["next"], f"two contracts: {report['reasons']}")
    ask(two, "--source-contract", "hello_starknet", "--source-entry", "increase_balance")
    ask(two, "--source-contract", "second", "--source-entry", "increase_balance", result="not-certified")
    ask(two, "--source-contract", "third", result="not-certified")

    # A class with an L1 handler. The file has it, and the report says that nothing is known about it.
    report, check, found = ask(contracts_ / "token_bridge.cairo", "--source-at", "cairo_level_tests::contracts::token_bridge",
                               "--source-entry", "get_version", "-o", t.work / "source/bridge", of=folder / "token_bridge__token_bridge.contract_class.json")
    [handler] = [e for e in report["units"][0]["entry_points"] if e["kind"] == "l1-handler"]
    tables = json.loads((t.work / "source/bridge/class-entries.json").read_text())
    require(tables["l1_handler"] == [[str(int(handler["selector"], 16)), handler["function"], handler["offset"]]], f"the L1 handler: {tables}")
    require({"kind": "l1-handler", "selector": handler["selector"], "name": "handle_deposit"} in found["not_in_source"]
            and not any(e["accepted"] and e["name"] == "handle_deposit" for e in found["entries"]), f"an L1 handler: {found}")
    run = subprocess.run([t.args.hc, "certify", folder / "token_bridge__token_bridge.contract_class.json", "--source", contracts_ / "token_bridge.cairo",
                          "--source-at", "cairo_level_tests::contracts::token_bridge"], env=t.tools(), capture_output=True, text=True)
    shown = " ".join(run.stdout.split())
    require(run.returncode == 1 and "l1_handler selector" in shown, "an L1 handler must block the default comparison")
    require("in the class, and not compared with the source: l1-handler handle_deposit. The reader knows no L1 handlers" in shown
            and "not accepted: handle_deposit: " in shown and "external handle_deposit" not in shown, f"the text about an L1 handler: {shown}")
    require(check["receipt"]["scope"] == "accepted-entry-points" and "class-entries.json" in report["units"][0]["sha256"], "scope")

    # A component in another file.
    modules = [("contracts", "contracts.cairo"), ("components", "components.cairo"), ("", "lib.cairo"),
               *((f"components::{x}", f"components/{x}.cairo") for x in ("erc20", "mintable", "ownable", "upgradable"))]
    more = [part for name, file in modules for part in ("--source-module",
            f"{'::'.join(filter(None, ('cairo_level_tests', name)))}={contracts_.parent / file}")]
    file, compiled = contracts_ / "with_ownable.cairo", folder / "with_ownable__ownable_balance.contract_class.json"
    at = ["--source-at", "cairo_level_tests::contracts::with_ownable", "--source-entry", "owner"]
    ask(file, *at, *more, of=compiled)
    ask(file, *at, of=compiled, result="not-certified")

    # With the original class. Here a class is its own original.
    report, check, _ = ask(source, "--original", hello, "--source-entry", "increase_balance")
    require(check["receipt"]["original"]["result"] == "accepted" and OWN in report["claims"], f"with an original: {check}")

    # Files that are not there, and options that do not fit.
    for args in ([t.work / "source/absent.cairo"], [t.work / "source"], [source, "--source-module", "a=/nonexistent.cairo"],
                 [source, "--source-module", f"crate={source}"]):
        report = t.certify(hello, "--source", *args, result="error")
        require(report["next"] and not report["units"], f"{args}: {report['reasons']}")
    report = t.certify(LOOP, "--source", source, result="error")
    require(report["code"] == "usage" and "--source compares a contract class" in report["reasons"][0], f"no class: {report['reasons']}")
    for args in (["--source-entry", "x"], ["--source-contract", "x"], ["--source-at", "x"], ["--source-module", f"x={source}"],
                 ["--source", source, "--source-module", "x"], ["--source", source, "--source-entry", ""],
                 ["--source", source, "--source-entry", "get_balance,"], ["--source", source, "--source-contract", ""],
                 ["--source", source, "--source-at", ""]):
        done = subprocess.run([t.args.hc, "certify", hello, *args], env=t.tools(), capture_output=True)
        require(done.returncode == 2 and not done.stdout, f"usage error {args}")
    kept = source.read_text()
    done = subprocess.run([t.args.hc, "certify", hello, "--source", source, "--report", source, "--json"], env=t.tools(), capture_output=True)
    require(done.returncode == 2 and source.read_text() == kept, "the report replaced the source")

    # Answers that the files do not support, and no answer. The class is certified without the option.
    receipt = ask(source)[1]["receipt"]
    first = receipt["entries"][0]
    changes = [[["result"], "refused"], [["scope"], "accepted-entry-points"], [["theorem"], "HairyCairoChecker.V1.Contract.other"],
               [["production"], True], [["entries"], []], [["entries"], [first, first]], [["entries"], [first]], [["unread"], {"a": "b"}],
               [["not_in_source"], [{"kind": "l1_handler", "selector": "1"}]], [["source_sha256"], {}], [["cross_check", "ran"], True],
               [["limits"], {}], [["limits", "status"], "proved"], [["required"], ["get_balance"]], [["original"], {"result": "accepted"}],
               [["entries", 0, "selector"], "1"], [["entries", 0, "kind"], "constructor"], [["entries", 0, "premises"], []],
               [["entries", 0, "name"], "other_name"], [["theorem"], "Other.V1.Contract.follows"],
               [["entries", 0, "reason"], "no"], [["entries", 0, "result"], "refused"]]
    changes += [[[key], "0" * 64] for key in receipt if key.endswith("_sha256") and key != "source_sha256"]
    for change in changes:
        mode = "set " + json.dumps([change])
        t.later(untrusted, t, hello, ["--source", source], FROM_SOURCE, mode, t.fake(t.args.checker, contract_source=mode))
    # An accepted answer about the changed source does not pass for one about the text that the user gave.
    t.later(untrusted, t, hello, ["--source", other], FROM_SOURCE, "other", t.fake(t.args.checker, contract_source=f"other {source}"))
    for mode in ("truncated", "twice", "extra text", "extra field", "noise", "exit 0"):
        t.later(untrusted, t, hello, ["--source", source], FROM_SOURCE, mode, t.fake(t.args.checker, contract_source=mode))
    for mode in ("crash", "exit 1", "exit 2", "error PANIC"):
        env = t.tools(HC_CHECK=t.fake(t.args.checker, contract_source=mode))
        report = t.certify(hello, "--source", source, result="error", env=env)
        require(row(report, FROM_SOURCE)["status"] == "failed", f"{mode}: {report['reasons']}")
        t.certify(hello, result="certified", env=env)
    # An older checker has no such command.
    report, check, _ = ask(source, result="not-certified", env=t.tools(HC_CHECK=t.fake(t.args.checker, usage="usage")))
    require("this hc-check has no command contract-source" in check["reason"], f"an older checker: {check}")
    during = program(t.work, "source/during.cairo", text)
    env = t.tools(HC_CHECK=t.fake(t.args.checker, contract_source=f"append {during}"))
    require("changed during the run" in t.certify(hello, "--source", during, result="error", env=env)["reasons"][0], "a source that changes")


OWN = "optimized-to-original"
# The files that `hc-check optimized-casm` reads, in its order.
COMPARED = ("original.sierra.json", "sierra.json", "casm.json", "cert.json", "original.costs.json", "costs.json",
            "signatures.json")


class Pair:
    """A class, the class that hc optimize makes from it, and programs that are neither."""

    def __init__(self, t: Tests, source: Path):
        self.t, self.folder = t, t.work / "pair"
        self.folder.mkdir()
        self.old, inputs = source, self.folder / "inputs"
        t.tool("class-inputs", source, "-o", inputs)
        self.sierra, self.entries = inputs / "input.sierra.json", inputs / "input.entries.json"
        subprocess.run([t.args.hc, "optimize", self.sierra, "--contract", "--entry-costs", self.entries, "-o",
                        self.folder / "bundle"], env=t.tools(**({"HC_OPT": t.args.opt} if t.args.opt else {})), capture_output=True, check=True)
        self.new = self.packed("new", self.folder / "bundle/program.sierra.json")

    def packed(self, name: str, sierra: Path) -> Path:
        out = self.folder / f"{name}.contract_class.json"
        self.t.tool("class-repack", self.old, sierra, "--pass-gas", "--compute", "-o", out)
        return out

    def changed(self, name: str, change) -> Path:
        value = json.loads(self.sierra.read_text())
        change(value)
        path = self.folder / f"{name}.sierra.json"
        path.write_text(json.dumps(value))
        return path


def swap_functions(value) -> None:
    """Two entry points with the same types take the place of each other."""
    first, second = value["funcs"][:2]
    require(first["signature"] == second["signature"], "two entry points with the same types")
    first["entry_point"], second["entry_point"] = second["entry_point"], first["entry_point"]


def other_constant(value) -> None:
    """One number becomes another number of the same type."""
    types = {row["id"]["id"]: row["long_id"] for row in value["type_declarations"]}
    numbers: dict[str, list[int]] = {}
    for row in value["libfunc_declarations"]:
        if row["long_id"]["generic_id"] == "const_as_immediate":
            inner = types[row["long_id"]["generic_args"][0]["Type"]["id"]]["generic_args"][0]
            numbers.setdefault(json.dumps(inner), []).append(row["id"]["id"])
    for statement in value["statements"]:
        call = statement.get("Invocation")
        for ids in numbers.values():
            if call and call["libfunc_id"]["id"] in ids and len(ids) > 1:
                call["libfunc_id"]["id"] = next(n for n in ids if n != call["libfunc_id"]["id"])
                return
    raise ValueError("no two numbers of one type")


def other_type(pair: Pair, name: str, of: Path) -> Path:
    """One user type of the class becomes another type. The class still compiles."""
    ids = [row["long_id"]["generic_args"][0]["UserType"]["id"] for row in
           json.loads(pair.sierra.read_text())["type_declarations"] if row["long_id"]["generic_id"] in ("Struct", "Enum")]
    value = json.loads(of.read_text())
    words = [int(word, 16) for word in value["sierra_program"]]
    number = next(n for n in (sum(part << 32 * k for k, part in enumerate(parts)) for parts in ids) if words.count(n) == 1)
    value["sierra_program"][words.index(number)] = hex(number ^ 1)
    return program(pair.folder, f"{name}.contract_class.json", json.dumps(value))


def other_number_type(value) -> None:
    """A constant of type u32 becomes one of type u64."""
    ids = {row["long_id"]["generic_id"]: row["id"]["id"] for row in value["type_declarations"]
           if not row["long_id"]["generic_args"]}
    found = next(row["long_id"] for row in value["type_declarations"] if row["long_id"]["generic_id"] == "Const"
                 and row["long_id"]["generic_args"][0].get("Type", {}).get("id") == ids["u32"])
    found["generic_args"][0]["Type"]["id"] = ids["u64"]


def other_operation_type(value) -> None:
    """An operation is about another type."""
    found = [row["long_id"]["generic_args"] for row in value["libfunc_declarations"]
             if row["long_id"]["generic_id"] == "store_temp"]
    found[0][0]["Type"]["id"] = found[1][0]["Type"]["id"]


def other_result_type(value) -> None:
    """An entry point has the type of its last argument as the type of its result."""
    signature = value["funcs"][0]["signature"]
    signature["ret_types"][-1] = signature["param_types"][-1]


def against_original(t: Tests, class_file: Path) -> None:
    """The CASM of an optimized class against the Sierra of the original, and every way to mix them up."""
    pair = Pair(t, class_file.with_name("with_erc20__erc20_contract.contract_class.json"))
    kept = t.work / "compared"
    report = t.certify(pair.new, "--original", pair.old, "-o", kept, result="certified")
    unit = report["units"][0]
    receipt = row(report, "optimized-casm")["receipt"]
    require({"sierra-to-casm", OWN} <= set(report["claims"]) and not report["source_covered"], f"claims: {report['claims']}")
    own = [p for p in unit["proved"] if p["claim"] == OWN]
    require(len(own) == 1 and own[0]["checked_by"] == "optimized-casm" and "until out of gas" in own[0]["strength"]
            and "ORIGINAL runs out of gas" in own[0]["limits"], f"the text of the claim: {own}")
    require({"same_network", "typed_caller", "field_addresses", "operation_types"} <= set(own[0]["premises"]),
            "premises of the claim")
    require("address" in next(a["text"] for a in unit["assumptions"] if a["name"] == "field_addresses"), "field memory")
    names, page = {a["name"] for a in unit["assumptions"]}, (REPO / "docs/assumptions.md").read_text()
    require(set(own[0]["premises"]) < names and all(f"`{name}`" in page for name in names), f"unexplained: {names}")
    require(not any("same_network" in p["premises"] for p in unit["proved"] if p["claim"] != OWN), "mixed premises")
    texts = {a["name"]: a["text"] for a in unit["assumptions"]}
    require(all(OWN in texts[name] for name in own[0]["premises"]), f"the texts of the premises: {texts}")
    at = {place for place, _ in receipt["places"]}
    found = [a for a in unit["assumptions"] if a["name"] == "open_types"]
    require(at and collections.Counter(what for _, what in receipt["places"]) == receipt["types"], "open types and their places")
    require(len(found) == 1 and found[0]["count"] == len(at) and found[0]["closed"] == 0
            and sorted(n for place in found[0]["places"] for n in place["statements"]) == sorted(at), f"the places: {found}")
    require(all(f"{what} {count}x" in texts["open_types"] for what, count in receipt["types"].items()), "open types in the text")
    reach = [point["open_assumptions"].get("open_types", 0) for point in unit["entry_points"]]
    require(0 in reach and 0 < max(reach) <= len(at), f"the open types of each entry point: {reach}")
    digests = {"original_sierra_sha256": "original.sierra.json", "original_costs_sha256": "original.costs.json",
               "sierra_sha256": "sierra.json", "costs_sha256": "costs.json", "casm_sha256": "casm.json",
               "certificate_sha256": "cert.json", "signatures_sha256": "signatures.json"}
    require(all(receipt[key] == unit["sha256"][name] for key, name in digests.items()), "digests of the receipt")
    # The other claims do not depend on the option, and nothing gives this claim without it.
    plain = t.certify(pair.new, result="certified")
    require([*plain["claims"], OWN] == report["claims"] and all(c["id"] != "optimized-casm" for c in plain["units"][0]["checks"]),
            "the claim without an original")
    require([c for c in unit["checks"] if c["id"] != "optimized-casm"] == plain["units"][0]["checks"], "other checks")

    def refused(name: str, new: Path, old: Path, reason: str) -> None:
        try:
            report = t.certify(new, "--original", old, result="not-certified")
            check = row(report, "optimized-casm")
            require(check["status"] == "refused" and reason in check["reason"], f"{check['status']}: {check['reason']}")
            require(OWN not in report["claims"], "a refused claim")
        except ValueError as e:
            raise ValueError(f"{name}: {e}") from e

    constant, swapped = (pair.changed(change.__name__, change) for change in (other_constant, swap_functions))
    selectors = json.loads(pair.new.read_text())
    points = selectors["entry_points_by_type"]["EXTERNAL"]
    points[0]["function_idx"], points[1]["function_idx"] = points[1]["function_idx"], points[0]["function_idx"]
    exchanged = program(pair.folder, "selectors.contract_class.json", json.dumps(selectors))
    t.later(refused, "a dearer program", pair.old, pair.new, "OBL-IMPROVE")
    t.later(refused, "another contract", pair.new, class_file, "entry points")
    t.later(refused, "swapped selectors", exchanged, pair.old, "entry points")
    # The network compiles a class before Sierra 1.5 with other settings, so its gas is not the one that is compared.
    named = {"sierra": "1.10.0", "compiler": UPSTREAM_VERSION}
    require(report["input"]["original_versions"] == named, f"versions of the original: {report['input']}")
    require(plain["input"]["original_versions"] is None, "versions without an original")
    for minor in (2, 4, 5):
        value = json.loads(pair.old.read_text())
        value["sierra_program"][:6] = [hex(n) for n in (1, minor, 0, 2, 6, 0)]
        aged = program(pair.folder, f"sierra 1.{minor}.contract_class.json", json.dumps(value))
        if minor < 5:
            t.later(refused, f"an original with Sierra 1.{minor}", pair.new, aged, f"the original has Sierra 1.{minor}.0 from Cairo 2.6.0")
        else:
            again = t.certify(pair.new, "--original", aged, result="certified")
            require(again["input"]["original_versions"] == {"sierra": "1.5.0", "compiler": "2.6.0"}, "versions of an older original")
    t.later(refused, "swapped selectors of the original", pair.new, exchanged, "entry points")
    for name, sierra in (("constant", constant), ("functions", swapped)):
        other = pair.packed(name, sierra)
        t.later(refused, f"other {name} in the original", pair.new, other, "OBL-IMPROVE")
        t.later(refused, f"other {name} in the new program", other, pair.old, "OBL-IMPROVE")

    for name, new, old in (("original", pair.new, other_type(pair, "old types", pair.old)),
                           ("new program", other_type(pair, "new types", pair.new), pair.old)):
        t.later(refused, f"another type in the {name}", new, old, "OBL-IMPROVE: a type declaration changed")

    # Honest answers about other files, and old receipts.
    def lies(name: str, mode: str, reason: str = "does not match") -> None:
        try:
            env = t.tools(HC_CHECK=t.fake(t.args.checker, optimized_casm=mode))
            check = row(t.certify(pair.new, "--original", pair.old, result="error", env=env), "optimized-casm")
            require(check["status"] == "untrusted answer" and reason in check["reason"], f"{check['status']}: {check['reason']}")
        except ValueError as e:
            raise ValueError(f"{name}: {e}") from e

    small = t.certify(class_file, "--original", class_file, result="certified")
    stale = json.dumps(row(small, "optimized-casm")["receipt"], separators=(",", ":"), sort_keys=True)
    t.later(lies, "the receipt of another pair", f"print {stale}")
    same = json.dumps(receipt, separators=(",", ":"), sort_keys=True)
    reverse = same.replace(receipt["sierra_sha256"], receipt["original_sierra_sha256"])
    t.later(lies, "a receipt for the original alone", f"print {reverse}")
    first, second = next((x, y) for x in receipt["places"] for y in receipt["places"] if x[1] == y[1] and x[0] < y[0])
    for name, change, reason in (
            ("a hidden place", {"places": receipt["places"][1:]}, "do not agree with their places"),
            ("no open types", {"types": {}}, "do not agree with their places"),
            ("a place twice", {"places": [second if x == first else x for x in receipt["places"]]}, "an open type twice"),
            ("a place outside the program", {"places": [[10**6, what] for _, what in receipt["places"]]}, "without a statement"),
            ("no places", {"places": None}, "no list of premises")):
        t.later(lies, name, f"print {json.dumps(receipt | change, separators=(',', ':'), sort_keys=True)}", reason)
    # The same change of a price in both tables keeps the comparison, but the CASM charges the old price.
    dear = [pair.folder / f"dear.{name}" for name in ("original.costs.json", "costs.json")]
    for path in dear:
        table = json.loads((kept / path.name.removeprefix("dear.")).read_text())
        next(f for f in table["libfuncs"] if f["generic"] == "storage_read_syscall")["branches"][0] += 100
        path.write_text(json.dumps(table))
    direct(t, pair, kept, receipt, dear, constant, swapped)
    # hc gives the seven files after the name of the command.
    for place, name in enumerate(COMPARED, 1):
        if name in ("casm.json", "cert.json", "signatures.json"):
            copy = pair.folder / f"spaced.{name}"
            copy.write_text((kept / name).read_text() + " ")
            t.later(lies, f"an answer about another {name}", f"argument {place} {copy}")

    # Without an answer there is no claim. The user asked for it, so the run fails.
    for mode in ("crash", "exit 0", "exit 1", "exit 3", "error Segmentation fault"):
        env = t.tools(HC_CHECK=t.fake(t.args.checker, optimized_casm=mode))
        t.later(t.certify, class_file, "--original", class_file, result="error", env=env)
        env = t.tools(HC_ORACLE=t.fake(t.args.oracle, signatures=mode))
        t.later(t.certify, class_file, "--original", class_file, result="error", env=env)
    for mode in ("noise", "twice", "truncated"):
        env = t.tools(HC_ORACLE=t.fake(t.args.oracle, signatures=mode))
        t.later(unproved, t, class_file, env)
    t.later(unproved, t, class_file, t.tools(HC_ORACLE=t.fake(t.args.oracle, signatures="field signatures")))
    t.later(t.certify, class_file, "--original", class_file, result="not-certified",
            env=t.tools(HC_CHECK=t.fake(t.args.checker, usage="usage")))
    # Both options need the other one, and a contract class.
    t.later(t.certify, class_file, "--require", OWN, result="error")
    t.later(t.certify, CORPUS / "loop_sum/program.cairo", "--original", class_file, result="error")
    t.later(t.certify, class_file, "--original", CORPUS / "loop_sum/program.cairo", result="error")
    t.later(t.certify, class_file, "--original", "/nonexistent.contract_class.json", result="error")
    # A report replaces neither class.
    copy = program(pair.folder, "copy.contract_class.json", pair.old.read_text())
    t.certify(pair.new, "--original", copy, "--report", copy, result="error")
    require(copy.read_text() == pair.old.read_text(), "a report over the original class")
    text = subprocess.run([t.args.hc, "certify", pair.new, "--original", pair.old], env=t.tools(), capture_output=True,
                          text=True, check=True).stdout
    text = " ".join(text.split())
    require(all(part in text for part in (f"Original: {pair.old} (it names Sierra 1.10.0 and compiler {UPSTREAM_VERSION})", f"Claims: {', '.join(report['claims'])}",
                                          "stops at the place where the ORIGINAL runs out of gas")), "the text for people")


def unproved(t, class_file, env) -> None:
    done = subprocess.run([t.args.hc, "certify", class_file, "--original", class_file, "--json"], env=env,
                          capture_output=True, text=True)
    report = json.loads(done.stdout)
    require(done.returncode in (1, 2) and report["exit_code"] == done.returncode and OWN not in report["claims"],
            f"forged types of the operations: {report['result']}")


def direct(t, pair, kept, receipt, dear, constant, swapped) -> None:
    """`hc-check optimized-casm` itself, on files that do not belong together."""
    def ask(changes) -> subprocess.CompletedProcess:
        files = [changes.get(name, kept / name) for name in COMPARED]
        return subprocess.run([t.args.checker, "optimized-casm", *files, "--json"], capture_output=True, text=True)

    def no(name: str, reason: str, changes) -> None:
        done = ask(changes)
        require(done.returncode == 1 and not done.stdout and f"rejected: {reason}" in done.stderr,
                f"{name}: {done.returncode} {done.stdout} {done.stderr}")

    def priced(sierra: Path) -> Path:
        out = sierra.with_suffix(".costs")
        t.tool("gas-costs", sierra, "-o", out, "--entry-costs", pair.entries)
        return out

    require(json.loads(ask({}).stdout) == receipt, "a replay of the receipt")
    old, new, old_costs, new_costs = "original.sierra.json", "sierra.json", "original.costs.json", "costs.json"
    entry = json.loads((kept / new_costs).read_text())
    entry["entry_costs"][0]["cost"] += 1
    paid = program(pair.folder, "paid.costs.json", json.dumps(entry))
    shorter = json.loads((kept / "cert.json").read_text())
    shorter["statements"][0]["impl"] = "uncertified"
    hole = program(pair.folder, "hole.cert.json", json.dumps(shorter))

    def types(name: str, change) -> dict:
        table = json.loads((kept / "signatures.json").read_text())
        change(table["signatures"])
        return {"signatures.json": program(pair.folder, f"{name}.signatures.json", json.dumps(table))}

    def typed(change) -> dict:
        """An original with other types, and a table of prices that is bound to it."""
        value = json.loads((kept / old).read_text())
        change(value)
        sierra = program(pair.folder, f"{change.__name__}.original.sierra.json", json.dumps(value))
        digest = hashlib.sha256(sierra.read_bytes()).hexdigest()
        table = json.loads((kept / old_costs).read_text()) | {"sierra_sha256": digest}
        return {old: sierra, old_costs: program(pair.folder, f"{change.__name__}.original.costs.json", json.dumps(table))}

    declared = json.loads((kept / new).read_text())
    kinds = {row["id"]["id"]: row["long_id"]["generic_id"] for row in declared["type_declarations"]}
    names = {row["id"]["id"]: row["long_id"]["generic_id"] for row in declared["libfunc_declarations"]}
    felt = next(n for n, kind in kinds.items() if kind == "felt252")

    def number_as_felt(rows) -> None:
        found = next(row for row in rows if names[row["id"]] == "const_as_immediate"
                     and kinds[row["branches"][0]["results"][0]["type"]] == "u32")
        found["branches"][0]["results"][0]["type"] = felt

    def without_one(rows) -> None:
        rows.remove(next(row for row in rows if names[row["id"]] == "revoke_ap_tracking"))
    cases = [
        ("the new program as the original", "OBL-META-SOLVE: the gas cost table is for", {old: kept / new}),
        ("the original as the new program", "OBL-META-SOLVE: the gas cost table is for", {new: kept / old}),
        ("the original on both sides, with new CASM", "OBL-GLUE-INSTANCE", {new: kept / old, new_costs: kept / old_costs}),
        ("another original", "OBL-IMPROVE: the programs differ", {old: constant, old_costs: priced(constant)}),
        ("another new program", "OBL-IMPROVE: the programs differ", {new: constant, new_costs: priced(constant)}),
        ("swapped functions in the original", "OBL-IMPROVE: the programs differ", {old: swapped, old_costs: priced(swapped)}),
        ("swapped functions in the new program", "OBL-IMPROVE: the programs differ", {new: swapped, new_costs: priced(swapped)}),
        ("a higher price in both tables", "OBL-GLUE-INSTANCE", {old_costs: dear[0], new_costs: dear[1]}),
        ("a higher price before", "OBL-JOIN: the two cost tables differ", {old_costs: dear[0]}),
        ("a higher price after", "OBL-JOIN: the two cost tables differ", {new_costs: dear[1]}),
        ("a higher price of an entry point", "OBL-IMPROVE: the entry points or their prices", {new_costs: paid}),
        ("another type of a result", "OBL-JOIN: the declarations do not fit", types("felt", number_as_felt)),
        ("an operation without types", "OBL-JOIN: the declarations do not fit", types("missing", without_one)),
        ("two types of one operation", "OBL-JOIN: two signatures", types("twice", lambda rows: rows.append(rows[0]))),
        ("an original with another type of a number", "OBL-IMPROVE: a type declaration changed", typed(other_number_type)),
        ("an original with another type of an operation", "OBL-IMPROVE: a libfunc declaration changed",
         typed(other_operation_type)),
        ("an original with another type of a result", "OBL-IMPROVE: the signature of an entry point changed",
         typed(other_result_type)),
        ("a statement without a proof", "statement 0: impl `uncertified`", {"cert.json": hole}),
    ]
    for case in cases:
        t.later(no, *case)


def real_adapters(t: Tests) -> None:
    """The adapter for contract classes with a real program. It is not part of `make check`."""
    if t.args.class_check:
        env = t.tools(HC_CLASS_CHECK=t.args.class_check, HC_HOST_RUN=t.args.host_run)
        command = [t.args.hc, "certify", t.args.class_file, "--json"]
        done = subprocess.run(command, env=env, capture_output=True, text=True)
        check = row(json.loads(done.stdout), "contract-class")
        require(check["status"] in ("accepted", "refused"), f"class check: {check}")
        print(f"real class adapter: {check['status']}: {check['reason']}")


FIELD, ADD, TRANSFER = "field.cairo", "add.cairo", "send128.cairo"
TEXTS = {FIELD: "fn main(x: felt252, y: felt252) -> felt252 {\n    if x == 0 { y * y } else { x - y }\n}\n",
         ADD: "use core::num::traits::OverflowingAdd;\n"
              "fn main(x: u32, y: u32) -> (u32, bool) { x.overflowing_add(y) }\n"}
TEXTS.update(fees.TEXTS)
TEXTS[TRANSFER] = """fn main(payer: u128, payee: u128, amount: u128) -> (u128, u128) {
    (payer - amount, payee + amount)
}
"""
# Programs with their flags, and the checks whose answers are changed. A program without a directory is one of TEXTS.
FORGED = [
    ((TRANSFER, "--no-gas", "--require", "source-to-sierra-transfer"), ["source-sierra-transfer"]),
    ((fees.SPLIT, "--no-gas", "--require", "source-to-sierra-split"), ["source-sierra-split"]),
    ((fees.SURCHARGE, "--no-gas", "--require", "source-to-sierra-surcharge"), ["source-sierra-surcharge"]),
    ((FIELD,), ["sierra-casm-complete", "lir-sierra", "sierra-casm-semantic", "source-check-metered"]),
    ((LOOP,), ["sierra-casm-complete", "sierra-casm-semantic", "source-names", "source-sierra", "source-casm"]),
    ((CORPUS / "felt_compare/program.cairo",), ["sierra-casm-safe"]),
    ((CLASS_FILE, *ASKED), [CALLS]),
    ((CLASS_FILE, "--original", CLASS_FILE), ["optimized-casm"]),
    ((FIELD, "--no-gas"), ["sierra-casm-typed", "source-names", "source-prove"]),
    ((ADD, "--no-gas"), ["source-check-open"]),
    ((REPO / "conformance/probes/equality/runtime.cairo", "--no-gas"), ["source-check"]),
    ((LOOP, "--no-gas"), ["sierra-casm-outcomes", "source-sierra"]),
    ((CORPUS / "div_rem/program.cairo", "--no-gas"), ["source-sierra", "source-casm"]),
    ((CORPUS / "sint_ops/program.cairo",), ["source-casm"]),
]
GROUPS = {
    "refusals": refusals, "warnings": warnings, "first-lines": first_lines, "places": places, "premises": premises, "projects": projects, "lying-projects": lying_projects,
    "official": official, "official-projects": official_projects, "lying-official": lying_official,
    "optimizing": optimizing,
    "own-library": own_library, "file-names": file_names, "usage": lambda t: usage(t, t.class_file), "files": files,
    "storage-safe": storage_safe, "capabilities": capabilities, "public-function": public_function, "transfer": transfer,
    "fee-split": lambda t: fees.check_fee(t, "split"),
    "fee-surcharge": lambda t: fees.check_fee(t, "surcharge"),
    "source-adapters": source_adapters, "single-reads": single_reads, "stored-files": stored_files, "read-names": read_names, "pairing": pairing,
    "weaker-claims": weaker_claims, "odd-inputs": odd_inputs, "overrides": lambda t: overrides(t, t.class_file),
    "class-reader": lambda t: class_reader(t, t.class_file), "class-adapter": lambda t: class_adapter(t, t.class_file),
    "class-calls": lambda t: contracts(t, t.class_file.parent), "class-source": from_source,
    "against-original": lambda t: against_original(t, t.class_file),
    "no-answers": lambda t: no_answers(t, LOOP), "mismatches": lambda t: mismatches(t, LOOP),
}
# The answers of one check. `forgeries` runs them, because several checks share an honest run.
GROUPS |= {f"forged-{name}": None for _, checks in FORGED for name in checks}
AREAS = {
    "report": ["capabilities", "refusals", "warnings", "first-lines", "places", "premises", "files", "usage", "overrides", "stored-files", "weaker-claims", "official"],
    "input": ["refusals", "warnings", "first-lines", "projects", "lying-projects", "own-library", "file-names", "odd-inputs", "usage",
              "official", "official-projects", "lying-official", "optimizing"],
    "source": ["transfer", "fee-split", "fee-surcharge", "public-function", "source-adapters", "single-reads", "stored-files", "weaker-claims", "file-names", "read-names", "pairing", "forged-source-*"],
    "backend": ["files", "no-answers", "mismatches", "forged-sierra-casm-*", "forged-lir-sierra"],
    "original": ["against-original", "forged-optimized-casm"],
    "class": ["storage-safe", "usage", "overrides", "premises", "class-*", "forged-finished-calls", "against-original", "forged-optimized-casm"],
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    selection = Selection(parser, list(GROUPS), AREAS)
    for name in ("oracle", "hc", "hs", "checker"):
        parser.add_argument(name, type=lambda p: str(Path(p).resolve(strict=True)))
    parser.add_argument("opt", type=lambda p: str(Path(p).resolve(strict=True)), nargs="?", help="for the group optimizing")
    for name in ("--class-check", "--class-file", "--host-run"):
        parser.add_argument(name, type=lambda p: str(Path(p).resolve(strict=True)))
    args = parser.parse_args()
    if args.class_check and not (args.class_file and args.host_run):
        parser.error("--class-check needs --class-file and --host-run")
    selection.read(args.only)
    with tempfile.TemporaryDirectory(prefix="hc-certify-test-") as folder:
        work, pool = Path(folder).resolve(), Pool()
        for name, text in TEXTS.items():
            program(work, name, text)
        for group in selection.chosen:
            if GROUPS[group]:
                pool.submit(group, GROUPS[group], Tests(args, work, pool, group))
        for (path, *flags), checks in FORGED:
            tests = {name: Tests(args, work, pool, group) for name in checks if (group := f"forged-{name}") in selection}
            if tests:
                pool.submit(next(iter(tests.values())).group, forgeries, tests, work / path, flags)
        pool.finish()
        real_adapters(Tests(args, work, pool, "class-check"))
        require(not list(work.glob(".hc-*")), "leaked working files")
    print(f"the slowest groups: {pool.slowest()}")
    selection.summary(f"hc certify: ok ({next(Tests.cases) - 1} forged, failed or refused answers)")


if __name__ == "__main__":
    main()
