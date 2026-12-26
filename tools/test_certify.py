"""Check that `hc certify` never reports more than the checker said.

Usage: python3 -I tools/test_certify.py HC_ORACLE HC HC_HS HC_CHECK [--only GROUP,...] [--list]
       [--class-check SCRIPT --class-file CLASS --host-run HOST_RUN]

A stand-in (tools/_stand_in.py) replaces one tool at a time. It gives forged, stale and truncated answers,
crashes or hangs. The class options test the adapter for contract classes with a real program, which this
repository does not have yet.

HC_CHECK_JOBS programs run at the same time (2 if it is not set). `--only` is for work on one part. It takes groups,
patterns such as `forged-*` and the areas that `--list` shows. The gate runs all groups.
"""

from __future__ import annotations

import argparse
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

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION  # noqa: E402
from _groups import Pool, Selection  # noqa: E402
from _stand_in import altered, require  # noqa: E402
import _payment_fees as fees  # noqa: E402
from _storage_safe import storage_safe  # noqa: E402
from check_class_binding import fixture_root  # noqa: E402
from fetch_scarb import executable as scarb_program  # noqa: E402

CORPUS = REPO / "conformance/corpus"
LOOP = CORPUS / "loop_sum/program.cairo"
PREFIX = "HairyCairoChecker.V1.SourceSierra."
TOP = {"format", "hc", "cairo", "input", "result", "exit_code", "reasons", "claims", "required", "code", "next",
       "reject_external", "source_covered", "production", "units", "not_covered", "overrides", "programs"}
UNIT = {"name", "metered", "refusal", "functions", "statements", "entry_points", "sources", "sha256",
        "proved", "assumptions", "checks"}
CHECK = {"id", "status", "reason", "help", "place", "receipt", "claims", "offers"}
PROVED = {"claim", "strength", "checked_by", "proved", "limits", "functions", "parts", "headroom", "runs", "theorem",
          "premises"}
PLACE = {"file", "line", "column", "function", "inside"}
CODES = {"certified": 0, "not-certified": 1, "error": 2}
# Facts that only the checker knows. A checker that lies about them is outside this test.
FREE = {"proof_scopes", "program", "search_nodes", "direct_calls", "result"}


# --- the tests ------------------------------------------------------------------------------------

class Tests:
    """What the cases of one group need. The groups run at the same time and share the directory."""

    # next() gives no number twice, also in several threads.
    numbers, cases = itertools.count(1), itertools.count(1)

    def __init__(self, args, work: Path, pool: Pool, group: str):
        self.args, self.work, self.pool, self.group = args, work, pool, group
        self.class_file = fixture_root(UPSTREAM_VERSION) / "hello_starknet__hello_starknet.contract_class.json"

    def tools(self, **changes) -> dict[str, str]:
        # No test finds the class check of another build by accident.
        base = {k: v for k, v in os.environ.items() if not k.startswith("HC_") or k == "HC_CORELIB"}
        return base | {"HC_HS": self.args.hs, "HC_CHECK": self.args.checker,
                       "HC_ORACLE": self.args.oracle} | changes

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
                or not given or report["next"] == given[0], f"{where}next step: {report['next']}")
        require(result != "error" or report["next"] or report["code"] == "other", f"{where}no next step")
        for unit in report["units"]:
            require(set(unit) == UNIT, f"{where}unit fields")
            places = [unit["refusal"]] if unit["refusal"] else []
            for check in unit["checks"]:
                require(set(check) == CHECK, f"{where}check fields")
                require(set(check["claims"]) <= set(check["offers"]), f"{where}claims of {check['id']}")
                if check["status"] != "accepted":
                    require(not check["claims"], f"{where}{check['id']} gives a claim without acceptance")
                places.append(check)
            require(all(p["place"] is None or set(p["place"]) == PLACE for p in places), f"{where}place")
            require(all(set(p) == PROVED for p in unit["proved"]), f"{where}proof fields")
            given = {claim for check in unit["checks"] for claim in check["claims"]}
            require({row["claim"] for row in unit["proved"]} <= given, f"{where}text without a check")
            require(set(report["claims"]) <= given, f"{where}a claim without a check")
        if result == "error":
            empty = not report["claims"] and not any(
                u["proved"] or any(c["claims"] or c["receipt"] for c in u["checks"]) for u in report["units"])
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
        for mode in modes:
            checker = t.fake(t.args.checker, **{name: mode})
            t.later(untrusted, t, path, flags, name, mode, checker)


def untrusted(t, path, flags, name, mode, checker) -> None:
    try:
        report = t.certify(path, *flags, result="error", env=t.tools(HC_CHECK=checker))
        require(row(report, name)["status"] == "untrusted answer", "wrong status")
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


def places(t: Tests) -> None:
    """A refused statement leads to the user's line, also when library code holds it."""
    report = t.certify(CORPUS / "loop_sum/program.cairo", "--require", "typed", result="not-certified")
    require(report["required"] == [{"claim": "typed", "reached": False}], "required claims")
    text = (CORPUS / "uint_narrow/program.cairo").read_text().splitlines()
    place = row(t.certify(CORPUS / "uint_narrow/program.cairo", result="certified"),
                "sierra-casm-semantic")["place"]
    require(place and place["file"].endswith("program.cairo") and 0 < place["line"] <= len(text), str(place))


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
    t.later(module_files, t, env)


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
    alone = t.certify(root / "src/lib.cairo", result="certified")
    require(set(alone["units"][0]["sources"]) == wanted, f"files without Scarb: {alone['units'][0]['sources']}")


def usage(t: Tests, class_file: Path) -> None:
    path = CORPUS / "loop_sum/program.cairo"
    other = program(t.work, "other.json", "{}")
    t.certify("/nonexistent.cairo", result="error")
    for args in [[t.work], [other], [REPO / "README.md"], [class_file, "--no-gas"],
                 [class_file.with_name(class_file.name.replace(".contract_class", ".compiled_contract_class"))]]:
        report = t.certify(*args, result="error")
        require(report["code"] == "usage" and report["next"], f"{args}: {report['code']}: {report['reasons']}")
    for args in [["--require", "everything"], ["--timeout", "0"]]:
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
            require(proved == [["main::main::main"]], f"{name} checked {proved}")
        proved = {p["checked_by"]: p for p in unit["proved"]}
        require(proved["source-casm"]["premises"] == ["honest_placement"], "forgot the placement premise")
        require(proved["source-prove"]["claim"] == "source-to-casm-exact", "lost the independent exact proof")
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
    path = program(t.work, "adapter.cairo", "fn main(x: felt252) -> felt252 { x + 1 }\n")
    plain = t.certify(path, "--require", "source-to-sierra,source-to-casm", result="certified")
    old = t.certify(path, result="certified", env=t.tools(HC_CHECK=t.fake(t.args.checker, usage="usage")))
    for name in ("source-names", "source-check-metered", "source-sierra", "source-casm"):
        require(row(old, name)["status"] == "not available", f"a checker without {name}")
    require(not old["source_covered"], "a claim about the source without the names of its functions")
    strengths = {("loop_sum",): ("sound-only", "sound-only-words"),
                 ("div_rem", "--no-gas"): ("exact", "exact-words, honest placement"),
                 ("panic_path", "--no-gas"): ("panic-results", "exact-words, honest placement"),
                 ("boolean_ops", "--no-gas"): ("exact", "exact, honest placement")}
    for (name, *flags), expected in strengths.items():
        report = t.certify(CORPUS / name / "program.cairo", *flags, result="certified")
        found = {p["checked_by"]: p for p in report["units"][0]["proved"]}
        got = tuple(found[check]["strength"] for check in ("source-sierra", "source-casm"))
        require(got == expected, f"{name}: {got}")
        # A proof for an honest placement of memory never counts as one for every accepted run.
        claims = {c for c in report["claims"] if c.startswith("source-to-casm")}
        require(claims == {"source-to-casm-honest" if flags else "source-to-casm"}, f"{name}: {claims}")
        premise = "honest_placement" if flags else "gas_headroom"
        require(found["source-casm"]["premises"] == [premise], f"{name}: premises of the claim")
        assumed = {a["name"] for a in report["units"][0]["assumptions"]} & {"honest_placement", "gas_headroom"}
        require(assumed == {premise}, f"{name}: {assumed} among the assumptions")
        require(any("honest_placement" in text for text in report["not_covered"]) == bool(flags), f"{name}: gaps")
        for claim in ("source-to-casm", "source-to-casm-exact") if flags else ("source-to-casm-honest",):
            t.later(t.certify, CORPUS / name / "program.cairo", *flags, "--require", claim, result="not-certified")
        require(found["source-sierra"]["runs"] in ("every run stops", "only runs that end"), f"{name}: runs")
        require((found["source-casm"]["headroom"] is None) == bool(flags), f"{name}: headroom")
    digests = plain["units"][0]["sha256"]
    sierra = {"result": "accepted", "claim": PREFIX + "ValidatedMetered", "policy": "sound-only",
              "runs": "every run stops", "table": [[0, 0]],
              "source_sha256": digests["program.cairo"], "sierra_sha256": digests["sierra.json"]}
    casm = {"result": "accepted", "claim": PREFIX + "WholeMetered.soundOnly", "policy": "sound-only",
            "headroom": {"main": 7}, "table": [[0, 0]], "source_sha256": digests["program.cairo"],
            "sierra_sha256": digests["sierra.json"], "casm_sha256": digests["casm.json"]}

    def played(value, name, code=0):
        text = value if isinstance(value, str) else json.dumps(value, separators=(",", ":"), sort_keys=True)
        modes = {"source_sierra": "exit 3", "source_casm": "exit 3", name: "print " + text}
        return t.tools(HC_CHECK=t.fake(t.args.checker, code, **modes))

    words = {**casm, "claim": PREFIX + "WholeMetered.wordsSoundOnly", "policy": "sound-only-words"}
    for name, good, claim in (("source_sierra", sierra, "source-to-sierra"),
                              ("source_casm", casm, "source-to-casm"), ("source_casm", words, "source-to-casm")):
        report = t.certify(path, "--require", claim, result="certified", env=played(good, name))
        strengths = [p["strength"] for p in report["units"][0]["proved"] if p["claim"] == claim]
        require(strengths == [good["policy"]], f"{claim}: {strengths}")
        bad = [{**good, key: altered(value)} for key, value in good.items()]
        bad += [{**good, "table": table} for table in ([], [[0, 9]], [[0, 0], [1, 0]], [[0]], [["0", 0]])]
        bad += [{**good, "policy": "exact-words"}, {**good, "claim": PREFIX + "Whole.exactWords", "policy": "exact-words"},
                {**good, "claim": words["claim"] if good is casm else casm["claim"]},
                {**good, "claim": PREFIX + "Validated", "policy": "exact"},
                {**good, "claim": PREFIX + "Whole.exact", "policy": "exact"}, "", "{", {},
                {k: v for k, v in good.items() if k != "table"}]
        for value in bad:
            t.later(t.certify, path, result="error", env=played(value, name))
        refused = {k: v for k, v in good.items() if k.endswith("sha256")}
        refused |= {"result": "refused", "reason": "OBL-X: statement 0: no"}
        t.later(adapter_refusal, t, path, name.replace("_", "-"), "refused", played(refused, name, 1))
        wrong = {**refused, "source_sha256": "0" * 64}
        t.later(adapter_refusal, t, path, name.replace("_", "-"), "failed", played(wrong, name, 1))
        t.later(adapter_refusal, t, path, name.replace("_", "-"), "failed", played(good, name, 1))


def adapter_refusal(t, path, name, status, env) -> None:
    report = t.certify(path, result="certified", env=env)
    require(row(report, name)["status"] == status, f"{name}: expected {status}")


def stored_files(t: Tests) -> None:
    """The report says whether the checker read the source or only knows this one file."""
    path = CORPUS / "felt_arith/program.cairo"
    general = "fn main(x: felt252) -> felt252 { x + 1 }\n"
    for file, strength in ((path, "exact, stored file"),
                           (program(t.work, "general.cairo", general), "exact")):
        report = t.certify(file, "--require", "source-to-casm-exact", result="certified")
        found = [p["strength"] for p in report["units"][0]["proved"] if p["claim"] == "source-to-casm-exact"]
        require(found == [strength], f"{file}: {found}")
    copy = program(t.work, "comment.cairo", path.read_text() + "// a comment\n")
    report = t.certify(copy, result="certified")
    require("source-to-casm-exact" not in report["claims"], "a changed stored file keeps its proof")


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


def both_claims(t: Tests) -> None:
    """A proof for every accepted run and one for an honest placement. The report must not deny the first."""
    path = program(t.work, "both.cairo", "fn main(x: felt252) -> felt252 { x + 1 }\n")
    report = t.certify(path, "--no-gas", "--require", "source-to-casm-exact,source-to-casm-honest", result="certified")
    require(not any("honest_placement" in text for text in report["not_covered"]), "a gap that a claim closes")


def odd_inputs(t: Tests) -> None:
    """Links out of the directory, line breaks in a name, and a loop without a gas counter."""
    outside = program(t.work, "outside/helper.cairo", "pub fn h(x: felt252) -> felt252 { x + 1 }\n")
    path = program(t.work, "linked/main.cairo", "mod helper;\nfn main(x: felt252) -> felt252 { helper::h(x) }\n")
    link = path.with_name("helper.cairo")
    link.symlink_to(outside)
    why = t.certify(path, result="not-certified")["units"][0]["refusal"]
    require(str(outside) in why["reason"] and "symbolic link" in why["help"], f"link: {why}")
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


def own_library(t: Tests) -> None:
    """A core library in another place, also below the program. Its files are not files of the program."""
    cache = Path(os.environ.get("HC_CORELIB", Path.home() / f".cache/hairy-cairo/cairo-{UPSTREAM_VERSION}/corelib/src"))
    folder = own_folder(t)
    for name in ("library", "app/library"):
        shutil.copytree(cache, folder / name)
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
    for listed, reason in (([], "the list lacks it"), (["stray.cairo"], "no `mod` line leads to it")):
        folder = own_folder(t)
        path, _ = program(folder, "p.cairo", TEN), program(folder, "stray.cairo", TEN)
        plan = program(folder, "plan.json", json.dumps({"texts": {}, "hide": [] if listed else [str(path)],
                                                        "show": [str(folder / name) for name in listed]}))
        env = t.tools(HC_HS=t.fake(t.args.hs, compile_cairo=f"project {plan}"))
        require(reason in " ".join(t.certify(path, result="error", env=env)["reasons"]), f"files of one program: {listed}")


def overrides(t: Tests, class_file: Path) -> None:
    """A reader of the report sees which programs did not come from the installation."""
    path = program(t.work, "override.cairo", "fn main(x: felt252) -> felt252 { x + 1 }\n")
    more = {"HC_SCARB": "/bin/echo", "HC_CLASS_CHECK": "/nonexistent/class-check", "HC_CHECK_JOBS": "1"}
    for file, names in ((path, {"HC_HS", "HC_CHECK", "HC_ORACLE"}),
                        (class_file, {"HC_HS", "HC_CHECK", "HC_ORACLE", "HC_CLASS_CHECK"})):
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
    other = class_file.with_name("minimal_contract__minimal_contract.contract_class.json")
    modes = [f"other {other}", "crash", "exit 0", "inside input.sierra.json statements",
             "inside input.sierra.json type_declarations", "inside input.sierra.json limit",
             "inside input.sierra.json names", "inside input.entries.json 0", "inside input.entries.json moved"]
    for mode in modes:
        oracle = t.fake(t.args.oracle, class_inputs=mode)
        t.later(lying_reader, t, class_file, mode, t.tools(HC_ORACLE=oracle))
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


def lying_reader(t, class_file, mode, env) -> None:
    try:
        reasons = " ".join(t.certify(class_file, result="error", env=env)["reasons"])
        require(mode in ("crash", "exit 0") or "another Sierra program or other entry points" in reasons, reasons)
    except ValueError as e:
        raise ValueError(f"class-inputs with {mode}: {e}") from e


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
    ((LOOP,), ["sierra-casm-semantic", "source-names", "source-sierra", "source-casm"]),
    ((CORPUS / "felt_compare/program.cairo",), ["sierra-casm-safe"]),
    ((FIELD, "--no-gas"), ["sierra-casm-typed", "source-names", "source-prove"]),
    ((ADD, "--no-gas"), ["source-check-open"]),
    ((REPO / "conformance/probes/equality/runtime.cairo", "--no-gas"), ["source-check"]),
    ((LOOP, "--no-gas"), ["sierra-casm-outcomes", "source-sierra"]),
    ((CORPUS / "div_rem/program.cairo", "--no-gas"), ["source-sierra", "source-casm"]),
]
GROUPS = {
    "refusals": refusals, "places": places, "projects": projects, "lying-projects": lying_projects,
    "own-library": own_library, "file-names": file_names, "usage": lambda t: usage(t, t.class_file), "files": files,
    "storage-safe": storage_safe, "capabilities": capabilities, "public-function": public_function, "transfer": transfer,
    "fee-split": lambda t: fees.check_fee(t, "split"),
    "fee-surcharge": lambda t: fees.check_fee(t, "surcharge"),
    "source-adapters": source_adapters, "stored-files": stored_files, "read-names": read_names, "pairing": pairing,
    "both-claims": both_claims, "odd-inputs": odd_inputs, "overrides": lambda t: overrides(t, t.class_file),
    "class-reader": lambda t: class_reader(t, t.class_file), "class-adapter": lambda t: class_adapter(t, t.class_file),
    "no-answers": lambda t: no_answers(t, LOOP), "mismatches": lambda t: mismatches(t, LOOP),
}
# The answers of one check. `forgeries` runs them, because several checks share an honest run.
GROUPS |= {f"forged-{name}": None for _, checks in FORGED for name in checks}
AREAS = {
    "report": ["capabilities", "refusals", "places", "files", "usage", "overrides", "stored-files", "both-claims"],
    "input": ["refusals", "projects", "lying-projects", "own-library", "file-names", "odd-inputs", "usage"],
    "source": ["transfer", "fee-split", "fee-surcharge", "public-function", "source-adapters", "stored-files", "both-claims", "file-names", "read-names", "pairing", "forged-source-*"],
    "backend": ["files", "no-answers", "mismatches", "forged-sierra-casm-*", "forged-lir-sierra"],
    "class": ["storage-safe", "usage", "overrides", "class-*"],
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    selection = Selection(parser, list(GROUPS), AREAS)
    for name in ("oracle", "hc", "hs", "checker"):
        parser.add_argument(name, type=lambda p: str(Path(p).resolve(strict=True)))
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
