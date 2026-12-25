"""Check that `hc certify` never reports more than the checker said.

Usage: python3 -I tools/test_certify.py HC_ORACLE HC HC_HS HC_CHECK
       [--class-check SCRIPT --class-file CLASS --host-run HOST_RUN]

A stand-in replaces one tool at a time. It gives forged, stale and truncated answers, crashes or
hangs. The options test the adapter for contract classes with a real program, which this repository
does not have yet.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import traceback

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION  # noqa: E402
from check_class_binding import fixture_root  # noqa: E402
from fetch_scarb import executable as scarb_program  # noqa: E402

CORPUS = REPO / "conformance/corpus"
PREFIX = "HairyCairoChecker.V1.SourceSierra."
TOP = {"format", "hc", "cairo", "input", "result", "exit_code", "reasons", "claims", "required",
       "reject_external", "source_covered", "production", "units", "not_covered", "overrides"}
UNIT = {"name", "metered", "refusal", "functions", "statements", "entry_points", "sources", "sha256",
        "proved", "assumptions", "checks"}
CHECK = {"id", "status", "reason", "help", "place", "receipt", "claims", "offers"}
PROVED = {"claim", "strength", "checked_by", "proved", "limits", "functions", "parts", "headroom", "runs", "theorem",
          "premises"}
PLACE = {"file", "line", "column", "function", "inside"}
CODES = {"certified": 0, "not-certified": 1, "error": 2}
# Facts that only the checker knows. A checker that lies about them is outside this test.
FREE = {"proof_scopes", "program", "search_nodes", "direct_calls", "result", "range_segment"}


# --- the stand-in ---------------------------------------------------------------------------------

def stand_in(plan_file: str, args: list[str]) -> int:
    plan = json.loads(Path(plan_file).read_text())
    mode = plan["modes"][args[0] if args else "usage"]
    if mode == "crash":
        os.kill(os.getpid(), signal.SIGKILL)
    if mode == "hang":
        time.sleep(60)
    if mode.startswith("exit "):
        return int(mode.split()[1])
    if mode.startswith("error "):
        print(mode.removeprefix("error "), file=sys.stderr)
        return 1
    if mode.startswith("print "):
        print(mode.removeprefix("print "))
        return plan.get("code", 0)
    if mode == "usage":
        # A checker of another version, without the commands that read any source.
        real = subprocess.run([plan["real"]], capture_output=True, text=True)
        print(re.sub(r"hc-check (source-(names|sierra|casm)|optimized-casm) ", "hc-check ", real.stderr), end="", file=sys.stderr)
        return 2
    if mode.startswith("text "):
        # A front end that compiles another text. It names the right file, and leaves it as it was.
        path = Path(args[1])
        own = path.read_bytes()
        path.write_bytes(Path(mode.removeprefix("text ")).read_bytes())
        try:
            return subprocess.run([plan["real"], *args]).returncode
        finally:
            path.write_bytes(own)
    if mode.startswith("project "):
        return dishonest(plan["real"], args, json.loads(Path(mode.removeprefix("project ")).read_text()))
    if mode == "edit source":
        path = Path(args[1])
        done = subprocess.run([plan["real"], *args]).returncode
        path.write_text(path.read_text() + "\n// changed\n")
        return done
    if mode.startswith("other "):
        args = [args[0], mode.removeprefix("other "), *args[2:]]
    if mode.startswith("swap "):
        # An honest answer about another file.
        place, file = mode.removeprefix("swap ").split(" ", 1)
        args[int(place)] = file
    real = subprocess.run([plan["real"], *args], capture_output=True)
    output = real.stdout
    if mode.startswith("file "):
        # Let the tool write its files, then change one of them.
        target = Path(args[args.index(mode.split()[1]) + 1])
        value = json.loads(target.read_bytes())
        key = mode.split()[2]
        value[key] = altered(value[key])
        target.write_text(json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n")
    elif mode.startswith("inside "):
        # The same for a file in a directory that the tool writes.
        target = Path(args[args.index("-o") + 1]) / mode.split()[1]
        value = json.loads(target.read_bytes())
        key = mode.split()[2]
        if key == "names":
            value["funcs"][0]["id"]["debug_name"] = "main"
        elif key == "limit":
            value["statements"][-1] = {"Return": []}
        elif key == "moved":
            value["7"] = value.pop("0")
        else:
            value[key] = altered(value[key])
        target.write_text(json.dumps(value, separators=(",", ":")))
    elif mode.startswith(("other ", "swap ")):
        pass
    elif mode.startswith("replace "):
        old, new = mode.split()[1:]
        require(old.encode() in output, f"the output has no {old}")
        output = output.replace(old.encode(), new.encode())
    elif mode == "truncated":
        output = output[:len(output) // 2]
    elif mode == "twice":
        output *= 2
    elif mode == "extra text":
        output += b"accepted\n"
    elif mode == "extra field":
        output = output.replace(b"{", b'{"aaa":1,', 1)
    elif mode == "noise":
        print("PANIC at checker", file=sys.stderr)
    elif mode.startswith("field "):
        value = json.loads(output)
        key = mode.removeprefix("field ")
        value[key] = altered(value[key])
        output = (json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n").encode()
    else:
        raise ValueError(f"unknown mode {mode}")
    sys.stdout.buffer.write(output)
    sys.stderr.buffer.write(real.stderr)
    return real.returncode


def dishonest(real: str, args: list[str], plan) -> int:
    """A front end that compiles other texts than the files have, and gives a list of files of its own."""
    own = {path: Path(path).read_bytes() for path in plan["texts"]}
    try:
        for path, text in plan["texts"].items():
            Path(path).write_text(text)
        done = subprocess.run([real, *args], capture_output=True)
    finally:
        for path, text in own.items():
            Path(path).write_bytes(text)
    lines = done.stderr.decode().splitlines()
    for number, line in enumerate(lines):
        if line.startswith("hc-sources "):
            listed = [p for p in json.loads(line.removeprefix("hc-sources ")) if p not in plan["hide"]]
            lines[number] = "hc-sources " + json.dumps(listed + plan["show"])
    sys.stdout.buffer.write(done.stdout)
    print("\n".join(lines), file=sys.stderr)
    return done.returncode


def altered(value):
    if isinstance(value, bool):
        return not value
    if isinstance(value, int):
        return value + 1
    if isinstance(value, str):
        return "0" * 64
    if isinstance(value, list):
        return value[1:] if value else ["0"]
    return {**value, "production": True}


# --- the tests ------------------------------------------------------------------------------------

def require(ok, text) -> None:
    if not ok:
        raise ValueError(text)


class Tests:
    def __init__(self, args, work: Path):
        self.args, self.work = args, work
        # Cases run in several threads, and next() gives no number twice.
        self.numbers = itertools.count(1)
        self.jobs: list = []

    def tools(self, **changes) -> dict[str, str]:
        # No test finds the class check of another build by accident.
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
        plan.write_text(json.dumps({"real": real, "modes": names, "code": code}))
        script = self.work / f"fake{number}"
        words = [sys.executable, "-I", __file__, "--stand-in", plan]
        # Go through Python only for the commands that the plan names.
        named = "|".join("''" if name == "usage" else shlex.quote(name) for name in names)
        script.write_text(f'#!/bin/sh\ncase "$1" in\n{named}) exec {shlex.join(map(str, words))} "$@";;\n'
                          f'*) exec {shlex.quote(real)} "$@";;\nesac\n')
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
        self.jobs.append((action, args, options))

    def finish(self) -> int:
        workers = max(1, int(os.environ.get("HC_CHECK_JOBS", "2")))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futures = [pool.submit(a, *args, **options) for a, args, options in self.jobs]
            try:
                failed = [future for future in as_completed(futures) if future.exception()]
            except BaseException:
                pool.shutdown(cancel_futures=True)
                raise
        for future in failed:
            traceback.print_exception(future.exception(), limit=-3)
        require(not failed, f"{len(failed)} of {len(futures)} groups of cases failed")
        return len(self.jobs)


def row(report, name):
    found = [c for c in report["units"][0]["checks"] if c["id"] == name]
    require(len(found) == 1, f"expected one check {name}")
    return found[0]


def program(work: Path, name: str, text: str) -> Path:
    path = work / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    return path


def forgeries(t: Tests, cases) -> None:
    """Every accepted answer of every check, changed in every way."""
    for (path, *flags), checks in cases:
        honest = t.certify(path, *flags, result="certified")
        for name in checks:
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
    for args in [["/nonexistent.cairo"], [t.work], [other], [REPO / "README.md"], [class_file, "--no-gas"],
                 [class_file.with_name(class_file.name.replace(".contract_class", ".compiled_contract_class"))]]:
        t.certify(*args, result="error")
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
    withheld = t.work / "withheld"
    t.certify(path, "--require", "source-to-casm-exact", "-o", withheld, result="not-certified")
    require(not withheld.exists(), "files of an uncertified run")
    for file, headline, covered in ((CORPUS / "array_ops/program.cairo", "Sierra to CASM", False),
                                    (path, "Cairo source to CASM (sound-only-words)", True)):
        text = subprocess.run([t.args.hc, "certify", file], env=t.tools(),
                              capture_output=True, text=True, check=True).stdout
        require(text.startswith(f"CERTIFIED: {headline}\n"), f"the headline of {file} is not {headline}")
        require(("The Cairo source is NOT covered." in text) != covered, f"{file}: the line about the source")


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
    entries = [{"kind": e["kind"], "selector": str(int(e["selector"], 16)), "reason": "", "premises": ["p"]}
               for e in unit["entry_points"]]
    good = {"ok": True, "name": "x", "entries": entries, "together": "", "statements": unit["statements"],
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
    refused = [{**e, "reason": "HOST: no"} if n == 0 else e for n, e in enumerate(entries)]
    for value in ({**good, "entries": refused}, {**good, "together": "no"}, {"ok": False, "reason": "no"},
                  {**good, "entries": entries[1:]}):
        t.later(t.certify, class_file, *wanted, result="not-certified", env=played(value))
    extra = {"kind": "external", "selector": "5", "reason": ""}
    for value in ([], [good, good], {**good, "statements": 1}, {**good, "entries": [*entries, extra]},
                  {**good, "entries": [*entries, entries[0]]}, {k: v for k, v in good.items() if k != "together"},
                  {k: v for k, v in good.items() if k != "ok"}, {**good, "entries": [{**entries[0], "reason": None}]}):
        t.later(t.certify, class_file, result="error", env=played(value))
    t.later(t.certify, class_file, result="error", env=played(good, code=1))
    for env in (played(good, code=3), played(good, extra="PANIC at x")):
        t.later(t.certify, class_file, *wanted, result="error", env=env)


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
                        self.folder / "bundle"], env=t.tools(), capture_output=True, check=True)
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
    require(report["claims"] == ["sierra-to-casm", OWN] and not report["source_covered"], f"claims: {report['claims']}")
    own = [p for p in unit["proved"] if p["claim"] == OWN]
    require(len(own) == 1 and own[0]["checked_by"] == "optimized-casm" and "until out of gas" in own[0]["strength"]
            and "ORIGINAL runs out of gas" in own[0]["limits"], f"the text of the claim: {own}")
    require({"same_network", "typed_caller", "operation_types"} <= set(own[0]["premises"]), "premises of the claim")
    names, page = {a["name"] for a in unit["assumptions"]}, (REPO / "docs/assumptions.md").read_text()
    require(set(own[0]["premises"]) < names and all(f"`{name}`" in page for name in names), f"unexplained: {names}")
    require(not any("same_network" in p["premises"] for p in unit["proved"] if p["claim"] != OWN), "mixed premises")
    digests = {"original_sierra_sha256": "original.sierra.json", "original_costs_sha256": "original.costs.json",
               "sierra_sha256": "sierra.json", "costs_sha256": "costs.json", "casm_sha256": "casm.json",
               "certificate_sha256": "cert.json", "signatures_sha256": "signatures.json"}
    require(all(receipt[key] == unit["sha256"][name] for key, name in digests.items()), "digests of the receipt")
    # The other claims do not depend on the option, and nothing gives this claim without it.
    plain = t.certify(pair.new, result="certified")
    require(plain["claims"] == ["sierra-to-casm"] and all(c["id"] != "optimized-casm" for c in plain["units"][0]["checks"]),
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
    t.later(refused, "swapped selectors of the original", pair.new, exchanged, "entry points")
    for name, sierra in (("constant", constant), ("functions", swapped)):
        other = pair.packed(name, sierra)
        t.later(refused, f"other {name} in the original", pair.new, other, "OBL-IMPROVE")
        t.later(refused, f"other {name} in the new program", other, pair.old, "OBL-IMPROVE")

    for name, new, old in (("original", pair.new, other_type(pair, "old types", pair.old)),
                           ("new program", other_type(pair, "new types", pair.new), pair.old)):
        t.later(refused, f"another type in the {name}", new, old, "OBL-IMPROVE: a type declaration changed")

    # Honest answers about other files, and old receipts.
    def lies(name: str, mode: str) -> None:
        try:
            env = t.tools(HC_CHECK=t.fake(t.args.checker, optimized_casm=mode))
            check = row(t.certify(pair.new, "--original", pair.old, result="error", env=env), "optimized-casm")
            require(check["status"] == "untrusted answer" and "does not match" in check["reason"], f"{check['status']}: {check['reason']}")
        except ValueError as e:
            raise ValueError(f"{name}: {e}") from e

    small = t.certify(class_file, "--original", class_file, result="certified")
    stale = json.dumps(row(small, "optimized-casm")["receipt"], separators=(",", ":"), sort_keys=True)
    t.later(lies, "the receipt of another pair", f"print {stale}")
    same = json.dumps(receipt, separators=(",", ":"), sort_keys=True)
    reverse = same.replace(receipt["sierra_sha256"], receipt["original_sierra_sha256"])
    t.later(lies, "a receipt for the original alone", f"print {reverse}")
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
            t.later(lies, f"an answer about another {name}", f"swap {place} {copy}")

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
    text = subprocess.run([t.args.hc, "certify", pair.new, "--original", pair.old], env=t.tools(), capture_output=True,
                          text=True, check=True).stdout
    text = " ".join(text.split())
    require(all(part in text for part in (f"Original: {pair.old}", "Claims: sierra-to-casm, optimized-to-original",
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


def main() -> None:
    if sys.argv[1:2] == ["--stand-in"]:
        sys.exit(stand_in(sys.argv[2], sys.argv[3:]))
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hc", "hs", "checker"):
        parser.add_argument(name, type=lambda p: str(Path(p).resolve(strict=True)))
    for name in ("--class-check", "--class-file", "--host-run"):
        parser.add_argument(name, type=lambda p: str(Path(p).resolve(strict=True)))
    args = parser.parse_args()
    if args.class_check and not (args.class_file and args.host_run):
        parser.error("--class-check needs --class-file and --host-run")
    class_file = fixture_root(UPSTREAM_VERSION) / "hello_starknet__hello_starknet.contract_class.json"
    with tempfile.TemporaryDirectory(prefix="hc-certify-test-") as folder:
        work = Path(folder).resolve()
        t = Tests(args, work)
        loop = CORPUS / "loop_sum/program.cairo"
        field = program(work, "field.cairo", "fn main(x: felt252, y: felt252) -> felt252 {\n"
                        "    if x == 0 { y * y } else { x - y }\n}\n")
        add = program(work, "add.cairo", "use core::num::traits::OverflowingAdd;\n"
                      "fn main(x: u32, y: u32) -> (u32, bool) { x.overflowing_add(y) }\n")
        closed = REPO / "conformance/probes/equality/runtime.cairo"
        refusals(t)
        places(t)
        projects(t)
        lying_projects(t)
        own_library(t)
        file_names(t)
        usage(t, class_file)
        files(t)
        source_adapters(t)
        stored_files(t)
        read_names(t)
        pairing(t)
        both_claims(t)
        odd_inputs(t)
        overrides(t, class_file)
        class_reader(t, class_file)
        class_adapter(t, class_file)
        against_original(t, class_file)
        no_answers(t, loop)
        mismatches(t, loop)
        forgeries(t, [
            ((field,), ["sierra-casm-complete", "lir-sierra", "sierra-casm-semantic",
                        "source-check-metered"]),
            ((class_file, "--original", class_file), ["optimized-casm"]),
            ((loop,), ["sierra-casm-semantic", "source-names", "source-sierra", "source-casm"]),
            ((CORPUS / "felt_compare/program.cairo",), ["sierra-casm-safe"]),
            ((field, "--no-gas"), ["sierra-casm-typed", "source-names", "source-prove"]),
            ((add, "--no-gas"), ["source-check-open"]),
            ((closed, "--no-gas"), ["source-check"]),
            ((loop, "--no-gas"), ["sierra-casm-outcomes", "source-sierra"]),
            ((CORPUS / "div_rem/program.cairo", "--no-gas"), ["source-sierra", "source-casm"]),
        ])
        count = t.finish()
        real_adapters(t)
        require(not list(work.glob(".hc-*")), "leaked working files")
    print(f"hc certify: ok ({count} forged, failed or refused answers)")


if __name__ == "__main__":
    main()
