"""Check that `hc certify` never reports more than the checker said.

Usage: python3 -I tools/test_certify.py HC_ORACLE HC HC_HS HC_CHECK HC_OPT

A stand-in replaces one tool at a time. It gives forged, stale and truncated answers, crashes or
hangs. The check of contract classes also gets files that do not belong together.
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
import threading
import time
import traceback

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION  # noqa: E402
from check_class_binding import fixture_root  # noqa: E402
from fetch_scarb import executable as scarb_program  # noqa: E402

CORPUS = REPO / "conformance/corpus"
PREFIX = "HairyCairoChecker.V1.SourceSierra."
TOP = {"format", "hc", "cairo", "input", "frontend", "result", "exit_code", "reasons", "suggestion", "claims",
       "required", "reject_external", "source_covered", "production", "units", "not_covered", "overrides"}
UNIT = {"name", "metered", "refusal", "functions", "statements", "entry_points", "sources", "sha256",
        "proved", "assumptions", "checks"}
CHECK = {"id", "status", "reason", "help", "place", "receipt", "claims", "offers"}
PROVED = {"claim", "strength", "checked_by", "proved", "limits", "functions", "parts", "headroom", "runs", "theorem",
          "premises", "entry_points"}
ENTRY = {"kind", "selector", "name", "function", "offset", "accepted", "reason"}
PLACE = {"file", "line", "column", "function", "inside"}
CODES = {"certified": 0, "not-certified": 1, "error": 2}
# The claims about Sierra. The official front end allows no other one.
BACK = {"sierra-to-casm", "typed", "typed-family", "safe-typing"}
# Facts that only the checker knows. A checker that lies about them is outside this test.
FREE = {"proof_scopes", "program", "search_nodes", "direct_calls", "result"}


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
    if mode.startswith("status "):
        # The honest files with another exit code.
        old, new = map(int, mode.split()[1:])
        require(subprocess.run([plan["real"], *args]).returncode == old, f"{mode}: another exit code")
        return new
    if mode.startswith("error "):
        print(mode.removeprefix("error "), file=sys.stderr)
        return 1
    if mode.startswith("print "):
        print(mode.removeprefix("print "))
        return plan.get("code", 0)
    if mode == "usage":
        # A checker of another version, without the commands that read any source.
        real = subprocess.run([plan["real"]], capture_output=True, text=True)
        print(re.sub(r"hc-check source-(names|sierra|casm) ", "hc-check ", real.stderr), end="", file=sys.stderr)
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
    if mode.startswith("member "):
        return other_member(plan["real"], args, json.loads(Path(mode.removeprefix("member ")).read_text()))
    if mode.startswith("append "):
        # Change a file of the user, and give the honest answer.
        with Path(mode.removeprefix("append ")).open("a") as file:
            file.write("\n")
        return subprocess.run([plan["real"], *args]).returncode
    if mode == "edit source":
        path = Path(args[1])
        done = subprocess.run([plan["real"], *args]).returncode
        path.write_text(path.read_text() + "\n// changed\n")
        return done
    if mode.startswith("other "):
        args = [args[0], mode.removeprefix("other "), *args[2:]]
    if mode.startswith("keep "):
        for path in filter(os.path.isfile, args[1:]):
            shutil.copy2(path, mode.removeprefix("keep "))
    if mode.startswith("swap "):
        # The honest checker on files of which some belong to another program.
        folder = Path(mode.split(" ", 2)[2])
        names = mode.split(" ", 2)[1].split(",")
        args = [str(folder / Path(a).name) if Path(a).name in names else a for a in args]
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
    elif mode.startswith(("other ", "keep ", "swap ")):
        pass
    elif mode.startswith("set "):
        # Put values into the answer. A path to nowhere is an error of the test.
        value = json.loads(output)
        for (*path, last), new in json.loads(mode.removeprefix("set ")):
            place = value
            for key in path:
                place = place[key]
            place[last] = new
        output = (json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n").encode()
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


def other_member(real: str, args: list[str], plan) -> int:
    """A front end that changes a file of another member of the workspace, and perhaps restores it."""
    path, compiled = Path(plan["path"]), Path(plan["state"])
    if args[0] == "compile":
        if plan["restore"] == "second backend" and compiled.exists():
            path.write_text(TEN)
        return subprocess.run([real, *args]).returncode
    metadata = json.loads(Path(os.environ["HC_SCARB_METADATA"]).read_text())
    done = subprocess.run([real, *args]).returncode
    if metadata["compilation_units"][0]["target"]["name"] == plan["during"]:
        path.write_text(TWELVE)
    else:
        compiled.touch()
        if plan["restore"] == "front end":
            path.write_text(TEN)
    return done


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
        base = {k: v for k, v in os.environ.items() if not k.startswith("HC_") or k == "HC_CORELIB"}
        return base | {"HC_HS": self.args.hs, "HC_CHECK": self.args.checker,
                       "HC_ORACLE": self.args.oracle} | changes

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
            require(all(set(e) == ENTRY for e in unit["entry_points"]), f"{where}entry point fields")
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
                or any(e["accepted"] for e in u["entry_points"]) for u in report["units"])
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
                                                  "restore": restore}))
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
HELLO = 'fn main() {\n    println!("Hello");\n}\n'


def official(t: Tests) -> None:
    """Programs that only the official front end compiles. Nothing is ever claimed about their source."""
    hello = program(t.work, "official/it's hello.cairo", HELLO)
    report = t.certify(hello, result="not-certified")
    require(report["frontend"] == "native" and "println!" in report["units"][0]["refusal"]["help"], f"hello: {report}")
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
    # The official compiler only warns about this one. It reads the files that hc found.
    program(t.work, "official/part.cairo", "pub fn f() -> u32 {\n    let x = 5;\n    7\n}\n")
    warned = program(t.work, "official/main.cairo", "mod part;\nfn main() -> u32 { part::f() }\n")
    report = t.certify(warned, result="not-certified")
    require("with a warning" in report["units"][0]["refusal"]["help"] and report["suggestion"], f"a warning: {report}")
    report = t.certify(warned, *OFFICIAL, result="certified")
    require(len(report["units"][0]["sources"]) == 2, f"sources: {report['units'][0]['sources']}")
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
    lib = program(root, "src/lib.cairo", '#[executable]\nfn main() {\n    println!("{}", help::one());\n}\n')
    program(t.work, "help/Scarb.toml", PACKAGE.format("help"))
    program(t.work, "help/src/lib.cairo", "pub fn one() -> u32 {\n    1\n}\n")
    report = t.certify(root, result="not-certified", env=env)
    require(report["suggestion"] and "println!" in report["units"][0]["refusal"]["help"], f"an executable: {report}")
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
        gaps = t.certify(REPO / source, result="certified")["not_covered"]
        require(any("contract that Scarb builds" in gap for gap in gaps) == noted, f"{source}: {gaps}")
    # `one` is private in an edition that has private items, and the other crate has such an edition.
    program(t.work, "help/src/lib.cairo", "fn one() -> u32 {\n    1\n}\n")
    why = t.certify(root, *OFFICIAL, result="not-certified", env=env)["units"][0]["refusal"]
    require("not visible" in why["reason"], f"an edition: {why}")


def optimizing(t: Tests) -> None:
    """hc optimize and hc verify offer the official front end too, and name a wrong path as the user typed it."""
    env = t.tools(HC_OPT=t.args.opt, HC_SCARB=str(scarb_program(UPSTREAM_VERSION)))

    def run(*args, status=0) -> str:
        done = subprocess.run([str(arg) for arg in args], cwd=t.work, env=env, capture_output=True, text=True)
        require(done.returncode == status, f"{args}: exit code {done.returncode}: {done.stderr}")
        return done.stderr

    hello = program(t.work, "optimize/it's hello.cairo", HELLO)
    out = t.work / "optimize/out"
    rest = ["--against", hello, "--no-gas"]
    text = run(t.args.hc, "optimize", hello, "--no-gas", "-o", out, status=3)
    words = shlex.split(text.splitlines()[-1])
    require("none about the source" in text and words[-2:] == list(OFFICIAL), f"optimize: {text}")
    require(not out.exists(), "files of a refused program")
    run(*words)
    text = run(t.args.hc, "verify", out, *rest, status=3)
    words = shlex.split(text.splitlines()[-1])
    require(words == [str(arg) for arg in (t.args.hc, "verify", out, *rest, *OFFICIAL)], f"verify: {text}")
    run(*words)
    # The bundle of another program.
    other = program(t.work, "optimize/other.cairo", HELLO.replace("Hello", "Other"))
    run(t.args.hc, "verify", out, "--against", other, "--no-gas", *OFFICIAL, status=1)
    wrong = program(t.work, "optimize/wrong.cairo", "fn main() -> u32 {\n    y\n}\n")
    text = run(t.args.hc, "optimize", wrong, "--no-gas", "-o", t.work / "none", status=1)
    require("refuses it too: error[E0006]" in text and "--frontend" not in text, f"both refuse: {text}")
    program(t.work, "two/Scarb.toml", '[workspace]\nmembers = ["a", "b"]\n')
    for name in "ab":
        program(t.work, f"two/{name}/Scarb.toml", PACKAGE.format(name))
        program(t.work, f"two/{name}/src/lib.cairo", TEN)
    text = run(t.args.hc, "optimize", "two", "--no-gas", *OFFICIAL, "-o", "none", status=1)
    require("two/Scarb.toml has 2 targets" in text and "a.lib.a, b.lib.b" in text, f"two targets: {text}")
    text = run(t.args.hc, "optimize", "two", "--no-gas", "-o", "none", status=3)
    require("Give its directory" in text and "--frontend" not in text, f"two packages: {text}")
    run(t.args.hc, "optimize", "two/a", "--no-gas", *OFFICIAL, "-o", "one")
    (t.work / "bare").mkdir()
    program(t.work, "data.json", "{}")
    program(t.work, "c.contract_class.json", "{}")
    for path, wanted in (("absent.cairo", "opening absent.cairo: No such file"), ("absent", "opening absent: No such file"),
                         ("bare", "bare has no Scarb.toml"), ("data.json", "add --sierra"),
                         ("c.contract_class.json", "hc-oracle class-inputs")):
        for flags in ((), OFFICIAL):
            text = run(t.args.hc, "optimize", path, "--no-gas", *flags, "-o", "none", status=1)
            require(wanted in text and "FE-" not in text, f"{path}: {text}")
    text = run(t.args.hc, "verify", "absent", *rest, status=1)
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
    for args in [["/nonexistent.cairo"], [t.work], [other], [REPO / "README.md"], [class_file, "--no-gas"],
                 [class_file, "--frontend", "native"],
                 [class_file.with_name(class_file.name.replace(".contract_class", ".compiled_contract_class"))]]:
        t.certify(*args, result="error")
    reasons = " ".join(t.certify(CORPUS / "loop_sum/program.sierra.json", result="error")["reasons"])
    require("a Sierra program without its source" in reasons, f"a Sierra file: {reasons}")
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
    more = {"HC_SCARB": "/bin/echo", "HC_CHECK_JOBS": "1"}
    for file, names in ((path, {"HC_HS", "HC_CHECK", "HC_ORACLE"}),
                        (class_file, {"HC_HS", "HC_CHECK", "HC_ORACLE"})):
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


# --- calls of a contract --------------------------------------------------------------------------

CALLS = "contract-class"
WHOLE, SOME = ["contract-class", "contract-entry-points"], ["contract-entry-points"]
# The files that the check of a class reads, in the order of its arguments.
PARTS = ("sierra.json", "casm.json", "cert.json", "costs.json", "class-entries.json")


def contracts(t: Tests, folder: Path) -> None:
    """Calls of a contract: what the report claims, forged answers, and files that do not belong together."""
    def named(name):
        return folder / f"{name}.contract_class.json"

    whole, other = named("hello_starknet__hello_starknet"), named("minimal_contract__minimal_contract")
    report = t.certify(whole, "--require", CALLS, result="certified")
    check, unit = row(report, CALLS), report["units"][0]
    require(check["claims"] == WHOLE and check["reason"] is None, f"a whole class: {check}")
    require(not report["source_covered"], "a class has no source")
    require(all(e["accepted"] is True and e["reason"] is None for e in unit["entry_points"]), "entry points of a whole class")
    (proof,) = [p for p in unit["proved"] if p["checked_by"] == CALLS]
    require(proof["claim"] == CALLS and len(proof["entry_points"]) == len(unit["entry_points"]), f"the claim: {proof}")
    premises = {name for answer in check["receipt"]["entries"] for name in answer["premises"]}
    require(set(proof["premises"]) == premises <= {a["name"] for a in unit["assumptions"]}, "the premises of a call")
    require(any("Whether a call ends or succeeds" in text for text in report["not_covered"]), "the limits of a call")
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
        good = [e for e in unit["entry_points"] if e["accepted"]]
        bad = [e for e in unit["entry_points"] if not e["accepted"]]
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
    t.later(untrusted, t, named("account__account"), [], CALLS, mode, t.fake(t.args.checker, contract_class=mode))
    report = t.certify(named("circuit_contract__circuit_contract"), result="certified")
    check, unit = row(report, CALLS), report["units"][0]
    require(check["status"] == "refused" and not check["claims"] and "HOST-CLASS" in check["reason"], f"a refused class: {check}")
    require(all(e["accepted"] is False and e["reason"] == check["reason"] for e in unit["entry_points"]), "refused as a whole")
    require(any("The rules of a Starknet call" in text for text in report["not_covered"]), "the gap of a refused class")
    # Without an entry point that the model has, nothing is claimed about calls.
    value = json.loads(bridge.read_text())
    value["entry_points_by_type"] |= {"EXTERNAL": [], "CONSTRUCTOR": []}
    report = t.certify(program(t.work, "handler.contract_class.json", json.dumps(value)), result="certified")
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
        t.later(untrusted, t, path, [], CALLS, mode, t.fake(t.args.checker, contract_class=mode))
    for mode in ("crash", "hang", "exit 1", "exit 2", "error Segmentation fault", "error PANIC: rejected: OBL-X: no"):
        limit = ["--timeout", "4"] if mode == "hang" else []
        t.later(silent, t, path, limit, t.tools(HC_CHECK=t.fake(t.args.checker, contract_class=mode)))


def silent(t, path, limit, env) -> None:
    """Without an answer about calls the other claims stay, and no entry point has a verdict."""
    report = t.certify(path, *limit, result="certified", env=env)
    check = row(report, CALLS)
    require(check["status"] == "failed" and check["receipt"] is None, f"{check}")
    require(all(e["accepted"] is None for e in report["units"][0]["entry_points"]), "a verdict without an answer")
    t.certify(path, *limit, "--require", SOME[0], result="error", env=env)


def mixed_calls(t: Tests, path: Path, other: Path) -> None:
    """Files of two classes. `hc` must not take the answer, and the checker must not accept a mixture."""
    folders = []
    for source in (path, other):
        folder = own_folder(t)
        t.certify(source, result="certified", env=t.tools(HC_CHECK=t.fake(t.args.checker, contract_class=f"keep {folder}")))
        require(all((folder / name).is_file() for name in PARTS), f"kept files: {sorted(folder.iterdir())}")
        folders.append(folder)
    mine, foreign = folders
    for names in (*PARTS, ",".join(PARTS)):
        env = t.tools(HC_CHECK=t.fake(t.args.checker, contract_class=f"swap {names} {foreign}"))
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
    for name, bad in (("an unknown table", {**tables, "l1_handler": []}), ("a missing table", {"external": [a, b]}),
                      ("a selector in hex", {**tables, "external": [["0x5", *a[1:]]]}),
                      ("a selector outside the field", {**tables, "external": [[str(2**251 + 17 * 2**192 + 1), *a[1:]]]}),
                      ("a short row", {**tables, "external": [a[:2]]}), ("a long row", {**tables, "external": [[*a, 0]]}),
                      ("a negative offset", {**tables, "external": [[a[0], a[1], -1]]}), ("no table", [])):
        answer = ask(entries=bad)
        require(answer["result"] == "refused" and answer["reason"] and not answer["entries"], f"{name}: {answer}")


def main() -> None:
    if sys.argv[1:2] == ["--stand-in"]:
        sys.exit(stand_in(sys.argv[2], sys.argv[3:]))
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hc", "hs", "checker", "opt"):
        parser.add_argument(name, type=lambda p: str(Path(p).resolve(strict=True)))
    args = parser.parse_args()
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
        official(t)
        official_projects(t)
        optimizing(t)
        lying_official(t)
        lying_projects(t)
        own_library(t)
        file_names(t)
        usage(t, class_file)
        files(t)
        source_adapters(t)
        single_reads(t)
        stored_files(t)
        read_names(t)
        pairing(t)
        both_claims(t)
        odd_inputs(t)
        overrides(t, class_file)
        class_reader(t, class_file)
        contracts(t, class_file.parent)
        no_answers(t, loop)
        mismatches(t, loop)
        forgeries(t, [
            ((field,), ["sierra-casm-complete", "lir-sierra", "sierra-casm-semantic",
                        "source-check-metered"]),
            ((loop,), ["sierra-casm-semantic", "source-names", "source-sierra", "source-casm"]),
            ((CORPUS / "felt_compare/program.cairo",), ["sierra-casm-safe"]),
            ((class_file,), [CALLS]),
            ((field, "--no-gas"), ["sierra-casm-typed", "source-names", "source-prove"]),
            ((add, "--no-gas"), ["source-check-open"]),
            ((closed, "--no-gas"), ["source-check"]),
            ((loop, "--no-gas"), ["sierra-casm-outcomes", "source-sierra"]),
            ((CORPUS / "div_rem/program.cairo", "--no-gas"), ["source-sierra", "source-casm"]),
        ])
        count = t.finish()
        require(not list(work.glob(".hc-*")), "leaked working files")
    print(f"hc certify: ok ({count} forged, failed or refused answers)")


if __name__ == "__main__":
    main()
