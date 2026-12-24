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
PROVED = {"claim", "strength", "checked_by", "proved", "limits", "functions", "headroom", "runs", "theorem",
          "premises"}
PLACE = {"file", "line", "column", "function", "inside"}
CODES = {"certified": 0, "not-certified": 1, "error": 2}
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
    if mode.startswith("error "):
        print(mode.removeprefix("error "), file=sys.stderr)
        return 1
    if mode.startswith("print "):
        print(mode.removeprefix("print "))
        return plan.get("code", 0)
    if mode == "usage":
        # A checker of another version, without the two commands.
        real = subprocess.run([plan["real"]], capture_output=True, text=True)
        print(re.sub(r"hc-check source-(sierra|casm) ", "hc-check ", real.stderr), end="", file=sys.stderr)
        return 2
    if mode == "edit source":
        path = Path(args[1])
        done = subprocess.run([plan["real"], *args]).returncode
        path.write_text(path.read_text() + "\n// changed\n")
        return done
    if mode.startswith("other "):
        args = [args[0], mode.removeprefix("other "), *args[2:]]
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
    elif mode.startswith("other "):
        pass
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
        self.count = 0
        self.jobs: list = []

    def tools(self, **changes) -> dict[str, str]:
        # No test finds the class check of another build by accident.
        base = {k: v for k, v in os.environ.items() if not k.startswith("HC_") or k == "HC_CORELIB"}
        return base | {"HC_HS": self.args.hs, "HC_CHECK": self.args.checker,
                       "HC_ORACLE": self.args.oracle} | changes

    def fake(self, real: str, code: int = 0, **modes) -> str:
        """A program that behaves like `real`, except for the named commands."""
        self.count += 1
        plan = self.work / f"plan{self.count}.json"
        names = {k.replace("_", "-"): v for k, v in modes.items()}
        plan.write_text(json.dumps({"real": real, "modes": names, "code": code}))
        script = self.work / f"fake{self.count}"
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
                for future in as_completed(futures):
                    future.result()
            except BaseException:
                pool.shutdown(cancel_futures=True)
                raise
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
    package = '[package]\nname = "{}"\nversion = "0.1.0"\nedition = "2024_07"\n\n[lib]\nsierra = true\n'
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
    for name in ("source-sierra", "source-casm"):
        require(row(old, name)["status"] == "not available", f"a checker without {name}")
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
    for file, strength in ((path, "exact, stored file, if a run returns"),
                           (program(t.work, "general.cairo", general), "exact, if a run returns")):
        report = t.certify(file, "--require", "source-to-casm-exact", result="certified")
        found = [p["strength"] for p in report["units"][0]["proved"] if p["claim"] == "source-to-casm-exact"]
        require(found == [strength], f"{file}: {found}")
    copy = program(t.work, "comment.cairo", path.read_text() + "// a comment\n")
    report = t.certify(copy, result="certified")
    require("source-to-casm-exact" not in report["claims"], "a changed stored file keeps its proof")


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
        script = t.work / f"class{t.count}.py"
        t.count += 1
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
        usage(t, class_file)
        files(t)
        source_adapters(t)
        stored_files(t)
        overrides(t, class_file)
        class_reader(t, class_file)
        class_adapter(t, class_file)
        no_answers(t, loop)
        mismatches(t, loop)
        forgeries(t, [
            ((field,), ["sierra-casm-complete", "lir-sierra", "sierra-casm-semantic",
                        "source-check-metered"]),
            ((loop,), ["sierra-casm-semantic", "source-sierra", "source-casm"]),
            ((CORPUS / "felt_compare/program.cairo",), ["sierra-casm-safe"]),
            ((field, "--no-gas"), ["sierra-casm-typed", "source-prove"]),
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
