"""Check `hc gas` and `hc gas diff` on saved Starknet Foundry traces, and on damaged ones.

Usage: python3 -I tools/test_gas.py HC_ORACLE HC

The traces come from tools/gen_gas_fixture.py. Every damaged input must give the documented exit
code, and never a report that looks complete.
"""

from __future__ import annotations

import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import ERROR, FINDING, FINE, REPO, UNKNOWN, envelope  # noqa: E402

BASE = REPO / "conformance/gas"
SOURCE = "src/lib.cairo"


def require(condition: bool, message: str) -> None:
    if not condition:
        sys.exit(f"test_gas: {message}")


def unpack(package: Path, saved: dict, root: Path) -> Path:
    """Write a package as Foundry leaves it. The compiler writes canonical paths."""
    shutil.copytree(package, root, ignore=shutil.ignore_patterns("saved.json.gz"))
    root = root.resolve()
    traces = root / "snfoundry_trace"
    traces.mkdir()
    for name, value in saved["traces"].items():
        (traces / name).write_text(json.dumps(value).replace("@ROOT@", str(root)))
    for name, value in saved["classes"].items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(value).replace("@ROOT@", str(root)))
    (traces / "gas-report.txt").write_text(saved["report"])
    return root


class Tests:
    def __init__(self, oracle: str, hc: str, scratch: Path) -> None:
        self.hc, self.scratch = str(Path(hc).resolve()), scratch
        self.oracle = str(Path(oracle).resolve())
        self.saved = json.loads(gzip.decompress((BASE / "saved.json.gz").read_bytes()))
        self.count = 0

    def fresh(self, version: str = "old") -> Path:
        self.count += 1
        return unpack(BASE / version, self.saved[version], self.scratch / f"{version}-{self.count}")

    def start(self, *args: object, oracle: str = "") -> subprocess.CompletedProcess:
        return subprocess.run([self.hc, "gas", *map(str, args)], capture_output=True, text=True,
                              timeout=300, env=dict(os.environ, HC_ORACLE=oracle or self.oracle))

    def run(self, *args: object, code: int, says: str = "", oracle: str = "") -> str:
        done = self.start(*args, oracle=oracle)
        where = f"{' '.join(done.args)}: exit code {done.returncode}\n{done.stdout}{done.stderr}"
        require(done.returncode == code, f"expected {code}. {where}")
        require(says in done.stdout + done.stderr, f"no text {says!r}. {where}")
        require(code != ERROR or not done.stdout, f"an error printed a report. {where}")
        return done.stdout

    def changed_oracle(self, old: str, new: str) -> str:
        """An hc-oracle whose output has another text, but for syntax trees."""
        self.count += 1
        script = self.scratch / f"oracle-{self.count}.py"
        script.write_text(
            "import subprocess, sys\n"
            f"done = subprocess.run([{self.oracle!r}, *sys.argv[1:]]).returncode\n"
            "if '-o' not in sys.argv or 'syntax' in sys.argv:\n    sys.exit(done)\n"
            "path = sys.argv[sys.argv.index('-o') + 1]\n"
            "text = open(path).read()\n"
            f"assert {old!r} in text\n"
            f"open(path, 'w').write(text.replace({old!r}, {new!r}))\n"
            "sys.exit(done)\n")
        wrapper = script.with_suffix("")
        wrapper.write_text(f'#!/bin/sh\nexec {sys.executable} -I {script} "$@"\n')
        wrapper.chmod(0o755)
        return str(wrapper)

    def json(self, *args: object, code: int = FINE) -> dict:
        file = self.scratch / "report.json"
        printed = self.run(*args, "--json", "--report", file, code=code)
        return envelope(printed, "gas-diff" if args[0] == "diff" else "gas", code, file)


def line(root: Path, text: str) -> int:
    rows = (root / SOURCE).read_text().split("\n")
    return next(i for i, row in enumerate(rows, 1) if text in row)


def check_lines(t: Tests) -> None:
    root = t.fresh()
    report = t.json(root)
    require(report["result"] == "complete", "status")
    entries = {row["entry"]: row for row in report["entries"]}
    for name, row in entries.items():
        total = sum(call["total"] for call in row["calls"])
        require(sum(row["gas"].values()) == total, f"{name}: kinds do not add up")
        require(sum(sum(at["gas"].values()) for at in row["lines"]) == total,
                f"{name}: lines do not add up")
        for call in row["calls"]:
            require(sum(call["gas"].values()) == call["total"], f"{name}: a call does not add up")

    def gas(entry: str, text: str) -> dict:
        at = line(root, text)
        rows = [r["gas"] for r in entries[entry]["lines"] if (r["file"], r["line"]) == (SOURCE, at)]
        require(len(rows) == 1, f"{entry}: no gas on {text!r}")
        return rows[0]

    require(gas("Till.pay", "self.total.write(sum)")["storage"] > 0, "a write is storage")
    require(gas("Till.pay", "self.emit(")["events"] > 0, "an event has a price")
    require(gas("Till.hash", "keccak_syscall")["hashes"] > 0, "keccak is a hash")
    require(gas("Till.repeat", "pedersen(out, value)")["hashes"] == 3 * 4250, "three hashes with two steps each")
    require(gas("Till.relay", ".pay(amount)")["calls"] == next(
        call["total"] for call in entries["Till.pay"]["calls"] if "relays" in call["test"]),
        "a call costs what the called contract used")
    # The cheap branch pays for the division that it does not run, and the dear one does not.
    cheap = t.json(root, "--test", "small_fee", "--entry", "Till.fee")["entries"][0]
    dear = t.json(root, "--test", "large_fee", "--entry", "fee")["entries"][0]
    require(cheap["gas"]["not_run"] > 0, "a cheap branch pays for a dear one")
    at = line(root, "whole * 7 / 9 + 1")
    rows = {row["line"]: row["gas"] for row in cheap["lines"]}
    require(rows[at]["not_run"] > 0 and rows[at]["computation"] == 0, "the line did not run")
    require(dear["gas"]["not_run"] < cheap["gas"]["not_run"], "the dear branch ran")
    text = t.run(root, code=FINE, says="least, greatest and mean gas agree with the gas report")
    require("measured: the gas of each line" in text and f"{SOURCE}:{at}" in text, "text")
    # The report names the class that ran, as the reports of hc same and hc bound do.
    require(t.json(root)["classes"] == [{"contract": "Till", "class_hash": None}]
            and "Till: not known without an ABI" in text, "a class without a hash")
    root, other = t.fresh(), t.fresh()
    for path in (one / next(iter(t.saved["old"]["classes"])) for one in (root, other)):
        edit(path, lambda value: value.update(abi=[]))
    made = subprocess.run([t.oracle, "class-hash", str(path)], capture_output=True, text=True, check=True).stdout.strip()
    require(t.json(root)["classes"] == [{"contract": "Till", "class_hash": made}] and len(made) == 66, "class hash")
    t.run(root, code=FINE, says=f"class hashes\n  Till: {made}\n")
    t.run("diff", root, other, code=FINE, says=f"class hash {made} in both versions")
    print("test_gas: lines add up to the totals of Foundry")


def check_functions(t: Tests) -> None:
    """A function has the gas of its lines, and a function that calls others has theirs, too."""
    advice = REPO / "conformance/advice"
    saved = json.loads(gzip.decompress((advice / "saved.json.gz").read_bytes()))
    root = unpack(advice, saved, t.scratch / "functions")
    entries = {row["entry"]: row for row in t.json(root)["entries"]}
    for name, row in entries.items():
        ran = {(at["file"], at["line"]): sum(at["gas"].values()) - at["gas"]["not_run"] for at in row["lines"]}
        require(sum(one["own"] for one in row["functions"]) <= sum(ran.values()), f"{name}: too much gas")
        require(all(0 <= one["own"] <= one["inclusive"] for one in row["functions"]), f"{name}: {row['functions']}")
        order = [one["inclusive"] for one in row["functions"]]
        require(order == sorted(order, reverse=True), f"{name}: the dearest is not first")
    row = entries["Shop.good_call"]
    outer, rate = row["functions"]
    require((outer["function"], rate["function"]) == ("good_call", "rate"), f"good_call: {row['functions']}")
    read = line(root, "self.fee.read() + 1")
    gas = sum(sum(at["gas"].values()) - at["gas"]["not_run"] for at in row["lines"] if at["line"] == read)
    require(rate["own"] == rate["inclusive"] == gas > 0, f"rate: {rate} and {gas}")
    require(outer["own"] + rate["own"] == outer["inclusive"], f"good_call: {row['functions']}")
    text = t.run(root, "--entry", "good_call", code=FINE, says="with calls  function")
    require(f"rate  {SOURCE}:{line(root, 'fn rate(')}" in text, text)
    # An entry point that calls no function of the project has only its lines.
    require("with calls  function" not in t.run(root, "--entry", "good_read", code=FINE), "one function is no list")
    print("test_gas: the gas of each function is that of its lines and of what it calls")


def edit(path: Path, change) -> None:
    value = json.loads(path.read_text())
    change(value)
    path.write_text(json.dumps(value))


def problem(t: Tests, command: str, *args: object, **env: str) -> dict:
    """An error in its form for programs."""
    done = subprocess.run([t.hc, command, *map(str, args), "--json"], capture_output=True, text=True,
                          env=dict(os.environ, HC_ORACLE=t.oracle, **env))
    error = json.loads(done.stdout)
    require(done.returncode == error["exit_code"] == ERROR and error["result"] == "error", f"{command}: {done}")
    return error


def check_damage(t: Tests) -> None:
    trace = "snfoundry_trace/till_integrationtest_calls_repeats.json"
    report = "snfoundry_trace/gas-report.txt"
    klass = next(iter(t.saved["old"]["classes"]))

    def entry(value: dict) -> dict:
        """The last call of the test, which is `repeat`."""
        return value["nested_calls"][-1]["EntryPointCall"]

    def steps(value: dict) -> list:
        return entry(value)["cairo_execution_info"]["casm_level_info"]["vm_trace"]

    root = t.fresh()
    text = (root / report).read_text()
    row = next(r for r in text.split("\n") if r.lstrip("| ").startswith("repeat "))
    number = row.split("|")[2].strip()
    (root / report).write_text(text.replace(number, str(int(number) + 1)))
    t.run(root, code=ERROR, says="the totals differ from the gas report")

    def gas(value: dict) -> None:
        entry(value)["used_execution_resources"]["gas_consumed"] += 100

    root = t.fresh()
    edit(root / trace, gas)
    t.run(root, code=ERROR, says="the totals differ from the gas report")
    # The totals agree, and the way through the program does not.
    for change, says in [
        (lambda v: steps(v).clear(), "the trace does not follow the class"),
        (lambda v: steps(v).append(dict(steps(v)[0])), "the trace goes on"),
        (lambda v: entry(v)["entry_point"].update(entry_point_selector="0x5"), "no entry point"),
    ]:
        root = t.fresh()
        edit(root / trace, change)
        t.run(root, code=ERROR, says=says)

    def other_call(value: dict) -> None:
        counter = entry(value)["used_execution_resources"]["syscall_counter"]
        counter["Unheard"] = {"call_count": 1, "linear_factor": 0}

    root = t.fresh()
    edit(root / trace, other_call)
    t.run(root, code=UNKNOWN, says="system call Unheard has no price")
    root = t.fresh()
    (root / report).unlink()
    for command in ("gas", "advise"):
        error = problem(t, command, root)
        require(error["code"] == "missing-traces" and "gas-report.txt is missing" in error["reason"]
                and f"`hc gas {root} --run`" in error["next"], f"a package without a saved run: {error}")
    (root / "Scarb.toml").rename(root / "Other.toml")
    error = problem(t, "gas", root)
    require(error["code"] == "usage" and "no Scarb.toml" in error["reason"] and error["next"], f"no package: {error}")
    error = problem(t, "advise", t.scratch / "nowhere")
    require(error["code"] == "usage" and "nowhere" in error["reason"] and error["next"], f"no directory: {error}")
    # The short form for a reader with little room, with all details in a file.
    root, full = t.fresh(), t.scratch / "full.json"
    short = t.run(root, "--lines", "0", "--report", full, code=FINE)
    data = full.read_text()
    require(len(short) * 4 < len(data) and all(row["entry"] in short for row in json.loads(data)["entries"]),
            f"no short form: {len(short)} and {len(data)} bytes")
    root = t.fresh()
    (root / klass).unlink()
    t.run(root, code=UNKNOWN, says="cannot read class")
    t.run(root, "--allow-unknown", code=FINE, says="cannot read class")
    root = t.fresh()
    edit(root / klass, lambda v: v.pop("sierra_program_debug_info"))
    t.run(root, code=UNKNOWN, says="unstable-add-statements-code-locations-debug-info = true")
    root = t.fresh()
    (root / trace).unlink()
    require(t.json(root, code=UNKNOWN)["untraced"][0]["test"].endswith("repeats"), "untraced")

    # An operation that this version does not know.
    t.run(t.fresh(), code=UNKNOWN, says="operation unheard_syscall is not known",
          oracle=t.changed_oracle("storage_read_syscall", "unheard_syscall"))
    # A dictionary gives gas back for repeated keys. A wrong amount does not go unseen.
    t.run(t.fresh(), code=ERROR, says="Till.count, call 1: the lines add up to",
          oracle=t.changed_oracle('"refunds":[[', '"refunds":[],"other":[['))
    for args in (["--lines", "x"], ["--unheard"], [t.scratch / "nowhere"], ["diff", "."]):
        t.run(*args, code=ERROR)
    for args, page in (["diff", "."], "gas diff"), (["--unheard"], "gas"):
        error = problem(t, "gas", *args)
        require(error["code"] == "usage" and f"`hc {page} --help`" in error["next"], f"the wrong page: {error}")
    t.run("--help", code=FINE, says="--run")
    # With --run, a project that does not build gives the error of the compiler. The report of the last
    # run stays.
    root = t.fresh()
    saved = {path: path.read_bytes() for path in (root / "snfoundry_trace").iterdir()}
    forge = t.scratch / "snforge"
    forge.write_text("#!/bin/sh\necho 'error[E1001]: Missing token.'\necho ' --> src/lib.cairo:9:1'\n"
                     "echo '[ERROR] Failed to build test artifacts'\nexit 2\n")
    forge.chmod(0o755)
    for command in ("gas", "advise"):
        done = subprocess.run([t.hc, command, str(root), "--run", "--json"], capture_output=True, text=True,
                              env=dict(os.environ, HC_ORACLE=t.oracle, SNFORGE=str(forge)))
        error = json.loads(done.stdout)
        require(done.returncode == error["exit_code"] == ERROR and error["code"] == "build-failed"
                and "E1001" in error["reason"] and "src/lib.cairo:9:1" in error["reason"], f"{command}: {done}")
    # The build is fine, and Foundry cannot run. It says why on the error output.
    old = "[ERROR] No matching class found for version 1.10.0"
    for text, stderr, says, step in [
        ("[ERROR] Command universal-sierra-compiler failed", old, old, "UNIVERSAL_SIERRA_COMPILER"),
        ("Compiling till", "thread main panicked", "thread main panicked", "correct this"),
        ("[PASS] a::b (l1_gas: ~0)", "", "stopped before all tests ran", "snforge test"),
    ]:
        forge.write_text(f"#!/bin/sh\necho '{text}'\necho '{stderr}' >&2\nexit 2\n")
        for command in ("gas", "advise"):
            error = problem(t, command, root, "--run", SNFORGE=str(forge))
            require(error["code"] == "foundry-failed" and says in error["reason"] and step in error["next"],
                    f"{command}: {error}")
    require({path: path.read_bytes() for path in saved} == saved, "a failed run changed the saved one")
    print("test_gas: damaged input is unknown or an error")


def check_filters(t: Tests) -> None:
    """A gate that checks nothing must not pass."""
    old, new = t.fresh(), t.fresh("new")
    for args in ([old], ["diff", old, new, "--max-increase", "1%"]):
        for entry in ("Till.pya", "pya", "Tills.pay"):
            t.run(*args, "--entry", entry, "--allow-unknown", code=ERROR, says=f"`{entry}`")
            t.run(*args, "--entry", entry, code=ERROR, says="code: unknown-entry-point")
        t.run(*args, "--entry", "pay", "--entry", "pya", code=ERROR, says="`pya`")
        t.run(*args, "--test", "no_such_test", code=ERROR, says="no test has a name with `no_such_test` in it")
        t.run(*args, "--test", "no_such_test", code=ERROR, says="code: unknown-test")
    two = t.json(old, "--entry", "pay", "--entry", "Till.fee")["entries"]
    require([row["entry"] for row in two] == ["Till.fee", "Till.pay"], "two entry points")

    # An entry point of one version only. A test that calls it by another name stands for a rename.
    def renamed(root: Path) -> Path:
        report = root / "snfoundry_trace/gas-report.txt"
        report.write_text(report.read_text().replace("| repeat ", "| again  "))
        trace = root / "snfoundry_trace/till_integrationtest_calls_repeats.json"
        edit(trace, lambda v: v["nested_calls"][-1]["EntryPointCall"]["entry_point"].update(
            function_name="again"))
        return root

    t.run("diff", old, renamed(t.fresh("new")), "--entry", "repeat", "--allow-unknown", code=ERROR,
          says="the new version has no call of the entry point `repeat`")
    only = t.json("diff", renamed(t.fresh()), new, "--entry", "repeat", code=UNKNOWN)
    require(any("nothing was compared" in text for text in only["warnings"]), "the reason")
    print("test_gas: a name that no call has is an error")


def later(path: Path, seconds: int = 100) -> None:
    """A change of the file at this time from now."""
    then = time.time() + seconds
    os.utime(path, (then, then))


def check_fuzz(t: Tests) -> None:
    """Foundry never saves a trace of a fuzz test. Nobody can close this gap, so a gate must still work."""
    line = ("[PASS] till_tests::any_{} (runs: 4, (l1_gas: {{max: ~0, min: ~0, mean: ~0, std deviation: ~0}}, "
            "l2_gas: {{max: ~839320, min: ~833500, mean: ~836410, std deviation: ~2910}}))\n")

    def fuzzed(version: str, *numbers: int) -> Path:
        root = t.fresh(version)
        report = root / "snfoundry_trace/gas-report.txt"
        report.write_text("".join(line.format(n) for n in numbers) + report.read_text())
        return root

    old, new, summary = fuzzed("old", 1), fuzzed("new", 1, 2), t.scratch / "fuzz.md"
    plain = t.json(t.fresh())
    report = t.json(old)
    require(report["result"] == "complete" and report["fuzz_tests"] == ["till_tests::any_1"]
            and not report["untraced"], f"a package with a fuzz test is {report['result']}")
    require(report["entries"] == plain["entries"] and plain["fuzz_tests"] == [], "a fuzz test changed other numbers")
    says = "not measured: 1 fuzz test. Foundry saves no trace of a test with many inputs"
    t.run(old, "--markdown", summary, code=FINE, says=says)
    require(says in summary.read_text(), f"no word about the fuzz test:\n{summary.read_text()}")
    names = ["till_tests::any_1", "till_tests::any_2"]
    report = t.json("diff", old, new)
    require(report["result"] == "complete" and report["fuzz_tests"] == names, f"hc gas diff: {report['result']}")
    # The limits still count.
    report = t.json("diff", old, new, "--max-increase", "0", code=FINDING)
    require(report["calls_over_limit"] > 0, "no call over the limit")
    # Fuzz tests alone measure nothing, and another test without a trace is still a gap.
    report = t.json(old, "--test", "any_1", code=UNKNOWN)
    require([row["test"] for row in report["untraced"]] == names[:1] and not report["fuzz_tests"], f"alone: {report}")
    trace = next(path for path in (old / "snfoundry_trace").iterdir() if "repeats" in path.name)
    trace.unlink()
    require(len(t.json(old, code=UNKNOWN)["untraced"]) == 1, "a lost trace")
    print("test_gas: fuzz tests are listed, and do not make a gate useless")


def check_saved(t: Tests) -> None:
    """The old version can be a report that a job on the main branch saved. Nobody has to run its tests again."""
    old, new, base = t.fresh(), t.fresh("new"), t.scratch / "base.json"
    t.run(old, "--report", base, code=FINE)
    limits = "--max-increase", "0", "--max-increase", "pay=1000%"
    for options in ((), limits, ("--entry", "pay", *limits[:2]), ("--test", "relays")):
        code = FINDING if "--max-increase" in options else FINE
        full = t.json("diff", old, new, *options, code=code)
        short = t.json("diff", base, new, *options, code=code)
        require(short["saved_report"] and not full["saved_report"] and not short["classes"], "which kind of report")
        for row in full["entries"]:
            row["causes"] = []
        same = "entries", "new_calls", "removed_calls", "calls_over_limit", "warnings", "result", "profiles", "prices"
        for key in same:
            require(full[key] == short[key], f"{options}: {key} is {short[key]}, not {full[key]}")
        require(bool(short["entries"]) and ("to see the causes" in (short["next"] or "")) == (code == FINDING),
                f"next: {short['next']}")
    summary = t.scratch / "saved.md"
    says = "the old totals come from a saved report"
    text = t.run("diff", base, new, "--markdown", summary, code=FINE, says=says)
    require("causes, added up" not in text and says in summary.read_text(), f"no word about causes: {text}")
    require("Largest change" in summary.read_text() and "Largest cause" not in summary.read_text(), "an empty column")

    def damaged(change) -> Path:
        value = json.loads(base.read_text())
        change(value)
        path = t.scratch / "damaged.json"
        path.write_text(json.dumps(value))
        return path

    def call(value: dict) -> dict:
        return value["entries"][0]["calls"][0]

    # A gate must not take a damaged report for a cheap version.
    for change in (lambda v: call(v).pop("total"), lambda v: call(v).update(total="5"), lambda v: v.pop("entries"),
                   lambda v: call(v).update(total=-1), lambda v: v["entries"][0]["calls"].append(call(v)),
                   lambda v: call(v).pop("test"), lambda v: v.pop("prices")):
        t.run("diff", damaged(change), new, "--allow-unknown", code=ERROR, says="is damaged")
    for text in ("", "[]", t.run("diff", old, new, "--json", code=FINE)):
        (t.scratch / "other.json").write_text(text)
        t.run("diff", t.scratch / "other.json", new, code=ERROR, says="is no report of `hc gas`")
    # Other prices would look like a change of the program.
    prices = damaged(lambda v: v["prices"].update(starknet="0.1.0"))
    t.run("diff", prices, new, code=UNKNOWN, says="has prices of Starknet 0.1.0")
    # What was unknown or failed in the old version stays so.
    row = {"test": "till_tests::other", "reason": "Foundry saved no trace"}
    report = t.json("diff", damaged(lambda v: v["untraced"].append(row)), new, code=UNKNOWN)
    require(report["untraced"] == [row], f"the gap of the saved report: {report['untraced']}")
    failed = damaged(lambda v: v["failed_tests"].append({"test": "till_tests::other"}))
    report = t.json("diff", failed, new, code=UNKNOWN)
    require(report["failed_tests"] == [{"test": "till_tests::other", "version": "old"}], "a test that failed before")
    before = base.read_bytes()
    t.run("diff", base, new, "--report", base, code=ERROR, says="overlapping input or output")
    require(base.read_bytes() == before, "the saved report was replaced")
    t.run("diff", base, new, "--entry", "nothing", code=ERROR, says="no saved call has the entry point")
    print("test_gas: a saved report can stand for the old version")


def check_directory(t: Tests) -> None:
    """A file in place of the project is a wrong argument."""
    root = t.fresh()
    for args in ([root / SOURCE], ["diff", root, root / SOURCE]):
        t.run(*args, code=ERROR, says="is not a directory")
        t.run(*args, code=ERROR, says="code: usage")


def check_stale(t: Tests) -> None:
    """Traces say nothing about a source that changed after the tests."""
    says = "changed after the tests ran"
    for name in (SOURCE, "tests/calls.cairo", "Scarb.toml"):
        root = t.fresh()
        if name.startswith("tests"):
            shutil.copytree(BASE / "old/tests", root / "tests", dirs_exist_ok=True)
        later(root / name)
        for args in ([root], [root, "--allow-unknown"],
                     ["diff", t.fresh(), root, "--allow-unknown", "--max-increase", "1%"]):
            t.run(*args, code=ERROR, says=says)
        t.run(root, code=ERROR, says=name)
        t.run(root, code=ERROR, says="code: stale-traces")
        files = t.scratch / "stale.json", t.scratch / "stale.md"
        done = t.start(root, "--json", "--report", files[0], "--markdown", files[1])
        error = json.loads(done.stdout)
        require(done.returncode == ERROR and error["format"] == "hc-error/v1"
                and error["code"] == "stale-traces" and "--run" in error["next"], f"{done}")
        require(json.loads(files[0].read_text()) == error, "the report file does not have the error")
        require("no report" in files[1].read_text() and says in files[1].read_text(),
                f"the summary does not have the error: {files[1].read_text()}")
    # Another package below this one, and files of the build, play no part.
    root = t.fresh()
    for name in ("other/Scarb.toml", "other/src/lib.cairo", "target/dev/x.cairo"):
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text("mod a;")
        later(root / name)
    t.run(root, code=FINE)
    print("test_gas: traces of another source are refused")


def check_path_packages(t: Tests) -> None:
    """A package with only constants or types has no line in a trace. Its source still counts."""
    root = t.fresh()
    near = root.parent / f"{root.name}-packages"

    def package(name: str, more: str = "") -> Path:
        source = near / name / "src/lib.cairo"
        source.parent.mkdir(parents=True)
        source.write_text("pub const FEE: felt252 = 3;\n")
        (near / name / "Scarb.toml").write_text(f'[package]\nname = "{name}"\nversion = "0.1.0"\n{more}')
        return source

    sources = {
        "fees": package("fees", "[dependencies.deep]\npath = '../deep'\n[dev-dependencies]\napart = { path = '../apart' }\n"),
        "deep": package("deep"), "tools": package("tools"), "shared": package("shared"),
    }
    apart = [package("apart"), package("unused")]
    # The tested package is in a workspace, and takes one package from there.
    outer = root.parent / "Scarb.toml"
    outer.write_text(f"[workspace]\nmembers = ['{root.name}']\n[workspace.dependencies]\n"
                     f"shared.path = '{near.name}/shared'\nunused.path = '{near.name}/unused'\n")
    manifest = root / "Scarb.toml"
    text = manifest.read_text()
    text = text.replace("[dependencies]\n", f"[dependencies]\nfees = {{ path = '../{near.name}/fees' }}\nshared.workspace = true\n")
    text = text.replace("[dev-dependencies]\n", f'[dev-dependencies]\ntools = {{ path = "../{near.name}/tools" }}\n')
    manifest.write_text(text)
    for path in [manifest, outer, *near.rglob("*.*")]:
        later(path, -100)
    t.run(root, code=FINE)
    # The build of this package reads neither of them.
    for path in apart:
        later(path)
    t.run(root, code=FINE)
    for name, path in {**sources, "the workspace": outer}.items():
        later(path)
        for args in ([root], ["diff", t.fresh(), root, "--max-increase", "1%"]):
            t.run(*args, "--allow-unknown", code=ERROR, says="code: stale-traces")
        t.run(root, code=ERROR, says="src/lib.cairo" if name in sources else "../Scarb.toml")
        later(path, -100)
    t.run(root, code=FINE)
    shutil.rmtree(near / "deep")
    t.run(root, code=ERROR, says="which is not there")
    outer.unlink()
    print("test_gas: an edit in a package without a line in the traces is seen")


def check_run(t: Tests) -> None:
    """`--run` with a program that does what Foundry does, without a compiler."""
    root = t.fresh()
    saved = t.scratch / "saved-run"
    shutil.move(root / "snfoundry_trace", saved)
    fake = t.scratch / "snforge"
    fake.write_text(f"""#!/bin/sh
echo "$@" > {t.scratch}/arguments
cp -R {saved} snfoundry_trace
test -z "$EDIT" || {{ sleep 1; echo "// more" >> "$EDIT"; }}
cat {saved}/gas-report.txt
""")
    fake.chmod(0o755)

    def run(*args: object, code: int, says: str = "", edit: str = "") -> str:
        shutil.rmtree(root / "snfoundry_trace", ignore_errors=True)
        os.environ.update(SNFORGE=str(fake), EDIT=edit)
        try:
            return t.run(root, "--run", *args, code=code, says=says)
        finally:
            del os.environ["SNFORGE"], os.environ["EDIT"]

    run(code=FINE)
    arguments = (t.scratch / "arguments").read_text().split()
    require("--save-trace-data" in arguments and "--release" not in arguments, str(arguments))
    # The digests decide, so a new checkout or a restored cache is no change.
    later(root / SOURCE)
    t.run(root, code=FINE)
    text = (root / SOURCE).read_text()
    (root / SOURCE).write_text(text + "// a comment\n")
    os.utime(root / SOURCE, (1, 1))
    t.run(root, code=ERROR, says="changed after the tests ran")
    (root / SOURCE).write_text(text)
    t.run(root, code=FINE)
    # Without --run, the digests of an earlier run do not count.
    report = root / "snfoundry_trace/gas-report.txt"
    report.write_text(report.read_text() + "\n")
    later(root / SOURCE)
    t.run(root, code=ERROR, says="changed after the tests ran")
    # A clock that is ahead is no change during the run.
    later(root / SOURCE)
    run("--release", code=FINE)
    require("--release" in (t.scratch / "arguments").read_text().split(), "the release profile")
    t.run(root, "--release", code=ERROR, says="--run")
    run(code=ERROR, says="changed while the tests ran", edit=SOURCE)
    print("test_gas: --run knows which source it ran")


def check_class(t: Tests) -> None:
    """`--replace` runs the tests with another class. Foundry and Scarb are programs that write saved files."""
    old, new = t.saved["old"], t.saved["new"]
    (name, made), = old["classes"].items()
    (_, other), = new["classes"].items()
    # `class-repack` writes no names, and the places are gone, too.
    other = dict(other, sierra_program_debug_info=None)
    replacement = t.scratch / "other.contract_class.json"
    replacement.write_text(json.dumps(other))
    scarb, snforge = t.scratch / "scarb.py", t.scratch / "snforge.py"
    scarb.write_text(f"""#!{sys.executable} -I
import os, sys
from pathlib import Path
if sys.argv[1:] != ["build", "--test"]:
    sys.exit("arguments")
path = Path({name!r})
path.parent.mkdir(parents=True, exist_ok=True)
path.write_text(Path(os.environ["MADE"]).read_text().replace("@ROOT@", os.getcwd()))
""")
    snforge.write_text(f"""#!{sys.executable} -I
import json, os, subprocess
from pathlib import Path
for _ in range(2):
    subprocess.run([os.environ["SCARB"], "build", "--test"], check=True)
saved = json.loads(Path(os.environ["SAVED"]).read_text())
traces = Path("snfoundry_trace")
traces.mkdir()
for name, value in saved["traces"].items():
    (traces / name).write_text(json.dumps(value).replace("@ROOT@", os.getcwd()))
if os.environ.get("KEEP"):
    Path({name!r}).write_text(Path(os.environ["MADE"]).read_text())
print(saved["report"])
""")
    for path, value in (("new.json", new), ("old.json", old), ("made.json", made), ("other-scarb.json", new["classes"][name])):
        (t.scratch / path).write_text(json.dumps(value))
    for path in (scarb, snforge):
        path.chmod(0o755)
    root = t.fresh()
    before = {path: path.read_bytes() for path in root.rglob("*") if path.is_file()}

    def run(*args: object, code: int, says: str = "", scarb_made: str = "made.json", keep: str = "",
            saved: str = "new.json") -> str:
        env = {"SNFORGE": str(snforge), "SCARB": str(scarb), "MADE": str(t.scratch / scarb_made), "KEEP": keep,
               "SAVED": str(t.scratch / saved)}
        os.environ.update(env)
        try:
            return t.run("diff", root, *args, code=code, says=says)
        finally:
            for key in env:
                del os.environ[key]

    option = "--replace", f"Till={replacement}"
    text = run(*option, code=FINE, says="ran again with the class of --replace")
    require(f"Till: {replacement}" in text and "causes" not in text.replace("no causes are known", ""), text)
    report = json.loads(run(*option, "--json", code=FINE))
    require([one["contract"] for one in report["replaced"]] == ["Till"], f"replaced: {report['replaced']}")
    both = t.json("diff", root, t.fresh("new"))
    totals = [[(row["entry"], [(call["old"], call["new"], call["failed"]) for call in row["calls"]])
               for row in one["entries"]] for one in (report, both)]
    require(totals[0] == totals[1], f"other totals than with two packages: {totals}")
    require(not any(row["causes"] for row in report["entries"]), "a class has no edit")
    run(*option, "--max-increase", "0", code=FINDING, says="OVER THE LIMIT")
    run("--replace", f"Safe={replacement}", code=ERROR, says="no measured call runs a contract with the name Safe",
        saved="old.json")
    run("--replace", "Till", code=ERROR, says="CONTRACT=FILE")
    run("--replace", f"Till={t.scratch / 'gone.json'}", code=ERROR, says="scarb build")
    run(*option, t.fresh("new"), code=ERROR, says="cannot be used with")
    # The change must come from the class alone, and the class must really have run.
    run(*option, code=ERROR, says="the wrong class for the contract Till", keep="yes", saved="old.json")
    after = {path: path.read_bytes() for path in root.rglob("*") if path.is_file()}
    require(before == after, "the package changed")
    # Both classes have a hash only with an ABI.
    hashed = root / name
    hashed.write_text(json.dumps(dict(json.loads(hashed.read_text()), abi=[])))
    changed = json.loads(json.dumps(new["classes"][name]))
    (t.scratch / "other-scarb.json").write_text(json.dumps(dict(changed, abi=[])))
    run(*option, code=ERROR, says="Scarb made another class of Till this time", scarb_made="other-scarb.json")
    print("test_gas: --replace runs the tests with another class, and the package stays as it is")


def check_no_code(t: Tests) -> None:
    """A test may call an entry point that does not exist. Foundry reports 0 gas for it."""
    name = "0xcb72bbeb5c48380b31d0a74b0122e768f6fec5b74b992583dcaa9e4f7f07e2"

    def missing(root: Path, gas: int = 0) -> Path:
        def change(value: dict) -> None:
            call = json.loads(json.dumps(value["nested_calls"][-1]))["EntryPointCall"]
            call["entry_point"].update(entry_point_selector=name, function_name=None,
                                       events_summary=[], calldata_len=0)
            call["used_execution_resources"].update(gas_consumed=gas, syscall_counter={})
            call.update(nested_calls=[], cairo_execution_info=None)
            value["nested_calls"].append({"EntryPointCall": call})

        edit(root / "snfoundry_trace/till_integrationtest_calls_repeats.json", change)
        report = root / "snfoundry_trace/gas-report.txt"
        rows = report.read_text().split("\n")
        at = next(i for i, row in enumerate(rows) if row.startswith("| repeat "))
        rows.insert(at + 1, f"| {name} | {gas} | {gas} | {gas} | 0 | 1 |")
        report.write_text("\n".join(rows))
        return root

    root = missing(t.fresh())
    found = t.json(root)
    row = next(row for row in found["entries"] if row["entry"] == f"Till.{name}")
    require(row["calls"][0]["total"] == 0 and row["calls"][0]["ran"] is False, str(row))
    require(row["calls"][0]["unknown"] is None, "nothing is unknown")
    t.run(root, code=FINE, says="1 call ran no code and cost no gas")
    t.run("diff", root, missing(t.fresh("new")), "--max-increase", "1000%", code=FINE)
    # A call that used gas and has no source stays unknown.
    t.run(missing(t.fresh(), 100), code=UNKNOWN, says="Foundry has no source for this class")
    print("test_gas: a call that runs no code costs nothing")


def check_names(t: Tests) -> None:
    """A cause by name needs a name that means the edited declaration.

    The traces of `repeat` differ, because the new version has more rounds. The texts here say that
    something else was edited. Every line keeps its number.
    """
    loop, hashing = "for _ in 0..super::ROUNDS {", "out = core::pedersen::pedersen(out, value);"

    def cause(at: str, *changes: tuple[str, str, str]) -> dict:
        roots = [t.fresh(), t.fresh("new")]
        for side, root in enumerate(roots):
            text = (root / SOURCE).read_text().replace("ROUNDS: u32 = 5", "ROUNDS: u32 = 3")
            for change in changes:
                require(change[0] in text, f"no text {change[0]!r}")
                text = text.replace(change[0], change[1 + side], 1)
            (root / SOURCE).write_text(text)
            later(root / SOURCE, -100)
        entry = t.json("diff", *roots, "--entry", "repeat")["entries"][0]
        rows = [row for row in entry["causes"] if row["line"] and at in row["line"]["text"]]
        require(len(rows) >= 1, f"{at}: {entry}")
        return rows[0]

    def named(row: dict, name: str, uses: str | None, line: str) -> None:
        require(row["basis"].startswith("estimated by name"), f"{name}: {row}")
        require((row["name"], row["uses"]) == (name, uses), f"{name}: {row}")
        require(line in row["edit"]["new"]["text"], f"{name}: {row}")

    top = "//! Test data of `hc gas`."
    # A parameter with the name of an edited field is no use of the field.
    row = cause(hashing, (top, "struct Other { value: u8 }  //", "struct Other { value: u16 } //"))
    require(row["basis"] == "unknown" and row["name"] is None, f"a parameter: {row}")
    # Two modules have a type of the same name, and the line means the other one.
    for uses, known in (("b::Size", False), ("a::Size", True)):
        row = cause(uses, (top, "mod a { struct Size { x: u8 } } mod b { struct Size { x: u8 } } //",
                           "mod a { struct Size { x: u9 } } mod b { struct Size { x: u8 } } //"),
                    (loop, *[f"for _ in 0..{uses}::make() {{"] * 2))
        require(row["known"] is known, f"{uses}: {row}")
    # A new field makes every use of the struct dearer, also of its other fields.
    storage = ("        total: u128,\n    }", "        total: u128, limit: u32,\n    }",
               "        total: u128, limit: u32,\n        more: u8, }")
    row = cause("self.limit", storage, (loop, *["for _ in 0..self.limit.read() {"] * 2))
    named(row, "Storage", "limit", "more: u8")
    # The report names the declaration that was edited, and not the last one on the way to it.
    first = (BASE / "old" / SOURCE).read_text().split("\n", 2)
    require(first[1] == "", "the second line is empty")
    row = cause("till.part", ("\n".join(first[:2]), "struct In { x: u8 }\nstruct Out { part: In }",
                              "struct In { x: u9 }\nstruct Out { part: In }"),
                (loop, *["for _ in 0..till.part {"] * 2))
    named(row, "In", "part", "x: u9")
    print("test_gas: a cause by name means the declaration")


def check_gate(t: Tests) -> None:
    """Limits of single entry points, and the files for a pull request."""
    old, new = t.fresh(), t.fresh("new")

    def over(*limits: str, code: int = FINDING) -> list[str]:
        """The entry points above their limit."""
        options = [part for limit in limits for part in ("--max-increase", limit)]
        report = json.loads(t.run("diff", old, new, *options, "--json", code=code))
        return [row["entry"] for row in report["entries"] if any(c["over_limit"] for c in row["calls"])]

    every = over("0")
    require(len(every) > 2 and "Till.pay" in every and "Till.relay" in every, f"over 0: {every}")
    # One entry point with a limit of its own. All others keep the common one.
    require(over("0", "Till.pay=1000%") == [name for name in every if name != "Till.pay"], "one limit")
    require(over("pay=0") == ["Till.pay"], "only one entry point has a limit")
    require(over("1000%", "pay=0") == ["Till.pay"], "a limit with a name comes first")
    require(over("pay=1000%", code=FINE) == [], "a high limit")
    # No call of these tests ends with a panic, so this limit changes nothing.
    require(over("0", "panics=1000%") == every, "a limit for calls that end with a panic")
    t.run("diff", old, new, "--max-increase", "nothing=1%", code=ERROR, says="code: unknown-entry-point")
    for limits in (["0", "1%"], ["pay=0", "Till.pay=1%"], ["panics=0", "panics=1%"], ["nothing=1%"], ["pay="], ["=1%"], ["pay"]):
        options = [part for limit in limits for part in ("--max-increase", limit)]
        t.run("diff", old, new, *options, code=ERROR)

    report, summary = t.scratch / "gas.json", t.scratch / "gas.md"
    files = "--report", str(report), "--markdown", str(summary)
    text = t.run("diff", old, new, "--max-increase", "0", "--max-increase", "pay=1000%", *files, code=FINDING)
    plain = t.run("diff", old, new, "--max-increase", "0", "--max-increase", "pay=1000%", "--json", code=FINDING)
    require(json.loads(report.read_text()) == json.loads(plain), "the report file is another report")
    rows = [line for line in summary.read_text().split("\n") if line.startswith("| `")]
    require("over the limit" in summary.read_text().split("\n")[0], "the first line says the result")
    require("**over**" in rows[0] and rows[-1].startswith("| `Till.pay` |") and "| 1000% |" in rows[-1],
            f"the rows over the limit come first: {rows}")
    require("measured: on the edited lines" in rows[-1], f"no cause: {rows[-1]}")
    # Calls with the same gas are one row.
    pay = text.split("\nTill.pay ")[1].split("causes, added up")[0]
    require("3 of 3 calls changed" in pay and pay.count(" -> ") == 1 and "and 2 equal calls" in pay,
            f"equal calls are not one row: {pay}")

    same = t.run("diff", old, t.fresh(), "--max-increase", "0", *files, code=FINE)
    require("no change in" in same and "### Gas: no change, no call over a limit" in summary.read_text()
            and "| Entry" not in summary.read_text(), f"summary without a change: {summary.read_text()}")
    t.run(old, *files, code=FINE)
    require(json.loads(report.read_text())["format"] == "hc-gas/v1"
            and "| `Till.pay` |" in summary.read_text(), "the files of a single report")
    # After an error the files have the error, and not the result of an earlier run.
    t.run(t.scratch / "missing", *files, code=ERROR)
    require(json.loads(report.read_text())["result"] == "error"
            and summary.read_text().startswith("### hc gas: no report"), "files of an earlier run")
    t.run(old, "--report", str(t.scratch / "no/directory"), code=ERROR, says="writing")
    # Neither file replaces a source of one of the packages.
    for option in ("--report", "--markdown"):
        for args in ((old,), ("diff", t.fresh(), old)):
            source = (old / SOURCE).read_bytes()
            t.run(*args, option, str(old / SOURCE), code=ERROR, says="would replace a project input")
            require((old / SOURCE).read_bytes() == source, f"{option} changed a source")
    print("test_gas: limits of single entry points, and files for a pull request")


def check_diff(t: Tests) -> None:
    old, new = t.fresh(), t.fresh("new")
    report = t.json("diff", old, new)
    require(report["result"] == "complete", "status")
    entries = {row["entry"].removeprefix("Till."): row for row in report["entries"]}
    for name, row in entries.items():
        change = sum(call["change"] for call in row["calls"])
        require(sum(cause["change"] for cause in row["causes"]) == change,
                f"{name}: the causes do not add up")

    def first(entry: str) -> tuple[str, str]:
        cause = entries[entry]["causes"][0]
        sides = cause["edit"] or {}
        return cause["basis"].split(":")[0], (sides.get("new") or cause["line"])["text"]

    require(first("pay") == ("measured", "assert(self.total.read() >= amount, 'wrong total');"),
            f"pay: {first('pay')}")
    require(first("repeat") == ("estimated by name", "const ROUNDS: u32 = 5;"),
            f"repeat: {first('repeat')}")
    require(first("fee") == ("measured", "whole * 7 / 9 + whole / 11 + 1"), f"fee: {first('fee')}")
    require(entries["fee"]["causes"][0]["gas"]["not_run"] > 0, "the small fee pays for the edit")
    require(first("relay") == ("measured", "ITillDispatcher { contract_address: to }.pay(amount);"),
            f"relay: {first('relay')}")
    require(entries["relay"]["causes"][0]["name"] == "Till.pay", "the called entry point")
    through = entries["relay"]["causes"][0]["through"]
    require(through["entry"] == "Till.pay" and through["edit"]["new"]["text"].startswith("assert("),
            "the cause in the called contract")
    require(not entries["hash"]["causes"], "hash did not change")
    sizes = report["classes"][0]
    require(sizes["old"]["casm_felts"] < sizes["new"]["casm_felts"], "class size")
    t.run("diff", old, new, code=FINE, says="estimated by name")
    short = t.run("diff", old, new, "--lines", "0", code=FINE)
    rows = [line for line in short.splitlines() if "calls changed" in line or "call changed" in line]
    require(rows and all(re.search(r"changed, [+-][\d ]+ [+-][\d.]+%", line) for line in rows) and "more causes" not in short,
            f"no number for each entry point: {short}")
    t.run("diff", old, new, "--max-increase", "0", code=FINDING, says="OVER THE LIMIT")
    t.run("diff", new, old, "--max-increase", "0", code=FINE)
    t.run("diff", old, new, "--max-increase", "1000%", code=FINE)
    t.run("diff", old, new, "--max-increase", "1.5", code=ERROR)
    t.run("diff", old, old, code=ERROR, says="same directory")
    same = t.json("diff", old, t.fresh())
    require(not any(row["causes"] for row in same["entries"]), "equal versions have no cause")
    require(not same["warnings"], "equal versions have no warning")
    # Two equal payments, and only one in the other version.
    fewer = t.fresh()
    edit(fewer / "snfoundry_trace/till_integrationtest_calls_pays.json",
         lambda value: value["nested_calls"].pop())
    saved = fewer / "snfoundry_trace/gas-report.txt"
    rows = saved.read_text().split("\n")
    at = next(i for i, row in enumerate(rows) if row.startswith("| pay ") and "| 2 " in row)
    rows[at] = rows[at].replace("| 2 ", "| 1 ")
    saved.write_text("\n".join(rows))
    t.run("diff", old, fewer, code=FINE, says="(2 calls before and 1 after)")
    # A finding is more than an unknown part, and an unknown part is never a pass.
    (new / "snfoundry_trace/till_integrationtest_calls_repeats.json").unlink()
    t.run("diff", old, new, code=UNKNOWN)
    t.run("diff", old, new, "--max-increase", "0", code=FINDING)
    print("test_gas: the causes add up to the change")


def fail(root: Path, test: str) -> str:
    """Change the saved report as if the test had failed. Foundry then prints no table for it."""
    path = root / "snfoundry_trace/gas-report.txt"
    lines, inside, full = [], False, ""
    for row in path.read_text().split("\n"):
        if row.startswith("[PASS] "):
            inside = row.split()[1].endswith("::" + test)
            if inside:
                full = row.split()[1]
                lines += [f"[FAIL] {full}", "", "Failure data:", "    0x1 ('wrong')", ""]
        elif row.startswith("Tests: "):
            inside = False
        if not inside:
            lines.append(row)
    require(bool(full), f"no test {test} in the report")
    path.write_text("\n".join(lines))
    return full


def check_failed(t: Tests) -> None:
    """A test that fails has no gas. No command may look as if all is well."""
    old, new = t.fresh(), t.fresh("new")
    name = fail(new, "repeats")
    for args in ([new], [new, "--allow-unknown"], [new, "--test", "repeats"]):
        report = t.json(*args, code=FINDING)
        require(report["failed_tests"] == [{"test": name}], f"{args}: {report['failed_tests']}")
        require("correct the tests" in report["next"], f"next: {report['next']}")
    t.run(new, code=FINDING, says=f"failed: test {name} does not pass")
    # A gate fails with and without a limit, and also if an unknown part is accepted.
    for args in ([], ["--max-increase", "1000%"], ["--allow-unknown"]):
        report = t.json("diff", old, new, *args, code=FINDING)
        require(report["failed_tests"] == [{"test": name, "version": "new"}], f"{report['failed_tests']}")
        require("correct the tests" in report["next"], f"next: {report['next']}")
        lost = [row for row in report["removed_calls"] if row["test"] == name]
        require(lost and all(row["test_failed"] for row in lost), "calls of the failed test")
    text = t.run("diff", old, new, code=FINDING, says=f"failed: test {name} does not pass in the new version")
    require("1 calls in tests that fail in the new version" in text, text)
    # A test that failed before the change says nothing about the change.
    t.run("diff", new, old, code=UNKNOWN, says="does not pass in the old version")
    t.run("diff", new, old, "--allow-unknown", code=FINE)
    t.run("diff", old, new, "--test", "pays", code=FINE)
    done = subprocess.run([t.hc, "advise", str(new), "--json"], capture_output=True, text=True,
                          env=dict(os.environ, HC_ORACLE=t.oracle))
    require(done.returncode == FINDING and json.loads(done.stdout)["failed_tests"] == [{"test": name}],
            f"advise: {done}")
    # A run that was stopped has no last line.
    root = t.fresh()
    path = root / "snfoundry_trace/gas-report.txt"
    path.write_text(path.read_text().split("Tests: ")[0])
    error = problem(t, "gas", root)
    require(error["code"] == "missing-traces" and "The run was stopped" in error["reason"]
            and "--run" in error["next"], f"a stopped run: {error}")
    # A run with a filter is not the whole project.
    root = t.fresh()
    path = root / "snfoundry_trace/gas-report.txt"
    path.write_text(path.read_text().replace("0 filtered out", "3 filtered out"))
    require("left out 3" in t.json(root)["warnings"][0], "a filtered run")
    require(not t.json(root, "--test", "pays")["warnings"], "the caller asked for a part")
    t.run(root, "--test", "unheard", code=ERROR, says="no test has a name with `unheard` in it")
    print("test_gas: a test that fails is a finding")


def check_filtered_run(t: Tests) -> None:
    """`--run` gives the filter to Foundry, and keeps the saved run if the new one is not complete."""
    root = t.fresh()
    path = root / "snfoundry_trace/gas-report.txt"
    saved, forge, log = path.read_text(), t.scratch / "forge", t.scratch / "arguments"

    def run(command: str, output: str, *args: str, end: str = "exit 0") -> subprocess.CompletedProcess:
        (t.scratch / "output").write_text(output)
        forge.write_text(f"#!/bin/sh\necho \"$@\" >> {log}\ncat {t.scratch / 'output'}\n{end}\n")
        forge.chmod(0o755)
        return subprocess.run([t.hc, *command.split(), str(root), "--run", *args], capture_output=True, text=True,
                              env=dict(os.environ, HC_ORACLE=t.oracle, SNFORGE=str(forge)))

    for command in ("gas", "advise"):
        log.unlink(missing_ok=True)
        done = run(command, saved, "--test", "fee")
        require(done.returncode == FINE, f"{command}: {done}")
        arguments = log.read_text().split()
        require(arguments[0] == "test" and arguments[-1] == "fee" and "--save-trace-data" in arguments,
                f"{command}: {arguments}")
        for output, end, says in [
            (saved.split("Tests: ")[0], "kill -9 $$", "snforge stopped before all tests ran"),
            ("Tests: 0 passed, 0 failed, 0 ignored, 7 filtered out\n", "exit 0", "no test has a name with"),
            ("[ERROR] no such option\n", "exit 2", "no such option"),
        ]:
            done = run(command, output, "--test", "fee", end=end)
            require(done.returncode == ERROR and says in done.stderr, f"{command}: {done}")
            require(path.read_text() == saved, "an incomplete run replaced the saved one")
    print("test_gas: a run has only the wanted tests")


def main() -> None:
    oracle, hc = sys.argv[1:]
    with tempfile.TemporaryDirectory() as scratch:
        tests = Tests(oracle, hc, Path(scratch).resolve())
        check_lines(tests)
        check_functions(tests)
        check_damage(tests)
        check_filters(tests)
        check_fuzz(tests)
        check_saved(tests)
        check_directory(tests)
        check_stale(tests)
        check_path_packages(tests)
        check_run(tests)
        check_class(tests)
        check_no_code(tests)
        check_names(tests)
        check_gate(tests)
        check_diff(tests)
        check_failed(tests)
        check_filtered_run(tests)


if __name__ == "__main__":
    main()
