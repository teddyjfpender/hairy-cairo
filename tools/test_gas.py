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
import shutil
import subprocess
import sys
import tempfile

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

    def run(self, *args: object, code: int, says: str = "", oracle: str = "") -> str:
        command = [self.hc, "gas", *map(str, args)]
        done = subprocess.run(command, capture_output=True, text=True, timeout=300,
                              env=dict(os.environ, HC_ORACLE=oracle or self.oracle))
        where = f"{' '.join(command)}: exit code {done.returncode}\n{done.stdout}{done.stderr}"
        require(done.returncode == code, f"expected {code}. {where}")
        require(says in done.stdout + done.stderr, f"no text {says!r}. {where}")
        require(code != ERROR or not done.stdout, f"an error printed a report. {where}")
        return done.stdout

    def changed_oracle(self, old: str, new: str) -> str:
        """An hc-oracle whose output has another text."""
        self.count += 1
        script = self.scratch / f"oracle-{self.count}.py"
        script.write_text(
            "import subprocess, sys\n"
            f"done = subprocess.run([{self.oracle!r}, *sys.argv[1:]]).returncode\n"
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
    text = t.run(root, code=FINE, says="compared: every total is equal to the gas report")
    require("measured: the gas of each line" in text and f"{SOURCE}:{at}" in text, "text")
    print("test_gas: lines add up to the totals of Foundry")


def edit(path: Path, change) -> None:
    value = json.loads(path.read_text())
    change(value)
    path.write_text(json.dumps(value))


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
    t.run(root, code=UNKNOWN, says="--save-trace-data --gas-report")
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
    require({path: path.read_bytes() for path in saved} == saved, "a failed build changed the saved run")
    print("test_gas: damaged input is unknown or an error")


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
    t.run(root, code=UNKNOWN, says="The run was stopped")
    # A run with a filter is not the whole project.
    root = t.fresh()
    path = root / "snfoundry_trace/gas-report.txt"
    path.write_text(path.read_text().replace("0 filtered out", "3 filtered out"))
    require("left out 3" in t.json(root)["warnings"][0], "a filtered run")
    require(not t.json(root, "--test", "pays")["warnings"], "the caller asked for a part")
    t.run(root, "--test", "unheard", code=ERROR, says="no test has a name with `unheard` in it")
    print("test_gas: a test that fails is a finding")


def check_run(t: Tests) -> None:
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
        check_damage(tests)
        check_diff(tests)
        check_failed(tests)
        check_run(tests)


if __name__ == "__main__":
    main()
