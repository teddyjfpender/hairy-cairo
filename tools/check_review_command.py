"""Test `hc review`, which joins the reports of `hc same`, `hc diff`, `hc upgrade-check` and `hc gas diff`.

Build a small project and versions of it with planted changes. Each change has to be on the page, from the part that
can see it and with the way in which it is known. A part that fails, a class file that is older than its source, and a
part that has nothing to read must never look good. An accepted answer has to be open again after another change of the
same code. No report may replace an input.

Run after building hc and hc-oracle, with an hc-check. It needs the pinned Scarb (`make scarb`).
"""

import argparse
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import ERROR, FINDING, FINE, REPO, UNKNOWN, envelope  # noqa: E402
from _groups import Selection  # noqa: E402
from check_sierra_traces import require  # noqa: E402
from check_upgrade_command import project  # noqa: E402
from fetch_scarb import executable  # noqa: E402
from test_gas import unpack  # noqa: E402

GROUPS = ["unchanged", "planted", "accepted", "failing", "stale", "choice", "gas", "inputs"]
CODES = {"clear": FINE, "finding": FINDING, "failed": ERROR, "unknown": UNKNOWN}
STRENGTHS = {"proved", "measured", "compared", "estimated", "reported", "unknown"}
PARTS = ["behaviour", "interface and size", "storage", "gas"]
SOURCE = """#[starknet::interface]
trait IVault<T> {
    fn share(self: @T, amount: u128) -> u128;
    fn deposit(ref self: T, amount: u128);
    fn total(self: @T) -> u128;
}

#[starknet::contract]
mod Vault {
    use starknet::storage::{
        Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePointerReadAccess, StoragePointerWriteAccess,
    };
    use starknet::{ContractAddress, get_caller_address};

    #[storage]
    struct Storage {
        balances: Map<ContractAddress, u128>,
        total: u128,
    }

    #[abi(embed_v0)]
    impl Vault of super::IVault<ContractState> {
        fn share(self: @ContractState, amount: u128) -> u128 {
            amount / 400
        }

        fn deposit(ref self: ContractState, amount: u128) {
            let caller = get_caller_address();
            assert(amount <= 1000, 'too much');
            self.balances.write(caller, self.balances.read(caller) + amount);
            self.total.write(self.total.read() + amount);
        }

        fn total(self: @ContractState) -> u128 {
            self.total.read()
        }
    }
}

#[starknet::interface]
trait IOther<T> { fn five(self: @T) -> u8; }

#[starknet::contract]
mod Other {
    #[storage]
    struct Storage {}
    #[abi(embed_v0)]
    impl Other of super::IOther<ContractState> {
        fn five(self: @ContractState) -> u8 { 5 }
    }
}
"""
TOTAL = "        fn total(self: @ContractState) -> u128 {\n            self.total.read()\n        }\n"
FEE = [("amount / 400", "amount / 300")]
OTHER_FEE = [("amount / 400", "amount / 200")]
# A function that is not inlined. The checker has to prove it the same.
HARMLESS = [("            assert(amount <= 1000, 'too much');", "            super::check(amount);"),
            ("#[starknet::contract]\nmod Vault {", "#[inline(never)]\nfn check(amount: u128) { assert(amount <= 1000, 'too much'); }\n\n"
             "#[starknet::contract]\nmod Vault {")]
# The edits, and every open answer that they have to give: part, kind, name, answer and basis.
PLANTED = {
    "a harmless edit": (HARMLESS, set()),
    "another constant": (FEE, {("behaviour", "behaviour", "share", "different", "measured")}),
    "a narrower variable": (
        [("total: u128,", "total: u64,"), ("self.total.read() + amount", "self.total.read() + amount.try_into().unwrap()"),
         ("            self.total.read()\n", "            self.total.read().into()\n")],
        {("storage", "storage", "total", "changed", "compared")}),
    "another result": (
        [("fn total(self: @T) -> u128", "fn total(self: @T) -> u256"), ("fn total(self: @ContractState) -> u128", "fn total(self: @ContractState) -> u256"),
         ("            self.total.read()\n", "            self.total.read().into()\n")],
        {("interface and size", "abi", "function total results", "breaking", "compared"),
         ("behaviour", "behaviour", "total", "different", "measured"), ("storage", "entry", "total", "changed", "compared")}),
    "a function that is gone": (
        [("    fn total(self: @T) -> u128;\n", ""), ("\n" + TOTAL, "")],
        {("behaviour", "behaviour", "total", "no counterpart", "compared"),
         ("interface and size", "abi", "function total removed", "breaking", "compared"),
         ("storage", "entry", "total", "removed", "compared")}),
    "a contract that is gone": (
        [(SOURCE[SOURCE.index("#[starknet::interface]\ntrait IOther"):], "")],
        {("behaviour", "class", "", "removed", "compared"), ("storage", "contract", "", "removed", "compared")}),
}


class Test:
    def __init__(self, scratch: Path, hc: Path, oracle: Path, checker: Path):
        self.scratch, self.hc, self.oracle = scratch, str(hc.resolve()), oracle.resolve()
        self.env = os.environ | {"HC_ORACLE": str(self.oracle), "HC_CHECK": str(checker.resolve()), "SCARB_OFFLINE": "1"}
        if "HC_SCARB" not in self.env:
            self.env["HC_SCARB"] = str(executable("2.22.0"))
        self.count = 0
        self.old = self.build("old")

    def build(self, name: str, edits=(), source: str = SOURCE) -> Path:
        for before, after in edits:
            require(source.count(before) == 1, f"{name}: the text is there {source.count(before)} times: {before}")
            source = source.replace(before, after)
        path = project(self.scratch / name, source)
        self.scarb(path)
        return path

    def scarb(self, path: Path) -> None:
        done = subprocess.run([self.env["HC_SCARB"], "--offline", "--release", "build"], cwd=path, env=self.env,
                              capture_output=True, text=True)
        require(done.returncode == 0, f"scarb: {done.stdout}{done.stderr}")

    def run(self, *args, env=None) -> subprocess.CompletedProcess:
        return subprocess.run([self.hc, "review", *map(str, args)], capture_output=True, text=True, env=self.env | (env or {}))

    def review(self, old: Path, new: Path, *args, code: int, env=None) -> dict:
        """The report, after a test of what holds for each one."""
        page, file = self.scratch / "page.md", self.scratch / "report.json"
        done = self.run(old, new, "--json", "--report", file, "--markdown", page, *args, env=env)
        require(done.returncode == code, f"{old.name} {new.name} {args}: exit {done.returncode}, not {code}: {done.stdout[:1500]}{done.stderr}")
        report = envelope(done.stdout, "review", code, file)
        report["page"] = page.read_text()
        allowed = report["result"] == "unknown" and "--allow-unknown" in args
        require(CODES[report["result"]] == code or allowed and code == FINE, f"{report['result']} with exit {code}")
        require([part["part"] for part in report["parts"]] == PARTS, "a part is not in the report")
        require(report["page"].startswith(f"## hc review: {report['result']}\n"), "the worst answer is not at the top")
        for part in report["parts"]:
            require(part["command"] in report["page"], f"{part['part']} is not on the page")
            whole = part["state"] == "complete"
            require(whole == (part["report"] is not None) and whole == (part["reason"] is None), f"{part['part']}: {part['state']}")
            require(whole or f"{part['state']}: " in report["page"], f"the page does not say that {part['part']} is {part['state']}")
            require(part["state"] != "left out" or part["part"] in report["left_out"], "a part is left out in silence")
            require({fact["basis"] for fact in part["facts"]} <= STRENGTHS, f"a strange strength: {part['facts']}")
        for line in report["lines"]:
            require(line["basis"] in STRENGTHS and line["basis"] != "proved", f"the strength of {line}")
            require(f"**{line['result']}** | {line['basis']} |" in report["page"] or line["accepted"], f"not on the page: {line}")
        wanted = {}
        for line in opened(report):
            words = wanted.setdefault(line["basis"], {})
            words[line["result"]] = words.get(line["result"], 0) + 1
        require(report["open_by_basis"] == wanted, f"the numbers {report['open_by_basis']} are not {wanted}")
        require((report["result"] == "clear") == (not wanted), "an open answer with a clear result")
        self.count += 1
        return report


def opened(report: dict) -> list[dict]:
    return [line for line in report["lines"] if line["accepted"] is None]


def states(report: dict) -> dict[str, str]:
    return {part["part"]: part["state"] for part in report["parts"]}


def facts(report: dict, name: str) -> list[tuple[str, str]]:
    part = next(part for part in report["parts"] if part["part"] == name)
    return [(fact["basis"], fact["text"]) for fact in part["facts"]]


def unchanged(t: Test) -> None:
    """Nothing to prove and nothing to run: the answer needs no checker."""
    report = t.review(t.old, t.build("copy"), code=FINE, env={"HC_CHECK": "/nothing/hc-check"})
    require(facts(report, "behaviour") == [("compared", "entry points: 4 same")], facts(report, "behaviour"))
    require(facts(report, "storage") == [("compared", "variables: 2 same")], facts(report, "storage"))
    require(report["left_out"] == ["gas"] and "Left out and not known: gas." in report["page"], "the gas is not left out")


def planted(t: Test) -> None:
    for name, (edits, want) in PLANTED.items():
        new = t.build(name.replace(" ", "-"), edits)
        report = t.review(t.old, new, code=FINDING if want else FINE)
        got = {tuple(line[key] for key in ("part", "kind", "name", "result", "basis")) for line in opened(report)}
        # The search can also find that a narrower variable panics.
        extra = {row for row in got - want if name == "a narrower variable" and row[0] == "behaviour"}
        require(got - extra == want, f"{name}: {got}, and not {want}")
        require(len(opened(report)) == len(got), f"{name}: a line is there twice")
        if not want:
            proofs = facts(report, "behaviour")
            require(("proved", "entry points: 3 same") in proofs, f"no proof: {proofs}")


def accepted(t: Test) -> None:
    new = t.build("accept-one", FEE)
    first = t.review(t.old, new, code=FINDING)
    lines = [line["accept_line"] for line in first["lines"]]
    file = t.scratch / "accepted.txt"

    def write(lines, reason=" # wanted") -> None:
        file.write_text("# reviewed\n" + "".join(f"{line}{reason}\n" for line in lines))

    write(lines)
    report = t.review(t.old, new, "--accept", file, code=FINE)
    require(all(line["accepted"]["reason"] == "wanted" for line in report["lines"]), "a reason is missing")
    require("### Accepted answers" in report["page"] and "wanted" in report["page"], "the page hides what was accepted")
    # The same answer for the same entry point, and other code.
    report = t.review(t.old, t.build("accept-two", OTHER_FEE), "--accept", file, code=FINDING)
    require(len(opened(report)) == 1 and report["unused_lines"][0]["changed"], f"an old line hides new code: {report['lines']}")
    require("Review it again" in report["page"], "the page does not name the old line")
    # An answer that nobody listed stays open next to one that is accepted.
    both = t.build("accept-three", [*FEE, ("amount <= 1000", "amount < 1000")])
    report = t.review(t.old, both, "--accept", file, code=FINDING)
    require([line["name"] for line in opened(report)] == ["deposit"], f"one line for one answer: {opened(report)}")
    # An edit of something else does not ask for the same review again.
    report = t.review(t.old, t.build("accept-four", [*FEE, *HARMLESS]), "--accept", file, code=FINE)
    require(len(report["lines"]) == 1, "another entry point changed the mark")
    report = t.review(t.old, t.old, "--accept", file, code=FINE)
    require(len(report["unused_lines"]) == 1 and report["next"], "a line without an answer needs a note")
    # The file of `hc upgrade-check --accept` works here too.
    small = t.build("accept-five", PLANTED["a function that is gone"][0])
    report = t.review(t.old, small, code=FINDING)
    own = subprocess.run([t.hc, "upgrade-check", t.old, small, "--json"], capture_output=True, text=True, env=t.env)
    marks = {f["accept_line"] for row in json.loads(own.stdout)["contracts"] for f in row["findings"]}
    require(marks == {line["accept_line"] for line in report["lines"] if line["part"] == "storage"}, "other marks for the storage")
    write([line["accept_line"] for line in report["lines"]])
    t.review(t.old, small, "--accept", file, code=FINE)
    for text in (lines[0], lines[0].rsplit(" ", 1)[0] + " # why", lines[0].replace("different", "same") + " # why",
                 "- part storage = failed 0123456789ab # why", "Vault source new = unknown 0123456789ab # why"):
        file.write_text(text + "\n")
        done = t.run(t.old, new, "--accept", file)
        require(done.returncode == ERROR and "accepted.txt:1" in done.stderr, f"{text}: {done.returncode} {done.stderr}")


def failing(t: Test) -> None:
    new = t.build("failing", HARMLESS)
    crash = t.scratch / "crash.sh"
    crash.write_text("#!/bin/sh\nkill -9 $$\n")
    crash.chmod(0o755)
    for options in ((), ("--allow-unknown",)):
        report = t.review(t.old, new, *options, code=ERROR, env={"HC_CHECK": "/nothing/hc-check"})
        require(states(report)["behaviour"] == "failed" and states(report)["storage"] == "complete", states(report))
        require("cannot run hc-check" in report["page"] and "make install" in report["next"], report["next"])
    done = t.run(t.old, new, env={"HC_CHECK": str(crash)})
    require(done.returncode in (ERROR, UNKNOWN) and "result: clear" not in done.stdout, f"a checker that crashes: {done.stdout}")
    report = t.review(t.old, new, "--allow-unknown", code=ERROR, env={"HC_ORACLE": "/nothing/hc-oracle"})
    require("failed" in states(report).values(), states(report))
    # A finding of another part comes first, and the page still has the failure.
    report = t.review(t.old, t.build("failing-two", PLANTED["another result"][0]), code=FINDING, env={"HC_CHECK": "/nothing/hc-check"})
    require(states(report)["behaviour"] == "failed" and "**failed**" in report["page"], "a finding hides a failure")
    # A source that the compiler refuses has no storage to compare. The classes are there from before.
    broken = t.build("broken")
    (broken / "src/lib.cairo").write_text(SOURCE.replace("amount / 400", "nothing / 400"))
    report = t.review(t.old, broken, "--allow-stale", code=UNKNOWN)
    line = next(line for line in opened(report) if line["part"] == "storage")
    require(line["kind"] == "source" and line["mark"] is None, f"nobody can accept a missing answer: {line}")
    unbuilt = project(t.scratch / "unbuilt", SOURCE)
    report = t.review(t.old, unbuilt, "--allow-unknown", code=ERROR)
    require([states(report)[part] for part in PARTS[:3]] == ["failed", "failed", "complete"], states(report))
    require("--release build" in report["next"], report["next"])


def stale(t: Test) -> None:
    new = t.build("stale")
    file = new / "src/lib.cairo"
    file.write_text(SOURCE.replace(*FEE[0]))
    os.utime(file, (os.stat(file).st_mtime + 5,) * 2)
    report = t.review(t.old, new, "--allow-unknown", code=ERROR)
    require([states(report)[part] for part in PARTS[:2]] == ["failed", "failed"], f"an old class file was used: {states(report)}")
    require("scarb build" in report["page"] or "build" in report["next"], report["next"])
    report = t.review(t.old, new, "--allow-stale", code=FINE)
    require("Nothing compared them" in report["page"], "the page does not say that nobody compared the file with its source")
    t.scarb(new)
    t.review(t.old, new, code=FINDING)


def choice(t: Test) -> None:
    new = t.build("choice", HARMLESS)
    old_dir, new_dir = (path / "target/release" for path in (t.old, new))
    for pair in ((old_dir, new_dir), tuple(path / "app_Vault.contract_class.json" for path in (old_dir, new_dir))):
        report = t.review(*pair, code=UNKNOWN)
        require(states(report)["storage"] == "not run" and "--no-storage" in report["next"], f"{states(report)} {report['next']}")
        report = t.review(*pair, "--allow-unknown", code=FINE)
        require(report["result"] == "unknown", "an allowed unknown is still unknown")
        report = t.review(*pair, "--no-storage", code=FINE)
        require(report["left_out"] == ["storage", "gas"], report["left_out"])
    # A class that is gone is a finding, also without the storage. A new one is not known.
    one = t.scratch / "one-class"
    one.mkdir()
    shutil.copy(old_dir / "app_Vault.contract_class.json", one)
    for options in ((), ("--allow-unknown",)):
        report = t.review(old_dir, one, "--no-storage", *options, code=FINDING)
        require([(line["contract"], line["result"], line["weight"]) for line in opened(report)] == [("app_Other", "removed", "finding")],
                f"a class that is gone: {opened(report)}")
    report = t.review(one, old_dir, "--no-storage", code=UNKNOWN)
    require([line["result"] for line in opened(report)] == ["no counterpart"], f"a new class: {opened(report)}")
    file = t.scratch / "gone.txt"
    report = t.review(old_dir, one, "--no-storage", code=FINDING)
    file.write_text(opened(report)[0]["accept_line"] + " # nobody uses it\n")
    t.review(old_dir, one, "--no-storage", "--accept", file, code=FINE)
    # Classes from another place, for example from the network.
    report = t.review(t.old, new, "--classes", old_dir, t.build("choice-two", FEE) / "target/release", code=FINDING)
    require({line["part"] for line in opened(report)} == {"behaviour"}, "the wrong classes")
    for args, says in (((t.old, t.scratch / "nothing"), "does not exist"), ((t.old,), "required"),
                       ((t.old, new, "--max-increase", "1%"), "--gas"), ((t.old, new, "--gas", t.old), "2 values"),
                       ((t.old, new, *["--classes", old_dir, new_dir] * 2), "more than once")):
        done = t.run(*args)
        require(done.returncode == ERROR and says in done.stderr, f"{args}: {done.returncode} {done.stderr}")


def gas(t: Test) -> None:
    saved = json.loads(gzip.decompress((REPO / "conformance/gas/saved.json.gz").read_bytes()))
    old, new = (unpack(REPO / "conformance/gas" / side, saved[side], t.scratch / f"gas-{side}") for side in ("old", "new"))
    base = t.scratch / "base.json"
    done = subprocess.run([t.hc, "gas", old, "--report", base], capture_output=True, text=True, env=t.env)
    require(done.returncode == FINE, done.stderr)
    for before, basis in ((old, "measured"), (base, "compared")):
        report = t.review(t.old, t.old, "--gas", before, new, code=FINE)
        require(not report["left_out"] and {row[0] for row in facts(report, "gas")} == {basis}, facts(report, "gas"))
        report = t.review(t.old, t.old, "--gas", before, new, "--max-increase", "0", code=FINDING)
        require(opened(report) and {(line["part"], line["result"], line["basis"]) for line in opened(report)} == {("gas", "over the limit", basis)},
                opened(report))
    file = t.scratch / "gas.txt"
    file.write_text("".join(f"{line['accept_line']} # wanted\n" for line in report["lines"]))
    t.review(t.old, t.old, "--gas", base, new, "--max-increase", "0", "--accept", file, code=FINE)
    # Other numbers are another answer.
    value = json.loads(base.read_text())
    for entry in value["entries"]:
        for call in entry["calls"]:
            call["total"] = max(call["total"] - 10, 0)
    other = t.scratch / "other.json"
    other.write_text(json.dumps(value))
    t.review(t.old, t.old, "--gas", other, new, "--max-increase", "0", "--accept", file, code=FINDING)
    other.write_text("{}")
    report = t.review(t.old, t.old, "--gas", other, new, "--allow-unknown", code=ERROR)
    require(states(report)["gas"] == "failed" and "is no report of" in report["page"], states(report))
    # A test that is gone takes its limit with it.
    trace = new / "snfoundry_trace/till_integrationtest_calls_large_fee.json"
    listed = new / "snfoundry_trace/gas-report.txt"
    kept = trace.read_bytes(), listed.read_text()
    blocks = re.split(r"(?=^\[(?:PASS|FAIL)\])", kept[1], flags=re.M)
    rest = [block for block in blocks if "::large_fee " not in block.splitlines()[0]]
    require(len(rest) == len(blocks) - 1, "the test is not in the report of Foundry")
    trace.unlink()
    listed.write_text("".join(rest))
    for pair, side in (((old, new), "old"), ((new, old), "new")):
        report = t.review(t.old, t.old, "--gas", *pair, code=FINE)
        said = f"only in the {side} version, so nothing compared the gas."
        notes = [note for part in report["parts"] for note in part["notes"] if said in note]
        require(len(notes) == 1 and notes[0].startswith("1 call is ") and "large_fee" in notes[0], f"a test that is gone: {notes}")
        require(said in report["page"], "the page does not have the note")
    # A limit asks about each call, so then a call that is gone is an open answer.
    limit = ("--max-increase", "100%")
    report = t.review(t.old, t.old, "--gas", old, new, *limit, code=UNKNOWN)
    gone = opened(report)
    require([(line["part"], line["name"], line["result"]) for line in gone] == [("gas", "fee", "unknown")]
            and "::large_fee: call " in gone[0]["text"], f"a call that is gone: {gone}")
    require("Nothing is open" not in report["page"], "the page hides a call that is gone")
    file.write_text(f"{gone[0]['accept_line']} # the test was wrong\n")
    report = t.review(t.old, t.old, "--gas", old, new, *limit, "--accept", file, code=FINE)
    require("Nothing is open. Accepted by --accept: 1." in report["page"], report["page"][:500])
    # A new call has no old gas, and that is no answer to wait for.
    t.review(t.old, t.old, "--gas", new, old, *limit, code=FINE)
    trace.write_bytes(kept[0])
    listed.write_text(kept[1])
    require("so nothing compared the gas" not in t.review(t.old, t.old, "--gas", old, new, code=FINE)["page"], "all tests are there")
    # Traces of another source.
    source = new / "src/lib.cairo"
    source.write_text(source.read_text() + "\nfn later() -> felt252 { 1 }\n")
    os.utime(source, (os.stat(source).st_mtime + 5,) * 2)
    report = t.review(t.old, t.old, "--gas", base, new, code=ERROR)
    require(states(report)["gas"] == "failed", states(report))


def inputs(t: Test) -> None:
    new = t.build("inputs", FEE)
    saved = json.loads(gzip.decompress((REPO / "conformance/gas/saved.json.gz").read_bytes()))
    traces = unpack(REPO / "conformance/gas/new", saved["new"], t.scratch / "inputs-gas")
    accept = t.scratch / "inputs.txt"
    accept.write_text("# nothing\n")
    trace = next((traces / "snfoundry_trace").glob("*.json"))
    for file in (new / "target/release/app_Vault.contract_class.json", new / "src/lib.cairo", new / "Scarb.toml", accept, trace):
        before = file.read_bytes()
        for option in ("--report", "--markdown"):
            done = t.run(t.old, new, "--accept", accept, "--gas", traces, traces, option, file)
            require(done.returncode == ERROR and file.read_bytes() == before, f"{option} replaced {file.name}: {done.stderr}")
    # After an error, nobody can take the files of an earlier run for this one.
    page, report = t.scratch / "late.md", t.scratch / "late.json"
    for path in (page, report):
        path.write_text("an earlier run")
    accept.write_text("wrong\n")
    done = t.run(t.old, new, "--accept", accept, "--report", report, "--markdown", page)
    require(done.returncode == ERROR and "no report" in page.read_text(), page.read_text())
    require(json.loads(report.read_text())["format"] == "hc-error/v1", "the file has no error")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("hc", type=Path, nargs="?", default=REPO / "rs/target/release/hc")
    parser.add_argument("oracle", type=Path, nargs="?", default=REPO / "rs/target/release/hc-oracle")
    parser.add_argument("checker", type=Path, nargs="?", default=REPO / "checker/.lake/build/bin/hc-check")
    selection = Selection(parser, GROUPS)
    args = parser.parse_args()
    selection.read(args.only)
    with tempfile.TemporaryDirectory(prefix="hc-review-") as scratch:
        test = Test(Path(scratch).resolve(), args.hc, args.oracle, args.checker)
        for name in selection.chosen:
            globals()[name](test)
            print(f"check_review_command: {name}")
        selection.summary(f"check_review_command: {test.count} pages, and no change, failure or old file looks good")


if __name__ == "__main__":
    main()
