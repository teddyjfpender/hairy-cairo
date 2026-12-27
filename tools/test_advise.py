"""Check `hc advise` on saved Starknet Foundry traces: what it suggests, and what it must not.

Usage: python3 -I tools/test_advise.py HC_ORACLE HC

tools/gen_advice_fixture.py writes the traces. It also builds every patch, runs the tests of the
package with it, and records the gas. Here each patch must be the recorded one, byte for byte, and
each estimate must be near the recorded saving. In `trap_...` functions the edit would be wrong.
"""

from __future__ import annotations

import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import ERROR, FINE, REPO, UNKNOWN, envelope  # noqa: E402
from test_gas import unpack  # noqa: E402

BASE = REPO / "conformance/advice"
ALL = ("--min-saving", "100", "--limit", "100")

# One entry for each function with a place to improve. Sharing an address is right in some traps, and
# trap_box reads one member of a value. In trap_packed the second read can use the first one, and not the
# value that was written.
SUGGESTED = sorted([
    ("pack-struct", "Order"), ("read-in-loop", "good_loop"), ("paid-not-run", "good_branch"),
    ("repeated-info", "good_info"), ("repeated-info", "good_infos"),
    ("repeated-read", "good_read"), ("repeated-read", "good_written"),
    ("repeated-call", "good_call"), ("wide-product", "good_product"),
    ("wide-product", "good_product"), ("needless-clone", "good_clone"),
    ("divide-twice", "good_two_divisions"), ("divide-twice", "good_two_divisions"),
    ("divide-twice", "good_division"), ("repeated-address", "good_address"),
    ("repeated-address", "good_nested_address"), ("repeated-address", "trap_other_key"),
    ("repeated-address", "trap_member"), ("repeated-read", "good_both_ways"),
    ("repeated-read", "good_nested_ways"), ("repeated-read", "good_two_reads"),
    ("repeated-read", "good_two_reads"), ("repeated-read", "good_core"),
    ("repeated-read", "good_after_condition"), ("repeated-read", "trap_packed"),
    ("repeated-address", "wide_values"), ("repeated-address", "small_values"),
    ("unused-members", "good_order"), ("unused-members", "good_member"),
    ("unused-members", "good_direct_member"), ("unused-members", "trap_box"),
    ("unused-members", "good_two_names"),
    ("repeated-address", "trap_changed"),
    ("repeated-address", "trap_late_value"),
    ("unused-members", "good_two_names"), ("unchanged-members", "good_changed"),
    ("unchanged-members", "good_assigned"), ("unchanged-members", "good_rest"),
])

# The text of the line that must be refused, and the reason.
REFUSED = [
    ("struct Flags", "may read or write one alone"),
    ("struct Parcel", "may read or write one alone"),
    ("sum += self.prices.entry(n - 1).read();", "its key can panic"),
    ("sum += self.prices.entry(n / step).read();", "its key can panic"),
    ("struct Lock", "may read or write one alone"),
    ("before + double(1) + self.total.read()", "double is a variable that holds a function"),
    ("before + self.total.read()", "poke is called on another contract"),
    ("before + self.total.read()", "a write to the same variable"),
    ("before + self.total.read()", "storage_write_syscall"),
    ("self.total.read()", "one call reads this in `trap_ways`"),
    ("before + self.balances.read(one)", "a write to the same variable"),
    ("let two = self.name.read();", "cannot be used twice"),
    ("count(words.clone()) + words.len()", "used again after the clone"),
    ("self.closes_at.read() - self.opens_at.read()", "only for a new contract"),
    ("let first = self.price.read().value;", "the type Price has its own form in storage"),
    # The write sets back what the call changed, so it must stay as it is.
    ("self.pools.write(id, Pool { updated: 9, ..pool });", "a write to the same variable"),
    # The value was computed before, and no variable can bring it here.
    ("sum + self.total.read()", "has the value, but it may not run"),
    ("let first = self.total.read();", "has the value, but it may not run"),
    ("part + self.total.read()", "have the value, but inside of a block"),
    ("part + self.total.read()", "has the value, but inside of a block"),
    # Two functions have different names for one key, and one of them reads through a variable.
    ("self.balances.read(user) + self.half(user)", "key `user`), `half` (line "),
    ("self.balances.read(user) + self.half(user)", "key `account`). If the key is the same"),
]

# Stands for `snforge test`. FAKE says what happens once the source differs from the original.
FORGE = """#!{python}
import hashlib, os, pathlib, sys
source = pathlib.Path("src/lib.cairo").read_bytes()
digest = hashlib.sha256(source).hexdigest()
changed = digest != "{digest}"
mode = os.environ["FAKE"]
if changed and mode == "build" or mode == "alone" and digest not in os.environ["GOOD"] + "{digest}":
    sys.exit("error: no such trait\\n --> src/lib.cairo:1:1")
state = "FAIL" if changed and mode == "test" else "PASS"
gas = 1000000 - (800 if changed else 0)
fuzz = "FAIL" if changed and mode == "fuzz" else "PASS"
print(f"[{{state}}] shop_integrationtest::calls::values "
      f"(l1_gas: ~0, l1_data_gas: ~96, l2_gas: ~{{gas}})")
print(f"[{{fuzz}}] shop_integrationtest::calls::any (runs: 256, gas: {{{{max: ~{{gas}}, min: ~5}}}})")
sys.exit("FAIL" in (state, fuzz))
"""


# Stands for `scarb check`. It refuses one text of the source.
SCARB = """#!{python}
import hashlib, os, pathlib, sys
source = pathlib.Path("src/lib.cairo").read_bytes()
sys.exit(sys.argv[1:] != ["--offline", "check"] or hashlib.sha256(source).hexdigest() in os.environ["BAD"])
"""


def require(condition: bool, message: str) -> None:
    if not condition:
        sys.exit(f"test_advise: {message}")


def digests(root: Path) -> dict[str, str]:
    return {str(path.relative_to(root)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(root.rglob("*")) if path.is_file()}


class Tests:
    def __init__(self, oracle: str, hc: str, scratch: Path) -> None:
        self.hc, self.oracle = str(Path(hc).resolve()), str(Path(oracle).resolve())
        self.scratch, self.count = scratch, 0
        self.saved = json.loads(gzip.decompress((BASE / "saved.json.gz").read_bytes()))

    def fresh(self) -> Path:
        self.count += 1
        return unpack(BASE, self.saved, self.scratch / f"shop-{self.count}")

    def run(self, root: Path, *args: str, code: int = FINE, says: str = "", **more: str) -> str:
        env = dict(os.environ, HC_ORACLE=self.oracle, **more)
        done = subprocess.run([self.hc, "advise", str(root), *args], capture_output=True,
                              text=True, timeout=300, env=env)
        where = f"advise {' '.join(args)}: exit code {done.returncode}\n{done.stdout}{done.stderr}"
        require(done.returncode == code, f"expected {code}. {where}")
        require(says in done.stdout + done.stderr, f"no text {says!r}. {where}")
        require(code != ERROR or not done.stdout, f"an error printed a report. {where}")
        return done.stdout


def check_suggestions(t: Tests) -> None:
    root = t.fresh()
    before = digests(root)
    file = t.scratch / "report.json"
    report = envelope(t.run(root, *ALL, "--json", "--report", str(file)), "advise", FINE, file)
    require(report["result"] == "complete", "status")
    found = report["suggestions"]
    names = sorted((row["kind"], row["function"]) for row in found)
    require(names == SUGGESTED, f"suggestions differ:\n{names}\n{SUGGESTED}")
    recorded = t.saved["measured"]
    require(len(recorded) == len(found), "run gen_advice_fixture.py: another number of patches")
    for row, old in zip(found, recorded):
        name = f"{row['kind']} in {row['function']}"
        require(row["patch"] == old["patch"], f"{name}: this patch was not measured")
        require(row["assumes"] and row["reason"], f"{name}: no assumption or reason")
        measured = old["measured"]
        require(measured["result"] == "tests pass", f"{name}: {measured['result']}")
        saving, estimate = measured["saving"], measured["estimate"]
        require(0 < estimate and abs(saving - estimate) * 100 <= saving * 15,
                f"{name}: estimated {estimate} and measured {saving}")
        # The recorded estimate is the sum of what this report says for all calls.
        total = row["saving"]["all_calls"]
        require(total == estimate, f"{name}: the estimate was {estimate} and is {total}")
    rows = (root / "src/lib.cairo").read_text().split("\n")
    for text, reason in REFUSED:
        require(any(text in rows[one["line"] - 1] and reason in one["reason"]
                    for one in report["skipped"]), f"not refused: {text} ({reason})")
    gas = [one["gas"] for one in report["skipped"]]
    require(gas == sorted(gas, reverse=True), "the dearest place is not the first")
    check_together(t, report)
    check_width(t, root, report)
    both = [row for row in found if row["function"] == "good_two_reads"]
    require(all(not row["overlaps"] for row in both), "two variables can go before one statement")
    ways = next(row["patch"] for row in found if row["function"] == "good_nested_ways")
    require(ways.count("total_value") == 6 and "let total_value = self.total.read();" in ways,
            f"one read before all ways: {ways}")
    require(digests(root) == before, "the project changed")
    check_members(found)
    text = t.run(root, *ALL, says="Nothing is proved, and no file was changed")
    require("estimated:" in text and "proved:" not in text, "wrong words")
    print(f"test_advise: {len(found)} patches are as measured, and no trap has a wrong one")


def check_members(found: list[dict]) -> None:
    """A member that the function sets has no read, and one that an early end does not need comes later."""
    patches = {row["function"]: row["patch"] for row in found if row["kind"] == "unchanged-members"}
    added = {name: [line[1:].strip() for line in patch.split("\n") if line.startswith("+")]
             for name, patch in patches.items()}
    require("let pool_updated = 7;" in added["good_assigned"], f"a new value needs no read: {added}")
    require(added["good_rest"][-1] == "self.pools.entry(id).updated.write(5);", f"one member: {added}")
    late = patches["good_changed"]
    require(late.index("return 0") < late.index("let pool_debt = pool_entry.debt.read();"),
            f"the read of `debt` is not after the early end: {late}")


def check_width(t: Tests, root: Path, report: dict) -> None:
    """The gas of the second slots is close to what a contract with `u128` costs less."""
    notes = [one for one in report["skipped"] if "a `u256` takes two storage slots" in one["reason"]]
    require([one["what"] for one in notes] == ["`wide_shares`, `wide_sum`"], f"wide variables: {notes}")
    parts = [int(part.replace(" ", "")) for part in re.findall(r"(\d{1,3}(?: \d{3})*) for `wide_", notes[0]["reason"])]
    require(len(parts) == 2 and sum(parts) == notes[0]["gas"], f"the parts do not add up: {notes}")
    done = subprocess.run([t.hc, "gas", str(root), "--json"], capture_output=True, text=True,
                          env=dict(os.environ, HC_ORACLE=t.oracle))
    require(done.returncode == FINE, f"hc gas: {done}")
    total = {row["entry"]: row["calls"][0]["total"] for row in json.loads(done.stdout)["entries"]}
    less = total["Shop.wide_values"] - total["Shop.small_values"]
    # The addition of two `u256` and the longer arguments cost something, too.
    require(0 <= less - notes[0]["gas"] <= less * 0.1, f"{notes[0]['gas']} gas in the note, and {less} between them")


def check_together(t: Tests, report: dict) -> None:
    """One patch has all suggestions, but for those that break stored data or change the same text."""
    together, rows = report["together"], report["suggestions"]
    out = {one["number"]: one["reason"] for one in together["left_out"]}
    layout = [row["number"] for row in rows if row["safety"] == "breaks-stored-data"]
    require(sorted([*together["numbers"], *out]) == [row["number"] for row in rows], "a suggestion is gone")
    require(layout and all(out[number] == "breaks stored data" for number in layout), f"left out: {out}")
    for row in rows:
        clash = [other["number"] for other in rows if row["number"] in other["overlaps"]]
        require(row["overlaps"] == clash, f"{row['number']} names {row['overlaps']} and not {clash}")
    parts = [row["saving"]["all_calls"] for row in rows if row["number"] in together["numbers"]]
    require(together["saving"]["all_calls"] == sum(parts), "the parts do not add up")
    require("together.patch" in report["next"], f"next step: {report['next']}")
    # A build with the patch replaces the class, so the reader needs a copy to compare the behaviour.
    for step in "keep a copy", "`scarb build`", "`hc gas diff`", "`hc same --ignore-reads`":
        require(step in report["next"], f"no {step} in the next step: {report['next']}")
    # After the common patch, no rule may pack a struct of which one member is read alone.
    numbers = ", ".join(map(str, layout))
    require(f"not deployed yet: decide about {numbers} before" in report["next"], f"next step: {report['next']}")
    recorded = t.saved["together"]
    require(together["patch"] == recorded["patch"], "this patch for all was not measured")
    measured = recorded["measured"]
    require(measured["result"] == "tests pass", f"together: {measured['result']}")
    require(abs(measured["saving"] - sum(parts)) * 100 <= measured["saving"] * 15,
            f"together: estimated {sum(parts)} and measured {measured['saving']}")


def check_patches(t: Tests) -> None:
    root = t.fresh()
    out = t.scratch / "patches"
    text = t.run(root, *ALL, "--patches", str(out), says=f"next: keep a copy of the project, apply {out}/together.patch")
    patches = sorted(out.iterdir())
    # The text names each file and does not repeat it.
    require("   | " not in text and all(str(patch) in text for patch in patches), f"files: {text}")
    require("   | " in t.run(root, *ALL), "no patch in the text without --patches")
    require(len(patches) == len(SUGGESTED) + 1, "one file for each suggestion, and one for all")
    require(patches[-1].name == "together.patch", f"no patch for all: {patches}")
    original = (root / "src/lib.cairo").read_text()
    for patch in patches:
        # A file says in its name and in its text that it breaks stored data.
        layout = "pack-struct" in patch.name
        text = patch.read_text()
        require(("BREAKS-STORED-DATA" in patch.name) == ("# WARNING: " in text) == layout, f"{patch.name}: {text}")
        done = subprocess.run(["patch", "-p1", "-s", "-i", str(patch)], cwd=root,
                              capture_output=True, text=True)
        require(done.returncode == 0, f"{patch.name}: {done.stdout}{done.stderr}")
        require((root / "src/lib.cairo").read_text() != original, f"{patch.name}: no change")
        (root / "src/lib.cairo").write_text(original)
    # The patches changed the time of the source, so this needs other traces.
    t.run(t.fresh(), "--patches", str(out), code=ERROR, says="patches")
    print("test_advise: every patch file applies")


def check_measure(t: Tests) -> None:
    root = t.fresh()
    before = digests(root)
    forge = t.scratch / "snforge"
    forge.write_text(FORGE.format(python=sys.executable, digest=before["src/lib.cairo"]))
    forge.chmod(0o755)
    # Foundry gives no gas for one run of a fuzz test, but an edit can break the test.
    for mode, result in [("build", "does not build"), ("test", "tests fail"), ("fuzz", "tests fail"),
                         ("pass", "tests pass")]:
        text = t.run(root, "--limit", "1", "--measure", "--json", SNFORGE=str(forge), FAKE=mode)
        measured = json.loads(text)["suggestions"][0]["measured"]
        require(measured["result"] == result, f"{mode}: {measured}")
        require(json.loads(text)["together"] is None, "one suggestion is not a set")
        if mode == "pass":
            require((measured["l2_gas_saving"], measured["passed"], measured["passed_without_gas"]) == (800, 2, 1),
                    f"{measured}")
            says = "measured: 800 gas less in the tests. 2 tests pass, 1 of them without gas to compare"
            t.run(root, "--limit", "1", "--measure", says=says, SNFORGE=str(forge), FAKE=mode)
        text = t.run(root, "--limit", "3", "--measure", "--json", SNFORGE=str(forge), FAKE=mode)
        report = json.loads(text)
        together, step = report["together"], report["next"]
        if mode == "pass":
            require(together["measured"]["result"] == result and together["builds"], f"{mode}, together: {together}")
        else:
            # A patch that failed is in no common patch, and it is not the next step.
            require(together is None and step.startswith("apply none of the patches"), f"{mode}: {together} {step}")
    # Each patch is good alone, and no two of them are.
    three = [text_with(root, row["patch"], t.scratch) for row in report["suggestions"]]
    good = " ".join(hashlib.sha256(text).hexdigest() for text in three)
    report = json.loads(t.run(root, "--limit", "3", "--measure", "--json", SNFORGE=str(forge), FAKE="alone", GOOD=good))
    require(report["together"] is None, f"a set that does not build: {report['together']}")
    require("apply the `patch` of suggestion" in report["next"], f"next step: {report['next']}")
    require(digests(root) == before, "a measurement changed the project")
    t.run(root, "--measure", code=ERROR, says="snforge", SNFORGE=str(t.scratch / "missing"))
    print("test_advise: a patch that breaks the build or a test is reported")


def text_with(root: Path, patch: str, scratch: Path) -> bytes:
    """The source of a package after a patch. The package stays as it is."""
    copy = scratch / "patched.cairo"
    copy.write_bytes((root / "src/lib.cairo").read_bytes())
    done = subprocess.run(["patch", "-s", str(copy)], input=patch, capture_output=True, text=True)
    require(done.returncode == 0, f"patch: {done}")
    return copy.read_bytes()


def check_build(t: Tests) -> None:
    """With --run, the compiler has to accept the common patch before the report offers it."""
    root = t.fresh()
    t.run(root, *ALL, says="not tried: nobody built this patch")
    before = json.loads(t.run(root, *ALL, "--json"))["together"]
    require(before["builds"] is None, "a patch that nobody built")
    forge, scarb = t.scratch / "saved-snforge", t.scratch / "scarb"
    forge.write_text("#!/bin/sh\nexec cat snfoundry_trace/gas-report.txt\n")
    scarb.write_text(SCARB.format(python=sys.executable))
    for path in forge, scarb:
        path.chmod(0o755)
    tools = {"SNFORGE": str(forge), "HC_SCARB": str(scarb)}
    good = json.loads(t.run(root, *ALL, "--run", "--json", BAD="", **tools))["together"]
    require(good["builds"] is True and good["patch"] == before["patch"], f"a patch that builds: {good}")
    bad = hashlib.sha256(text_with(root, before["patch"], t.scratch)).hexdigest()
    less = json.loads(t.run(root, *ALL, "--run", "--json", BAD=bad, **tools))["together"]
    out = [one["number"] for one in less["left_out"] if "does not build" in one["reason"]]
    require(less["builds"] is True and len(out) == 1, f"one suggestion less: {less['left_out']}")
    require(sorted(less["numbers"] + out) == before["numbers"], "another suggestion is gone")
    # A project that the compiler refuses without a patch says nothing about the patch.
    source = hashlib.sha256((root / "src/lib.cairo").read_bytes()).hexdigest()
    none = json.loads(t.run(root, *ALL, "--run", "--json", BAD=source, **tools))["together"]
    require(none["builds"] is None and none["patch"] == before["patch"], f"not known: {none}")
    print("test_advise: a common patch that does not build is not offered")


def check_damage(t: Tests) -> None:
    root = t.fresh()
    t.run(root / "Scarb.toml", code=ERROR, says="is not a directory")
    next((root / "snfoundry_trace").glob("*values.json")).unlink()
    t.run(root, code=UNKNOWN)
    t.run(root, "--allow-unknown")
    # Many entry points of one class have one reason.
    root = t.fresh()
    classes = [path for path in root.rglob("*.json") if "contract_class" in path.name]
    require(bool(classes), "the fixture has no class")
    for path in classes:
        path.unlink()
    text = t.run(root, code=UNKNOWN, says="cannot read class")
    lines = [row for row in text.split("\n") if row.startswith("unknown: ")]
    require(len(lines) == 1 and " more: cannot read class" in lines[0], f"one line for one reason: {lines}")
    require("--run" in json.loads(t.run(root, "--json", code=UNKNOWN))["next"], "no next step")
    # Foundry leaves this if the last call of a test goes to an address without a contract.
    root = t.fresh()
    trace = next((root / "snfoundry_trace").glob("*values.json"))
    value = json.loads(trace.read_text())
    value["nested_calls"], value["cairo_execution_info"] = [], None
    value["entry_point"].update(contract_name=None, class_hash=None, function_name=None)
    trace.write_text(json.dumps(value))
    t.run(root, code=UNKNOWN, says="in place of the test")
    root = t.fresh()
    trace = next((root / "snfoundry_trace").glob("*values.json"))
    trace.write_text(trace.read_text()[:-20])
    t.run(root, code=ERROR)
    # The traces can belong to another text than the file on the disk.
    root = t.fresh()
    source = root / "src/lib.cairo"
    source.write_text("// one more line\n" + source.read_text())
    os.utime(source, (2**32, 2**32))
    t.run(root, code=ERROR, says="stale-traces")
    # A copy of the directory has the traces of the original, with its paths.
    original, copy = t.fresh(), t.scratch / "a-copy"
    shutil.copytree(original, copy)
    for args in ([], ["--measure"]):
        t.run(copy, *args, code=ERROR, says=f"the saved traces belong to {original}")
    shutil.rmtree(original)
    t.run(copy, code=ERROR, says="stale-traces")
    print("test_advise: damaged input is unknown or an error")


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory(prefix="hc-advise-") as scratch:
        tests = Tests(sys.argv[1], sys.argv[2], Path(scratch).resolve())
        check_suggestions(tests)
        check_patches(tests)
        check_measure(tests)
        check_build(tests)
        check_damage(tests)


if __name__ == "__main__":
    main()
