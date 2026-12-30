#!/usr/bin/env python3
"""From the Cairo source of the OpenZeppelin ERC20 to the CASM of its optimized class, with one command.

`hc-check contract-source ... --original ...` compares the source with the optimized class, and that class with the original one. This
test asks it about the pinned class in `conformance/openzeppelin-erc20/` and the sources in `conformance/contract-source/openzeppelin/`
(docs/spec/24-source-to-sierra.md, section 24.8.5):

* The original and the optimized class are accepted at the same entry points, and the source of `transfer`, `approve`, `transfer_from`
  and `transferFrom` runs the summary in `spec/HairyCairoSpec/Calls/Erc20.lean`.
* One accepted entry point is enough for exit code 0, also if a broken class is compared with itself. `--require` asks for more.
* These are refused: another class on one side, a changed source, an optimized class of another contract, and entry points that are not
  listed, are exchanged or that the reader does not read.
* With `--runner`, finished runs of the optimized class from the runner of cairo-lang 2.22.0 meet all premises of the theorem. Lean checks
  that, so the theorem is not empty for this class. A changed source gives no such answer for the same run.
* Separately, `check_oz_bytes.py` uses the runner to check concrete constructor, name and symbol executions against their
  model on both images. These checks leave the source acceptance set unchanged.

Usage: python3 -I tools/check_source_calls.py EVIDENCE HC HC_ORACLE HC_HS HC_CHECK HC_OPT [--runner HOST_RUN]

EVIDENCE is a folder that `tools/check_openzeppelin.py --keep` wrote. `make test-openzeppelin` runs both.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_class_binding import fixture_root  # noqa: E402
import check_contract_class as host  # noqa: E402
from check_contract_source import ZEPPELIN_CHANGES, rewritten, zeppelin  # noqa: E402
from check_property import CLASS, RELEASE, certify, require, run  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
ACCEPTED = {"transfer", "approve", "transfer_from", "transferFrom", "total_supply", "totalSupply", "balance_of", "balanceOf", "allowance",
            "decimals", "owner", "transfer_ownership", "transferOwnership", "renounce_ownership", "renounceOwnership", "upgrade"}
SUMMARIES = {name: f"HairyCairoSpec.Calls.Erc20.{program}" for name, program in (
    ("transfer", "transfer"), ("approve", "approve"), ("transfer_from", "transferFrom"), ("transferFrom", "transferFrom"))}
CARRY = "HairyCairoChecker.V1.Contract.Link.carry"
FILES = ("sierra", "casm", "cert", "costs")
GAS = 10**7
# After the constructor, which gives 1000 to account 12: the call, and how it ends.
RUNS = [(("transfer", [99, 30, 0], GAS), "returned"), (("transfer", [99, 5000, 0], GAS), "panicked"),
        (("transfer", [99, 30], GAS), "panicked"), (("transfer", [99, 30, 0], 10500), "panicked"),
        (("approve", [12, 500, 0], GAS), "returned"), (("transfer_from", [12, 99, 100, 0], GAS), "returned"),
        (("transferFrom", [12, 99, 100, 0], GAS), "returned")]
CONSTRUCTOR = ("constructor", [0, 362025277806, 5, 0, 5524302, 3, 1000, 0, 12, 12], GAS)


class Command:
    """`hc-check contract-source`, with files that `hc certify` wrote."""

    def __init__(self, checker: str, work: Path) -> None:
        self.checker, self.work, self.count = checker, work, 0

    def tables(self, folder: Path) -> dict:
        table = json.loads((folder / "class-entries.json").read_text())
        require(table["l1_handler"] == [], "this class has no L1 handler, and `hc certify` has to say so")
        return table

    def files(self, folder: Path, entries: dict | None = None) -> list:
        self.count += 1
        table = self.work / f"entries{self.count}.json"
        table.write_text(json.dumps(entries or self.tables(folder)))
        return [*(folder / f"{name}.json" for name in FILES), table]

    def start(self, source, files: list, *more) -> subprocess.CompletedProcess:
        command = [self.checker, "contract-source", source.path, *files, *source.options(), *more, "--json"]
        return subprocess.run([str(x) for x in command], capture_output=True, text=True)

    def ask(self, source, files: list, *more) -> tuple:
        """The answer, and the names of the accepted entry points."""
        done = self.start(source, files, *more)
        require(done.returncode in (0, 1) and not done.stderr, f"contract-source failed: {done.stderr[-2000:]}")
        answer = json.loads(done.stdout)
        accepted = {row["name"] for row in answer["entries"] if row["result"] == "accepted"}
        require((answer["result"] == "accepted") == bool(accepted) == (done.returncode == 0), "the answer does not fit its rows")
        found = {row["name"]: row["summary"] for row in answer["entries"] if "summary" in row}
        require(found == {name: x for name, x in SUMMARIES.items() if name in accepted}, f"other summaries: {found}")
        require(("original" in answer) == ("--original" in more), "the answer does not say whether it compared with the original")
        require(("properties" in answer) == bool(accepted), "a refused answer speaks about properties, or an accepted one does not")
        return answer, accepted


def itself(folder: Path) -> list:
    """The option for a class that is its own original."""
    return ["--original", *(folder / f"{name}.json" for name in ("sierra", "costs", "signatures"))]


def original(folder: Path, signatures: Path) -> list:
    """The option for the original program in the evidence `folder`, for the class whose evidence has `signatures`."""
    return ["--original", folder / "original.sierra.json", folder / "original.costs.json", signatures / "signatures.json"]


def commands(command: Command, options, env: dict, keep: Path, work: Path) -> None:
    source, same, better = zeppelin(), keep / "original", keep / "optimized"
    files = command.files(better)
    require((same / "sierra.json").read_bytes() != (better / "sierra.json").read_bytes(), "the optimizer changed nothing")

    # The class of the official compiler, the optimized class, and both options together.
    _, first = command.ask(source, command.files(same))
    alone, second = command.ask(source, files)
    both, third = command.ask(source, files, *original(better, better))
    require(first == second == third == ACCEPTED, f"accepted: {sorted(first)}, {sorted(second)}, {sorted(third)}")
    require(both["original"]["result"] == "accepted" and both["original"]["theorem"].endswith("Optimized.Valid.sound"), "no comparison")
    require(both["properties"]["theorem"] == CARRY, "the answer names another theorem")
    require({k: v for k, v in both.items() if k != "original"} == alone, "the comparison changes the rest of the answer")
    crossed, fourth = command.ask(source, files, *original(better, better), "--official", *command.files(same))
    require(fourth == ACCEPTED and crossed["cross_check"]["ran"] and crossed["original"]["result"] == "accepted", "not with both options")
    print(f"the optimized class: {len(ACCEPTED)} of {len(both['entries'])} entry points are accepted from the source, as for the original class")

    def refused(what: str, wrong: set, source, files: list, *more, reason: str | dict) -> None:
        """`reason` is a part of the reason in each row, or a part for some rows and, under the name `None`, for the others."""
        answer, accepted = command.ask(source, files, *more)
        require(accepted == ACCEPTED - wrong, f"{what}: accepted {sorted(accepted)}")
        parts = reason if isinstance(reason, dict) else {None: reason}
        why = {row["name"]: row.get("reason", "") for row in answer["entries"] if row["name"] in wrong}
        require(why.keys() == wrong and all(parts.get(name, parts[None]) in x for name, x in why.items()), f"{what}: refused for another reason: {why}")
        require(all("premises" not in row and "summary" not in row for row in answer["entries"] if row["result"] != "accepted"),
                f"{what}: a refused row makes a claim")
        cases.append(what)
    cases: list = []
    everything, moves = ACCEPTED, {"transfer", "transfer_from", "transferFrom"}
    comparison = "comparison with the original program: "

    # Another class on one side. The broken classes have a balance check the wrong way round, or no event.
    broken = keep / "subtraction"
    refused("a broken class", moves, source, command.files(broken), reason="sierra: ")
    refused("a broken class as a successor of the original", everything, source, command.files(broken), *original(better, broken),
            reason={None: comparison + "OBL-IMPROVE", **dict.fromkeys(moves, "sierra: ")})
    refused("a broken class as its own original", moves, source, command.files(broken), *itself(broken), reason="sierra: ")
    refused("the optimized class and a broken original", everything, source, files, *original(broken, better), reason=comparison)
    silent = moves | {"approve", "transfer_ownership", "transferOwnership", "renounce_ownership", "renounceOwnership", "upgrade"}
    refused("a class without events", silent, source, command.files(keep / "event"), reason="sierra: ")
    refused("the optimized class, and a broken class for the official one", moves, source, files, *original(better, better), "--official",
            *command.files(broken), reason="cross-check")
    mixed = [same / "sierra.json", *files[1:]]
    answer, accepted = command.ask(source, mixed)
    require(not accepted and "OBL-COST-BIND" in answer["reason"], "accepted the CASM of one class with the Sierra of another")
    answer, _ = command.ask(source, mixed, *original(better, better))
    require(answer["original"]["result"] == "not-run" and "reason" not in answer["original"], "an earlier error counts as a comparison")
    refused("the costs of another program", everything, source, files, "--original", better / "original.sierra.json", better / "costs.json",
            better / "signatures.json", reason=comparison)

    # A changed source. What the change does not touch stays accepted.
    for at, (case, (pairs, wrong)) in enumerate(ZEPPELIN_CHANGES.items()):
        refused(case, wrong, rewritten(source, pairs, work / f"source{at}"), files, *original(better, better), reason="sierra: ")

    # The optimized class of another contract, as its own successor and as one of this original.
    old, other = fixture_root(RELEASE) / f"{CLASS}.contract_class.json", work / "other.contract_class.json"
    run([options.hc, "optimize", "--contract", old, "-o", work / "bundle"], env)
    run([options.oracle, "class-repack", "--pass-gas", "--compute", old, work / "bundle/program.sierra.json", "-o", other], env)
    stranger = certify(options.hc, other, old, work / "other", env)
    theirs = command.files(stranger)
    for what, more in (("another contract", original(stranger, stranger)), ("another contract as a successor", original(better, stranger))):
        answer, accepted = command.ask(source, theirs, *more)
        why = {row["name"]: row.get("reason", "") for row in answer["entries"] if row["name"] in SUMMARIES}
        require(why.keys() == SUMMARIES.keys() and all(x.startswith(("sierra: ", "class: ")) for x in why.values()), f"{what}: other reasons: {why}")
        cases.append(what)
    require(not accepted and answer["original"]["result"] == "refused", "another contract is a successor of this one")

    # Entry points.
    tables = command.tables(better)
    selector = {row["name"]: row["selector"] for row in both["entries"] if row["kind"] == "external"}
    where = {row[0]: row for row in tables["external"]}

    def table(change: dict) -> list:
        rows = [change.get(row[0], row) for row in tables["external"]]
        return command.files(better, dict(tables, external=[row for row in rows if row]))
    refused("`transfer` is not listed", {"transfer"}, source, table({selector["transfer"]: None}), reason="no entry point with this selector")
    a, b = selector["transfer"], selector["approve"]
    refused("two entry points exchanged", {"transfer", "approve"}, source, table({a: [a, *where[b][1:]], b: [b, *where[a][1:]]}), reason="sierra: ")
    [extra] = [row for row in both["entries"] if row["name"] == "name"]
    require(extra["result"] == "refused" and "summary" not in extra, "`name` is accepted")
    unknown = str(int(a) + 1)
    answer, accepted = command.ask(source, table({a: [unknown, *where[a][1:]]}))
    require("transfer" not in accepted and {"kind": "external", "selector": unknown} in answer["not_in_source"], "an unknown entry point is not named")

    # The exit code for the entry points that somebody needs. `name` is refused, and nothing has the name `transfers`.
    def needs(files: list, *names: str) -> tuple:
        done = command.start(source, files, *(x for name in names for x in ("--require", name)))
        answer = json.loads(done.stdout)
        require(answer["required"] == list(names) and ("properties" in answer) == (done.returncode == 0), "the answer forgets what is required")
        return done.returncode, answer["result"], answer.get("reason")
    require(needs(files, "transfer", "approve") == (0, "accepted", None), "refused what is accepted")
    require(needs(command.files(broken), "approve") == (0, "accepted", None), "refused what is accepted for a broken class")
    for names, some, bad in ((("approve", "transfer"), command.files(broken), "transfer"), (("name", "transfer", "transfers"), files, "name, transfers")):
        require(needs(some, *names) == (1, "refused", f"required and not accepted: {bad}"), f"accepted without {bad}")

    # Options that do not fit.
    for more in (["--original", better / "original.sierra.json"], [*original(better, better), *original(better, better)], ["--require"],
                 ["--at", source.at]):
        done = command.start(source, files, *more)
        require(done.returncode == 2 and not done.stdout, "accepted wrong options")
    print(f"{len(cases)} changes are refused at the right entry points: {', '.join(cases)}")


def runs(options, keep: Path, work: Path) -> None:
    """Finished runs of the optimized class, with the property of the source."""
    from check_openzeppelin import with_names
    from check_oz_bytes import check as check_bytes
    from starknet_host_script import Runner
    better, source = keep / "optimized", zeppelin()
    os.environ.setdefault("HC_CORELIB", str(Path.home() / ".cache/hairy-cairo/cairo-2.22.0/corelib/src"))
    run(["lake", "build", "--wfail", "HairyCairoChecker:shared"], dict(os.environ), ROOT / "checker")
    named = with_names(keep / "optimized.contract_class.json", better / "sierra.json", work / "named.contract_class.json")
    job = {name: str(better / f"{name}.json") for name in FILES} | json.loads((better / "class-entries.json").read_text())
    replays, _ = host.runs(SimpleNamespace(runner=options.runner.resolve()), named, job, work, [CONSTRUCTOR, *(call for call, _ in RUNS)])

    def with_source(source, replay: tuple) -> tuple:
        return replay[0], dict(replay[1], source=dict(contract=source.contract, files=[[m, str(path)] for m, path in source.files()]))
    # The constructor is outside the theorem, but the other calls need its writes.
    good = [with_source(source, x) for x in replays[1:]]
    pairs, _ = ZEPPELIN_CHANGES["another caller"]
    changed = with_source(rewritten(source, pairs, work / "changed"), replays[1])
    answers = host.lean([*good, changed], work, "runs")
    for ((name, _, _), ending), (label, answer) in zip(RUNS, answers, strict=False):
        require(answer["ok"], f"run {label}: {answer.get('reason')}")
        call = answer["call"]
        require(call["summary"] == SUMMARIES[name] and call["returned"] == (ending == "returned"), f"run {label}: another call: {call}")
        print(f"run {label}: {ending}, {call['exchanges']} requests, all premises hold")
    _, last = answers[-1]
    require(not last["ok"] and "sierra: " in last["reason"], f"a changed source has a property for this run: {last}")
    check_bytes(Runner(options.runner.resolve(), work), keep, work)


def check(options, env: dict, keep: Path) -> None:
    with tempfile.TemporaryDirectory(prefix="hc-source-calls.") as scratch:
        work = Path(scratch)
        commands(Command(options.check, work), options, env, keep, work)
        if options.runner:
            runs(options, keep, work)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("evidence", "hc", "oracle", "hs", "check", "opt"):
        parser.add_argument(name, type=lambda text: str(Path(text).resolve()))
    parser.add_argument("--runner", type=Path)
    options = parser.parse_args()
    env = dict(os.environ, HC_ORACLE=options.oracle, HC_HS=options.hs, HC_CHECK=options.check, HC_OPT=options.opt)
    check(options, env, Path(options.evidence))


if __name__ == "__main__":
    main()
