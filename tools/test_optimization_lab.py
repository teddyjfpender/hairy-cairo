"""Tests `hc rule` and `hc optimize --pattern` on `conformance/rules`.

The samples have one good rule, one that is wrong, one that is dearer, and two that are right but
have no proof. The lab has to tell them apart, find the smallest counterexample, and never let an
unproved use into a program. Changed programs must be refused by the checker itself.

Usage: python3 -I tools/test_optimization_lab.py --hc HC --hc-oracle ORACLE --hc-check CHECK
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, envelope  # noqa: E402

RULES = REPO / "conformance" / "rules"
# For each sample: proved, wrong, dearer, and pieces of its report.
SAMPLES = {
    "same-divmod": (True, False, False, ["never more gas, for all inputs, until the old code runs out of gas"]),
    "swapped-sub": (False, True, False, ["The smallest found: a = 1, b = 0", "before (0, 1), after (1, 255)"]),
    "doubled": (False, False, True, ["dearer with a = 0"]),
    "undone-add": (False, False, False, ["equal results", "a law for this equation"]),
    "negated-match": (False, False, False, ["equal results", "a law for this equation"]),
}
# Text of a rule file, and what the message must say.
BROKEN = [
    ("find u8_eq(a, b)\nthen 0()", "line 1"),
    ("rule x\nfind u8_eq(a, b)\nthen 0(c)", "c"),
    ("rule x\nfind u8_eq(a, b)\nwhen a <\nthen 0()", "line 3"),
    ("rule x\nfind u8_eq(a, b)", "x"),
    ("rule refund\nfind u8_eq(a, b)\nthen 0()", "the name refund is taken"),
]


class Failed(Exception):
    pass


def require(good: bool, why: str) -> None:
    if not good:
        raise Failed(why)


class Lab:
    def __init__(self, args: argparse.Namespace, work: Path) -> None:
        self.hc, self.oracle, self.check = args.hc, args.hc_oracle, args.hc_check
        self.work = work
        self.program = work / "lab.sierra.json"
        self.run([self.oracle, "compile", RULES / "lab.cairo", "-o", self.program])
        doc = json.loads(self.program.read_text())
        main = next(f for f in doc["funcs"] if f["id"]["debug_name"].endswith("::main"))
        self.entries = work / "lab.entries.json"
        self.entries.write_text(json.dumps({str(main["entry_point"]): 1_000_000}))

    def run(self, cmd: list[object], code: int = 0) -> subprocess.CompletedProcess[str]:
        env = {**os.environ, "HC_ORACLE": str(self.oracle), "HC_CHECK": str(self.check)}
        done = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, check=False, env=env)
        name = " ".join(str(c) for c in cmd[:3])
        require(done.returncode == code, f"{name}: exit {done.returncode}, expected {code}\n{done.stderr[-2000:]}")
        return done

    def rule(self, *args: object, code: int = 0) -> tuple[str, list[dict]]:
        out = self.work / "report.json"
        done = self.run([self.hc, "rule", *args, "--on", self.program, "--report", out], code)
        printed = done.stdout if "--json" in args else out.read_text()
        return done.stdout, envelope(printed, "rule", code, out)["reports"]

    def optimize(self, out: str, *args: object, code: int = 0) -> subprocess.CompletedProcess[str]:
        return self.run([self.hc, "optimize", "--json", self.program, "-o", self.work / out, "--contract",
                         "--entry-costs", self.entries, *args], code)

    def improves(self, old: Path, new: Path, refused: str | None) -> None:
        tables = []
        for path, entries in ((old, self.entries), (new, self.work / "all" / "program.entries.json")):
            table = path.with_suffix(".charges.json")
            self.run([self.oracle, "gas-costs", path, "--entry-costs", entries, "-o", table])
            tables.append(table)
        done = self.run([self.check, "sierra-improves", old, new, *tables], 0 if refused is None else 1)
        require(refused is None or refused in done.stderr, f"unexpected reason: {done.stderr}")


def samples(lab: Lab) -> None:
    """The verdict about each sample, and the exit status."""
    text, reports = lab.rule(RULES / "samples.rules", code=1)
    require([r["rule"] for r in reports] == list(SAMPLES), "unexpected rules")
    for report in reports:
        name = report["rule"]
        proved, wrong, dearer, says = SAMPLES[name]
        require(report["uses"] == 1 and len(report["kinds"]) == 1, f"{name}: expected one use")
        kind = report["kinds"][0]
        got = kind["proved"], kind["wrong"], kind["dearer"]
        require(got == (proved, wrong, dearer), f"{name}: proved, wrong, dearer are {got}")
        notes = "\n".join(n["text"] for n in kind["notes"])
        for piece in says:
            require(piece in notes and piece in text, f"{name}: no `{piece}` in\n{notes}")
        # Only a verdict of the checker may be called proved.
        words = {n["basis"] for r in (kind, *report["whole_programs"]) for n in r["notes"]}
        require(proved == ("proved" in words), f"{name}: the word `proved` in {words}")


def patterns(lab: Lab) -> None:
    """A rule file can be used at once, and only proved uses stay."""
    file = RULES / "samples.rules"
    report = json.loads(lab.optimize("all", "--rules", "none", "--pattern", file).stdout)
    require(set(report["rewrites"]) - {"traces"} == {"same-divmod"}, f"unexpected rewrites {report['rewrites']}")
    bundle = lab.work / "all"
    verify = [lab.hc, "verify", bundle, "--against", lab.program, "--contract", "--entry-costs", lab.entries]
    lab.run([*verify, "--rules", "none", "--pattern", file])
    done = lab.run([*verify, "--rules", "none"], 1)
    require("bundle" in done.stderr or "missing" in done.stderr or "different" in done.stderr, done.stderr)
    lab.optimize("dearer", "--pattern", file, "--allow-dearer", code=2)


def forgeries(lab: Lab) -> int:
    """Change the accepted program, or the original, so that the reuse is wrong."""
    new = json.loads((lab.work / "all" / "program.sierra.json").read_text())
    old = json.loads(lab.program.read_text())
    lab.improves(lab.program, lab.work / "all" / "program.sierra.json", None)

    def named(doc: dict, generic: str) -> list[dict]:
        ids = {d["id"]["id"] for d in doc["libfunc_declarations"] if d["long_id"]["generic_id"] == generic}
        rows = (s.get("Invocation") for s in doc["statements"])
        return [r for r in rows if r and r["libfunc_id"]["id"] in ids]

    def swap(doc: dict) -> None:
        """The quotient takes the place of the remainder."""
        row = named(doc, "u32_safe_divmod")[0]["branches"][0]["results"]
        row[1], row[2] = row[2], row[1]

    count = 0
    edits: list[tuple[str, dict, Callable[[dict], None], bool]] = [
        ("swapped results", new, swap, False), ("swapped results before", old, swap, True)]
    for name, doc, edit, before in edits:
        changed = json.loads(json.dumps(doc))
        edit(changed)
        path = lab.work / f"forged-{count}.sierra.json"
        path.write_text(json.dumps(changed))
        pair = (path, lab.work / "all" / "program.sierra.json") if before else (lab.program, path)
        try:
            lab.improves(*pair, "rejected: OBL-IMPROVE")
        except Failed as why:
            raise Failed(f"{name}: {why}") from None
        count += 1
    return count


def library(lab: Lab) -> None:
    """The shipped rules by name, and the search for candidates."""
    _, [again] = lab.rule("again", "--json")
    require(again["uses"] == 1 and again["kinds"][0]["proved"], "`again` misses the second division")
    # One of the two is where paths join, and refunds follow both.
    text, [known] = lab.rule("known")
    require(known["uses"] == 2 and "2 of 2 uses accepted together" in text, "`known` misses a conversion")
    text, [mined] = lab.rule("--mine")
    found = {c["candidate"]: c for c in mined["candidates"]}
    want = "u32_safe_divmod again on the same operands"
    require(want in found and want in text, f"the search misses it: {sorted(found)}")
    rule = lab.work / "mined.rules"
    rule.write_text(found[want]["rule"] + "\n")
    _, [report] = lab.rule(rule)
    require(report["uses"] == 1 and report["kinds"][0]["proved"], "the mined rule does not work")


def broken(lab: Lab) -> None:
    for i, (text, says) in enumerate(BROKEN):
        file = lab.work / f"broken-{i}.rules"
        file.write_text(text + "\n")
        done = lab.run([lab.hc, "rule", file, "--on", lab.program], 2)
        require(says in done.stderr, f"{text!r}: no `{says}` in {done.stderr}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("hc", "hc-oracle", "hc-check"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    args = parser.parse_args()
    for name in ("hc", "hc_oracle", "hc_check"):
        setattr(args, name, getattr(args, name).resolve(strict=True))
    with tempfile.TemporaryDirectory(prefix="hc-lab-") as tmp:
        lab = Lab(args, Path(tmp))
        try:
            samples(lab)
            patterns(lab)
            forged = forgeries(lab)
            library(lab)
            broken(lab)
        except Failed as why:
            print(f"optimization lab: {why}", file=sys.stderr)
            return 1
    print(f"Optimization lab: {len(SAMPLES)} sample rules judged as expected, {forged} forged uses "
          f"and {len(BROKEN)} malformed files refused.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
