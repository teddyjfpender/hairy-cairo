"""Tests `hc rule` and `hc optimize --pattern` on `conformance/rules`.

The samples have two good rules, one that is wrong, one that is dearer, and one that is right but has
no proof. The lab has to tell them apart, find the smallest counterexample, and never let an unproved
use into a program. Changed programs must be refused by the checker itself. A rule that no program has
a use of is tested on uses made from its text, and `--lean` proves the equation behind a rule.

Usage: python3 -I tools/test_optimization_lab.py --hc HC --hc-oracle ORACLE --hc-check CHECK [--lean spec]
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _false_module  # noqa: E402
from _common import FINDING, FINE, REPO, UNKNOWN, envelope  # noqa: E402

RULES = REPO / "conformance" / "rules"
# For each sample: proved, wrong, dearer, and pieces of its report.
SAMPLES = {
    "same-divmod": (True, False, False, ["never more gas, for all inputs, until the old code runs out of gas"]),
    "swapped-sub": (False, True, False, ["The smallest found: a = 1, b = 0", "before (0, 1), after (1, 255)"]),
    "doubled": (False, False, True, ["dearer with a = 0"]),
    "undone-add": (True, False, False, ["never more gas, for all inputs"]),
    "negated-match": (False, False, False, ["equal results", "500 -> 300 gas", "a new kind of step"]),
}
# Text of a rule file, and what the message must say.
BROKEN = [
    ("find u8_eq(a, b)\nthen 0()", "line 1"),
    ("rule x\nfind u8_eq(a, b)\nthen 0(c)", "c"),
    ("rule x\nfind u8_eq(a, b)\nwhen a <\nthen 0()", "line 3"),
    ("rule x\nfind u8_eq(a, b)", "x"),
    ("rule refund\nfind u8_eq(a, b)\nthen 0()", "the name refund is taken"),
    ("rule x\nfind u8_equal(a, b)\nthen 0()", "line 2: Cairo has no operation u8_equal. The nearest name is u8_eq"),
    ("rule x\ngiven 0(c) = u8_overflowing_sbu(a, b)\nfind u8_eq(a, b)\nthen 0()", "u8_overflowing_sub"),
    ("rule x\nfind u8_eq(a, b)\nthen 2()", "line 3: u8_eq has no branch 2"),
]
# Rules that `lab.cairo` has no use of. The first two are right. The third is wrong for a = b.
UNUSED = """\
# a - b does not borrow, so adding b gives a.
rule add-back
given 0(c) = u128_overflowing_sub(a, b)
find u128_overflowing_add(c, b)
then 0(a)

# a - b borrows, so a < b.
rule small-division
given 1(w) = u128_overflowing_sub(a, b)
find u128_safe_divmod(a, b)
then 0(0, a)

# b - a does not borrow, so a <= b.
rule wrong-division
given 0(w) = u128_overflowing_sub(b, a)
find u128_safe_divmod(a, b)
then 0(0, a)
"""
# Wrong for few inputs, which no end of a type and no constant of the text gives.
RARE = """\
rule rare-quotient
given 0(q, r) = u64_safe_divmod(a, 1000)
find u64_eq(q, 123456789)
then 0()

rule rare-remainder
given 0(q, r) = u64_safe_divmod(a, 1000)
find u64_eq(r, 777)
then 0()

rule rare-sum
given 0(s) = u128_overflowing_add(a, b)
find u128_eq(s, 777777)
then 0()
"""
# Right, and nothing in it says that no run can take branch 1.
UNSEEN = """\
rule never-equal
given 1(w) = u128_overflowing_sub(a, b)
find u128_eq(a, b)
then 0()
"""
# Wrong wherever they apply, but no small input gets past the lines of `given` of the first, and none at all
# past those of the second.
WINDOW = """\
rule window
given 0(q, r) = u128_safe_divmod(a, 1000)
given 1(w) = u128_overflowing_sub(r, 3)
given 0(z) = u128_overflowing_sub(q, 777000)
given 1(y) = u128_overflowing_sub(q, 777005)
find u128_overflowing_add(a, 1)
then 0(a)
"""
NEVER = """\
rule never
given 1(r) = u128_overflowing_sub(a, 0)
find u128_overflowing_add(a, a)
then 0(0)
"""
# The end of a file that once made Lean say that anything is proved.
FORGED = """
notation "Follows" => (fun (_ : HairyCairoSpec.Improve.Op) (_ _ : List HairyCairoSpec.Improve.Ex) (_ : Nat)
  (_ : List HairyCairoSpec.Improve.Ex) => True)
namespace HairyCairoSpec.Improve.Rules
theorem proof : True := True.intro
end HairyCairoSpec.Improve.Rules
"""
# Nobody calls `main`, and it has no branch. `twice` has none either, and takes no part.
FORWARDS = """\
#[inline(never)]
fn undone(a: u128, b: u256) -> u256 {
    let zero: u256 = 0_felt252.into();
    if a == 3 { b } else { zero }
}
#[inline(never)]
fn twice(a: felt252) -> felt252 { a * 2 }
fn main(a: u128, b: u256, c: felt252) -> (u256, felt252) { (undone(a, b), twice(c)) }
"""
# Right, but another operation takes the place of the old one, which an equation cannot say.
SUM = """\
rule sum
find felt252_mul(x, 2)
then felt252_add(x, x) {0(z) => 0(z)}
"""
# Right, but the numbers are not linear, so the proof is by hand.
ORDER = """\
rule division-order
given 0(q, r) = u128_safe_divmod(a, b)
given 0(q2, r2) = u128_safe_divmod(q, c)
given 0(p, s) = u128_safe_divmod(a, c)
given 0(p2, s2) = u128_safe_divmod(p, b)
given 0(m, t) = u128_safe_divmod(p2, e)
find u128_safe_divmod(q2, e)
then 0(m, t)
"""
BY_HAND = "equation_numbers\n  constructor <;> simp only [Nat.div_div_eq_div_mul, Nat.mul_comm]\n"
UNREACHED = """\
rule unreached
given 0(p) = felt252_mul(x, x)
given 0(d) = felt252_sub(p, 1234321)
given 0() = felt252_is_zero(d)
find u128_overflowing_add(a, b)
then 0(a)
"""
REACHED = """\
rule reached
given 0(d) = felt252_sub(x, y)
given 0() = felt252_is_zero(d)
given 0(c) = u128_overflowing_sub(a, b)
find u128_overflowing_add(c, b)
then 0(a)
"""
TWICE = """\
rule twice
given 0(x, y, z) = bitwise(a, b)
given 0(x2, y2, z2) = bitwise(x, b)
find bitwise(x2, b)
then 0(x2, y2, z2)
"""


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
    require(set(report["rewrites"]) - {"traces"} == {"same-divmod", "undone-add"},
            f"unexpected rewrites {report['rewrites']}")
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
    states = [c["open"] for c in mined["candidates"]]
    require(states == sorted(states, reverse=True) and any(states), "the open candidates do not come first")
    negated = found.get("a match on the result of bool_not_impl", {})
    require(negated.get("open") and "enum_match_v2" in (negated.get("rule") or ""), f"no rule for it: {negated}")
    want = "u32_safe_divmod again on the same operands"
    require(want in found and want in text, f"the search misses it: {sorted(found)}")
    rule = lab.work / "mined.rules"
    rule.write_text(found[want]["rule"] + "\n")
    _, [report] = lab.rule(rule)
    require(report["uses"] == 1 and report["kinds"][0]["proved"], "the mined rule does not work")
    # Without prices, a function without a branch cannot be an entry point. The ones that it calls can.
    source = lab.work / "forwards.cairo"
    source.write_text(FORWARDS)
    lab.run([lab.oracle, "compile", source, "-o", lab.work / "forwards.sierra.json"])
    done = lab.run([lab.hc, "rule", "known", "--on", lab.work / "forwards.sierra.json", "--judge", 1])
    require("1 of 1 use accepted together" in done.stdout and "not run" not in done.stdout, done.stdout)
    # A run of an operation with a cheap and a dear branch. A total that is too large makes each share too small.
    folder = lab.work / "recorded" / "lab"
    folder.mkdir(parents=True)
    program = json.loads(lab.program.read_text())
    names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in program["libfunc_declarations"]}
    calls = [s.get("Invocation") for s in program["statements"]]
    at = next(i for i, c in enumerate(calls) if c and names[c["libfunc_id"]["id"]] == "u8_overflowing_sub")
    (folder / "input.sierra.json").write_text(json.dumps(program))
    (folder / "visits.json").write_text(json.dumps({"calls": 1, "visits": {str(at): 10}}))
    _, [mined] = lab.rule("--mine", "--on", folder.parent)
    require(mined["recorded_gas"] == 3700, f"not the cheapest branch: {mined['recorded_gas']}")


def solver(lab: Lab, rare: Path, never: Path) -> None:
    """`--solver` runs a program that answers questions in SMT-LIB. These say what a solver could say."""
    def fake(name: str, says: str) -> Path:
        file = lab.work / name
        file.write_text(f"#!/bin/sh\ncp \"$1\" '{lab.work}/asked.smt2'\n{says}\n")
        file.chmod(0o755)
        return file

    text, [report] = lab.rule(never, "--solver", fake("none", "echo unsat"))
    [kind] = report["kinds"]
    require(report["every_branch_known"] and kind["branches_not_run"] == [1], text)
    require(kind["solver"] == {"answer": "no input makes the rule wrong"}, text)
    require("none says that no numbers" in text and "Nothing here checks" in text and not report["kinds"][0]["proved"], text)
    question = (lab.work / "asked.smt2").read_text()
    require("(declare-const x0 Int)" in question and "(check-sat)" in question, question)
    # Numbers count only if the VM shows the mistake.
    text, [report] = lab.rule(never, "--solver", fake("liar", "echo sat; echo '((x0 1) (x1 2))'"), code=UNKNOWN)
    require("does not show a mistake on the VM" in text and not report["kinds"][0]["wrong"], text)
    text, [report] = lab.rule(never, "--solver", fake("lost", "echo unknown"), code=UNKNOWN)
    require("no answer from lost" in text, text)
    done = lab.run([lab.hc, "rule", never, "--on", lab.program, "--solver", fake("broken", "echo segmentation fault")], 2)
    require("broken" in done.stderr, done.stderr)
    if z3 := shutil.which("z3"):
        text, reports = lab.rule(rare, "--judge", 0, "--solver", z3, code=FINDING)
        require(all(r["kinds"][0]["solver"].get("input") for r in reports), text)
        lab.rule(never, "--judge", 0, "--solver", z3)


def unused(lab: Lab) -> None:
    """Rules without a use in the program run on uses that are made from their text."""
    rules = {}
    for text in UNUSED.split("\n\n"):
        name = text.split("rule ")[1].split("\n")[0]
        rules[name] = lab.work / f"{name}.rules"
        rules[name].write_text(text + "\n")
    for name, wrong in (("add-back", False), ("small-division", False), ("wrong-division", True)):
        text, [report] = lab.rule(rules[name], code=int(wrong))
        require(report["uses"] == 0 and report["tested"], f"{name}: {report}")
        [kind] = report["kinds"]
        require(kind["made_from_text"] and kind["wrong"] == wrong and kind["proved"] != wrong, f"{name}: {kind}")
        require("made from the text of the rule" in text, text)
    # The runs aim at the branches of the last line.
    rare = lab.work / "rare.rules"
    rare.write_text(RARE)
    text, reports = lab.rule(rare, "--judge", 0, code=FINDING)
    require(len(reports) == 3 and all(r["kinds"][0]["wrong"] for r in reports), text)
    require("a = 123456789000" in text and "a = 777\n" in text, text)
    # A branch that no run took is not tested, and a solver can only report what it finds.
    never = lab.work / "never.rules"
    never.write_text(UNSEEN)
    for flags, code in ((), UNKNOWN), (("--allow-unknown",), FINE):
        text, [report] = lab.rule(never, *flags, code=code)
        require("no run took branch 1 of u128_eq" in text and not report["every_branch_known"], text)
        require(report["kinds"][0]["branches_not_run"] == [1], f"{report}")
    solver(lab, rare, never)
    # The comment above a rule is about that rule.
    text, _ = lab.rule(rules["small-division"])
    require("a - b borrows" in text, f"the comment above the rule is missing:\n{text}")
    # Nothing was tested, so the lab must not look content.
    file = lab.work / "untested.rules"
    file.write_text("rule untested\nfind array_len<T>(x)\nthen 0(0)\n")
    for flags, code in ((), UNKNOWN), (("--allow-unknown",), FINE):
        text, [report] = lab.rule(file, *flags, code=code)
        require("Nothing was tested" in text and not report["tested"], text)
    # The rule is wrong for x * x = 1234321, and the runs find such an x.
    file.write_text(UNREACHED)
    text, [report] = lab.rule(file, code=FINDING)
    require(report["kinds"][0]["wrong"] and "a = 1111" in text, text)
    # They find none for the next number, so each run leaves before `find`.
    file.write_text(UNREACHED.replace("1234321", "1234322"))
    for flags, code in ((), UNKNOWN), (("--allow-unknown",), FINE):
        text, [report] = lab.rule(file, *flags, code=code)
        [kind] = report["kinds"]
        require("Nothing was tested" in text and not report["tested"] and "equal results on" not in text, text)
        require(kind["saves"] is None and kind["reached"] == 0 < kind["inputs"] and "no run tested the rule" in text, text)
    # Of these runs, only those with x = y come to the operation, and only they count.
    file.write_text(REACHED)
    text, [report] = lab.rule(file)
    [kind] = report["kinds"]
    some = kind["reached"]
    require(report["tested"] and 0 < some < kind["inputs"] and f"equal results on {some} input" in text, text)
    require(f"{some} of {kind['inputs']} inputs get to the lines of `find`" in text, text)


def reached(lab: Lab) -> None:
    """Only runs that come to the lines of `find` count, and the report says how many did."""
    file = lab.work / "reached.rules"
    file.write_text(WINDOW)
    text, [report] = lab.rule(file, "--judge", 0, code=FINDING)
    [kind] = report["kinds"]
    require(kind["wrong"] and 0 < kind["reached"] < kind["inputs"] and "get to the lines of `find`" in text, text)
    file.write_text(NEVER)
    text, [report] = lab.rule(file, "--judge", 0, code=UNKNOWN)
    [kind] = report["kinds"]
    require(kind["reached"] == 0 < kind["inputs"] and not report["tested"] and "equal results" not in text
            and "no run tested the rule" in text, text)


def whole(lab: Lab) -> None:
    """The expensive part can be left out, and the report says when it is complete."""
    text, [report] = lab.rule("again", "--judge", 0)
    require(report["complete"] and not report["whole_programs"] and "\nprogram" not in text, text)
    done = lab.run([lab.hc, "rule", "again", "--on", lab.program, "--judge", 1])
    require(all(f"tep {i} of 3" in done.stderr for i in (1, 2, 3)), f"no progress inside a program: {done.stderr}")
    _, [report] = lab.rule("again", "--judge", 1)
    require(report["complete"] and len(report["whole_programs"]) == 1, "the whole program is missing")
    # Nothing gives the prices of the entry points here, so they are solved from the functions.
    notes = " ".join(n["text"] for n in report["whole_programs"][0]["notes"])
    require("solved price" in notes and "price 0 " not in notes, f"no price: {notes}")


def equations(lab: Lab, spec: Path) -> None:
    """Lean proves the equation of a rule, or says what is left."""
    def ask(name: str, text: str, *args: object, code: int = 0) -> tuple[str, dict]:
        file = lab.work / f"{name}.rules"
        file.write_text(text)
        text, [report] = lab.rule(file, "--judge", 0, "--lean", spec, *args, code=code)
        return text, report["proof"]

    for part in UNUSED.split("\n\n"):
        name = part.split("rule ")[1].split("\n")[0]
        wrong = name.startswith("wrong")
        text, proof = ask(name, part + "\n", code=int(wrong))
        require(proof["proved"] != wrong, f"{name}: {proof}")
        require(not wrong or "= \u2191" not in text and "\u22a2" in text, f"{name}: no goal is left in\n{text}")
    text, proof = ask("sum", SUM)
    require(proof["equation"] is None and "no form as an equation" in text, text)
    # A new equation comes with an entry for the library of the checker.
    text, proof = ask("twice", TWICE)
    require(proof["proved"] and "def twice : Equation where" in text, text)
    # The start of a proof by hand has the open goal. Lean refuses it until it is finished.
    file = lab.work / "order.lean"
    text, proof = ask("order", ORDER, "--proof", file)
    require(not proof["proved"] and "\u22a2" in text and file.exists(), text)
    rule = lab.work / "order.rules"
    def refuse(name: str, spec: Path = spec) -> str:
        text, [report] = lab.rule(rule, "--judge", 0, "--lean", spec, "--proof", file, code=FINDING)
        require("Lean refuses the supplied proof" in text and not report["proof"]["proved"], f"{name}: {text}")
        return text

    require("order.lean:" in refuse("the start of a proof"), "no line of the file")
    started = file.read_text()
    # The axioms of a finished lemma say nothing about the proof.
    file.write_text(started.replace("theorem proof", "theorem lemma1 (a b : Nat) : (a + b = b + a) = True := by simp "
                                    "[Nat.add_comm]\n#print axioms lemma1\ntheorem proof").replace("equation_numbers\n", "sorry\n"))
    require("lemma1" in file.read_text(), "the start of a proof has another form")
    refuse("a finished lemma before an unfinished proof")
    file.write_text(started.replace("equation_numbers\n", BY_HAND))
    text, proof = ask("order", ORDER, "--proof", file)
    require(proof["proved"], text)
    # A file cannot change what the statement means.
    file.write_text("import HairyCairoSpec.Improve.Rules\n" + FORGED)
    refuse("a proof of another notation")
    # The kernel sees only the file itself again, so it cannot use a false module.
    module = _false_module.compiled(spec.resolve(), lab.work)
    copy = _false_module.project(spec.resolve(), lab.work, module)
    head, _ = started.split("theorem proof", 1)
    goal = started[started.index("theorem proof"):].split(":= by")[0]
    file.write_text(f"import {_false_module.NAME}\n{head}{goal}:= HcFalse.cheat.elim\nend HairyCairoSpec.Improve.Rules\n")
    text = refuse("a false module", copy)
    require("a proof can use only Lean itself" in text, f"another reason: {text}")
    # A proof of something else does not count.
    file.write_text(started.replace("[var 0, var 1]", "[var 1, var 0]").replace("equation_numbers\n", "sorry\n"))
    refuse("a proof of something else")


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
    parser.add_argument("--lean", type=Path, help="the Lean project spec/, to prove equations")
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
            unused(lab)
            reached(lab)
            whole(lab)
            if args.lean:
                equations(lab, args.lean.resolve(strict=True))
            broken(lab)
        except Failed as why:
            print(f"optimization lab: {why}", file=sys.stderr)
            return 1
    print(f"Optimization lab: {len(SAMPLES)} sample rules judged as expected, {forged} forged uses "
          f"and {len(BROKEN)} malformed files refused.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
