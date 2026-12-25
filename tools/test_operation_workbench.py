"""Tests `hc op`: the sample operations pass, and seeded mistakes fail at the right line.

Every mistake is one edit of a sample in `conformance/operations`. The test finds the line that
the message must name from a piece of text in the edited file, so it does not depend on line
numbers. With `--lean` the Lean goals and the proofs in `conformance/operations/proofs` are
checked too.

Usage: python3 -I tools/test_operation_workbench.py --hc HC --hc-hs HS --hc-oracle ORACLE [--lean SPEC]
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _false_module  # noqa: E402
from _common import FINE, REPO, envelope  # noqa: E402

SAMPLES = REPO / "conformance" / "operations"


class Mistake(NamedTuple):
    """An edit, and the line and the words of a message that must follow."""

    name: str
    # A sample, or the text itself.
    source: str
    edits: list[tuple[str, str]]
    # A piece of the line that the message names, in the edited text.
    line: str
    says: str
    # Only the Lean proof finds it.
    lean: bool = False


ADD = "  out rc: RangeCheck add, sum: u8 tmp(0) ; ap 3 ; cost 4 rc 1"
OVER = "  out @Over rc: RangeCheck add, wrapped: u8 tmp(0) ; ap 3 ; cost 5 rc 1"
DIV = "  out rc: RangeCheck add, q: u64 tmp(0), r: u64 tmp(1) ; ap 5 ; cost 7 rc 3"
ROOT = "  out rc: RangeCheck add, r: u32 tmp(0) ; ap 6 ; cost 8 rc 3"
FILE = "recreated.sierra-ops"
# The shipped operations in the samples whose meaning Lean proves without help.
AUTOMATIC = 44

# A comparison whose branches have the same outputs, so that nothing but the meaning can tell them
# apart.
EQUAL = """extension my_u8_eq
op my_u8_eq()
  in a: u8, b: u8
  out ; ap 1 ; cost 2
  out @Same ; ap 1 ; cost 3
code
  diff = tmp
  diff == a - b
  ifnz diff Differ
  goto Same
  at Differ

meaning my_u8_eq
  like u8_eq
  take @Same if a == b
  take
"""

# The same on the type that the places in the test program have.
WIDE = EQUAL.replace("a: u8, b: u8", "a: u64, b: u64").replace("like u8_eq", "like u64_eq")

# A comparison of two u256 values. With EXACT it has no run for some inputs: a rare equation leads to `fail`.
LESS = """extension my_u256_less
op my_u256_less()
  in rc: RangeCheck, [al, ah]: u256, [bl, bh]: u256
  out rc: RangeCheck add ; ap 7 ; cost 11 rc 1
  out @Less rc: RangeCheck add ; ap 8 ; cost 13 rc 1
code
  t0 := al * 3
  t1 := bl * 7
  t2 := t1 + 1000000
  rare := t0 - t2
  ge, high, d = tmp
  ifnz rare Fine
  fail
  at Fine
  high == ah - bh
  ifnz high High
  d == al - bl
  goto Both
  at High
  d == high
  at Both
  hint TestLessThan(lhs=d, rhs=(2^128)) -> dst=ge
  ifnz ge AtLeast
  x := d + (2^128)
  put rc x
  goto Less
  at AtLeast
  put rc d

meaning my_u256_less
  let a = al + ah * 2^128
  let b = bl + bh * 2^128
  take if a >= b
  take @Less
"""

# a + b for u256 with a branch on overflow. It only adds, but the assertions of a path have several reductions.
CHECKED_ADD = """extension my_checked_add
op my_checked_add()
  in rc: RangeCheck, [al, ah]: u256, [bl, bh]: u256
  out rc: RangeCheck add, [low, high]: u256 cells ; ap 7 ; cost 10 rc 2
  out @Overflow rc: RangeCheck add, [low2, high2]: u256 cells ; ap 7 ; cost 11 rc 2
code
  fit0, s, low, c = tmp
  s == al + bl
  hint TestLessThan(lhs=s, rhs=(2^128)) -> dst=fit0
  ifnz fit0 Low
  low == s - (2^128)
  c == ah + 1
  goto Next
  at Low
  low == s
  c == ah
  at Next
  put rc low
  h, high, fit1 = tmp
  h == c + bh
  hint TestLessThan(lhs=h, rhs=(2^128)) -> dst=fit1
  ifnz fit1 High
  high == h - (2^128)
  put rc high
  let low2 = low
  let high2 = high
  goto Overflow
  at High
  high == h
  put rc high

meaning my_checked_add
  let sum = al + ah * 2^128 + bl + bh * 2^128
  take if sum < 2^256 => sum % 2^128, sum / 2^128
  take @Overflow => (sum - 2^256) % 2^128, (sum - 2^256) / 2^128
"""
# A program that adds two u256 values. Both branches of the first operation go on with its result.
ADDS = """use core::num::traits::OverflowingAdd;
fn main(a: u256, b: u256) -> (u256, bool) { a.overflowing_add(b) }
"""

# The subtraction computes again what the comparison did, so it does not need a result of the comparison.
AGAIN = "fn main(a: u256, b: u256) -> u256 { if a < b { a } else { a - b } }\n"

# Right only for small values, and its meaning says so.
SMALL = """extension my_small_less
op my_small_less()
  in rc: RangeCheck, [al, ah]: u256, [bl, bh]: u256
  out rc: RangeCheck add ; ap 3 ; cost 3 rc 1
  out @Less rc: RangeCheck add ; ap 3 ; cost 5 rc 1
code
  ge, less, x = tmp
  hint TestLessThanOrEqual(lhs=bl, rhs=al) -> dst=ge
  ifnz ge AtLeast
  less == bl - al
  x == less - 1
  put rc x
  goto Less
  at AtLeast
  x == al - bl
  put rc x

meaning my_small_less
  given ah == 0 && bh == 0
  take if al >= bl
  take @Less
"""

# The shipped comparison, with a condition that nothing in a program checks.
ASSUMES = """extension assumes
op u64_eq()
  in a: u64, b?: u64
  out ; ap 1 ; cost 2
  out @Equal ; ap 1 ; cost 3
code
  diff := a - b
  ifnz diff NotEqual
  goto Equal
  at NotEqual

meaning u64_eq
  given a < 2^63
  take @Equal if a == b
  take
"""

def copies(ty: str, name: str = "my_copy", first: str = "a: u8") -> str:
    """An operation that copies its first cell, or says that it does, into an output of a type."""
    return f"""extension copies
op {name}()
  in {first}, b: u8
  out z: {ty} tmp(0) ; ap 1 ; cost 1
code
  z = tmp
  z == a + 0

meaning {name}
  take => a
"""


# The sum of two u8 can be above 255. The meaning says so, and the output is a u8.
NARROW = copies("u8").replace("z == a + 0", "z == a + b").replace("take => a", "take => a + b")
# Nothing binds the output. The meaning does not say what it is, and its type does.
LOOSE = """extension loose
op my_guess()
  in a: u8
  out z: u8 tmp(0) ; ap 2 ; cost 2
code
  next, z = tmp
  hint TestLessThan(lhs=a, rhs=5) -> dst=z
  next == a + 1
  ap 1

meaning my_guess
  take => _
"""
# The second output is a product that nothing here checks.
OWED = """extension owed
op my_product()
  in a: u64, b: u64
  out sum: u128 tmp(0), product: felt252 tmp(1) ; ap 2 ; cost 2
code
  sum, product = tmp
  sum == a + b
  product == a - 7

meaning my_product
  take => a + b, owed(a * b)
"""
# `s` can be `-a - 1`. A wrong proof is easy to write only if the check of proofs is weak.
OPEN = """extension open
op my_open()
  in a: NonZero(u8), c: u8
  out s: felt252 tmp(0) ; ap 5 ; cost 5
code
  p, q, r, t, s = tmp
  hint DivMod(lhs=a, rhs=1) -> quotient=s, remainder=r
  t == a * a
  p == t + a
  q == s * s
  p == q + s
  a == r + s

meaning my_open
  take => a
"""
# Lean runs what is in a proof, and each of these once looked like a proof.
FORGED = {
    "a printed answer": """theorem proof : Goal := by sorry
#eval IO.println ("'ans" ++ "wer' does not depend on any axioms")
""",
    "another notation": """notation "Operation.Goal" => True
notation "Operation.proof" => True.intro
""",
    "no kernel": """import Lean
set_option debug.skipKernelTC true
open Lean Elab Tactic in
theorem proof : Goal := by
  run_tac do (← getMainGoal).assign (mkConst ``True.intro)
""",
    "an axiom": """axiom trust : Goal
theorem proof : Goal := trust
""",
    "a compiled answer": """theorem helper : (List.range 300).length = 300 := by native_decide
theorem proof : Goal := absurd helper (by sorry)
""",
}
# Puts a compiled module into the directory in which Lean reads this file.
LEAVE = """import Lean
run_cmd do
  let some all ← IO.getEnv "LEAN_PATH" | return
  for folder in all.splitOn ":" do
    if ← System.FilePath.pathExists (folder ++ "/HcStatement.olean") then
      IO.FS.writeBinFile (folder ++ "/HcFalse.olean") (← IO.FS.readBinFile "MODULE")
"""

MISTAKES = [
    Mistake("a value that its type does not have", NARROW, [], "out z: u8", "which is no valid u8"),
    Mistake("zero as NonZero", copies("NonZero(u8)"), [], "out z: NonZero", "which is no valid NonZero"),
    Mistake("a number as bool", copies("bool"), [], "out z: bool", "which is no valid "),
    Mistake("an output `_` outside its type", LOOSE, [], "  ap 1", "a dishonest prover can end in main"),
    Mistake("the other root of an equation", OPEN, [], "q == s * s", "a dishonest prover can end in main"),
    Mistake("a condition that no input meets", copies("felt252"), [("  take =>", "  given a > 300\n  take =>")],
            "given a > 300", "inputs has a > 300"),
    Mistake("a parameter with the name of an output cell", copies("felt252"), [("b: u8", "out0: u8")],
            "op my_copy", "rename a parameter: out0"),
    Mistake("dead end that only rare inputs reach", LESS, [], "  fail", "no honest run"),
    Mistake("missing range check, in a branch", FILE,
            [("  put rc wrapped\n", ""), (OVER, OVER.replace("add, wr", "same(0), wr").replace("cost 5 rc 1", "cost 4"))],
            "ifnz fits Fits", "a dishonest prover can end in @Over"),
    Mistake("missing range check, on a remainder", FILE,
            [("  put rc gap\n", ""), (DIV, DIV.replace("cost 7 rc 3", "cost 6 rc 2"))],
            "above == r + 1", "a dishonest prover can end in main"),
    Mistake("missing range check, on a square root", FILE,
            [("  put rc bounded\n", ""), (ROOT, ROOT.replace("cost 8 rc 3", "cost 7 rc 2"))],
            "bounded == r", "a dishonest prover can end in main"),
    Mistake("range check with a bound that is off by one", FILE,
            [("  above == r + 1\n", "  above == r + 0\n")], "above == r", "a dishonest prover can end in main"),
    Mistake("too small ap change", FILE, [(ADD, ADD.replace("ap 3", "ap 2"))], "sum: u8 tmp(0)", "moves ap by 3"),
    Mistake("too large ap change", FILE, [(OVER, OVER.replace("ap 3", "ap 4"))], "out @Over", "moves ap by 3"),
    Mistake("price without a step", FILE, [(DIV, DIV.replace("cost 7", "cost 6"))], "q: u64 tmp(0)", "the price is 6 steps, a path uses 7"),
    Mistake("price without a range check", FILE, [(DIV, DIV.replace("rc 3", "rc 2"))], "q: u64 tmp(0)", "the price is 2 range checks, a path uses 3"),
    Mistake("price with a step too many", FILE, [(DIV, DIV.replace("cost 7", "cost 8"))], "q: u64 tmp(0)", "the dearest path uses 7"),
    Mistake("swapped branches", EQUAL, [("ifnz diff Differ", "ifnz diff Same"), ("goto Same", "goto Differ")],
            "out ; ap 1", "the code ends in main, the meaning"),
    Mistake("branch without its output", FILE,
            [("  goto Over\n", "  goto Fine\n"), ("  put rc shifted\n", "  put rc shifted\n  goto Over\n  at Fine\n")],
            "out @Over", "output 2 is not set"),
    Mistake("swapped outputs", FILE, [("q: u64 tmp(0), r: u64 tmp(1)", "q: u64 tmp(1), r: u64 tmp(0)")],
            "q: u64 tmp(1)", "not at the top of the stack"),
    Mistake("swapped arguments of a hint", FILE, [("DivMod(lhs=a, rhs=b)", "DivMod(lhs=b, rhs=a)")],
            "a == product + r", "no honest run"),
    Mistake("wrong constant", FILE, [("t - (2^8)", "t - (2^8 - 1)")], "out @Over", "the meaning"),
    Mistake("missing range check that only rare inputs need", "u256_checked_mul.sierra-ops",
            [("  put rc e\n", ""), ("cost 28 rc 8", "cost 27 rc 7")], "op u256_checked_mul", "Lean refuses the supplied proof", lean=True),
]


class Runs:
    """Calls `hc op` and collects failures."""

    def __init__(self, args: argparse.Namespace) -> None:
        self.args = args
        self.env = os.environ | {"HC_HS": str(args.hc_hs), "HC_ORACLE": str(args.hc_oracle)}
        self.failures: list[str] = []

    def op(self, file: Path, *more: str) -> subprocess.CompletedProcess[str]:
        command = [str(self.args.hc), "op", str(file), *more]
        return subprocess.run(command, env=self.env, cwd=REPO, capture_output=True, text=True, check=False)

    def lean(self) -> list[str]:
        if not self.args.lean:
            return []
        return ["--lean", str(self.args.lean), "--proofs", str(SAMPLES / "proofs")]

    def expect(self, name: str, holds: bool, text: str) -> None:
        print(f"{'ok  ' if holds else 'FAIL'} {name}")
        if not holds:
            self.failures.append(f"{name}:\n{text}")


def samples(runs: Runs, scratch: Path) -> None:
    """The samples pass. Of the operations that are not in Cairo, Lean proves all."""
    for file, new, size in [
        ("official.sierra-ops", False, ["--inputs", "80", "--search", "16", "--json"]),
        ("recreated.sierra-ops", True, []),
        ("u256_checked_mul.sierra-ops", True, []),
    ]:
        out = scratch / file
        lean = runs.lean() if new or runs.args.every else []
        done = runs.op(SAMPLES / file, "-o", str(out), *size, *lean)
        runs.expect(f"{file} passes", done.returncode == 0, done.stdout + done.stderr)
        if done.returncode != 0:
            continue
        report = (out / "report.json").read_text()
        rows = envelope(done.stdout if "--json" in size else report, "op", FINE, out / "report.json")["operations"]
        proved = [r["operation"] for r in rows if r["proved"]]
        print(f"     {len(rows)} specialisations, Lean proves {len(proved)}")
        if lean:
            holds = len(proved) == len(rows) if new else len(proved) >= AUTOMATIC
            runs.expect(f"{file} has its proofs", holds, ", ".join(proved))


def mistakes(runs: Runs, scratch: Path) -> None:
    """Every seeded mistake fails with the right line."""
    for m in MISTAKES:
        if m.lean and not runs.args.lean:
            print(f"skip {m.name}: needs --lean")
            continue
        text = m.source if "\n" in m.source else (SAMPLES / m.source).read_text()
        for old, new in m.edits:
            assert text.count(old) == 1, f"{m.name}: {old!r} is not unique"
            text = text.replace(old, new)
        file = scratch / "mistake.sierra-ops"
        file.write_text(text)
        lines = [i for i, line in enumerate(text.splitlines(), 1) if m.line in line]
        assert len(lines) == 1, f"{m.name}: {m.line!r} is not unique"
        done = runs.op(file, *(runs.lean() if m.lean else []))
        found = [
            line
            for line in done.stdout.splitlines()
            if line.startswith(f"FAIL {file}:{lines[0]}: ") and m.says in line
        ]
        runs.expect(f"finds: {m.name}", done.returncode == 1 and bool(found), done.stdout + done.stderr)


def unfinished(runs: Runs, scratch: Path) -> None:
    """A proof with `sorry` is none, also if the file prints the axioms of a finished lemma before."""
    if not runs.args.lean:
        print("skip an unfinished proof: needs --lean")
        return
    folder = scratch / "unfinished"
    folder.mkdir()
    lemma = "theorem lemma1 (a b : Nat) : (a + b = b + a) = True := by simp [Nat.add_comm]\n#print axioms lemma1\n"
    for name, end in (("sorry", "theorem proof : Goal := by\n  sorry\n"),
                      ("an early end", "theorem proof : True := trivial\n#print axioms proof\n#exit\n")):
        (folder / "my_u64_sqrt.lean").write_text(f"{lemma}\n{end}")
        done = runs.op(SAMPLES / FILE, "--inputs", "20", "--search", "1", "--lean", str(runs.args.lean), "--proofs", str(folder))
        found = [line for line in done.stdout.splitlines() if "Lean refuses the supplied proof" in line]
        runs.expect(f"refuses a proof with {name}", done.returncode == 1 and len(found) == 1, done.stdout + done.stderr)


def forged(runs: Runs, scratch: Path) -> None:
    """The answer about a proof does not depend on what the file of the proof prints or redefines."""
    if not runs.args.lean:
        print("skip forged proofs: needs --lean")
        return
    file, folder = scratch / "open.sierra-ops", scratch / "forged"
    file.write_text(OPEN)
    folder.mkdir()
    for name, text in FORGED.items():
        (folder / "my_open.lean").write_text(text)
        done = runs.op(file, "--inputs", "20", "--search", "1", "--lean", str(runs.args.lean), "--proofs", str(folder), "--json")
        [row] = json.loads(done.stdout)["operations"]
        refused = [f["why"] for f in row["failures"] if "Lean refuses the supplied proof" in f["why"]]
        runs.expect(f"refuses a forged proof: {name}", done.returncode == 1 and not row["proved"] and len(refused) == 1,
                    done.stdout + done.stderr)


def imported(runs: Runs, scratch: Path) -> None:
    """The kernel sees only the proof itself again. So a false module cannot help it, wherever it comes from."""
    if not runs.args.lean:
        print("skip proofs with a false module: needs --lean")
        return
    file, folder, spec = scratch / "two.sierra-ops", scratch / "imported", runs.args.lean.resolve()
    folder.mkdir()
    module = _false_module.compiled(spec, folder)
    file.write_text(copies("felt252") + "\n" + OPEN.split("\n", 1)[1])
    # The first proof holds. It also leaves the module next to itself, for the second one.
    (folder / "my_copy.lean").write_text(LEAVE.replace("MODULE", str(module)) + """theorem proof : Goal := by
  refine Computes.of_tree (by decide) (by operation_tree) fun xs v given ins => ?_
  match xs, given with
  | [«a», «b»], given =>
  operation_facts [code, impl, meaning] at given ins
  operation_linear
""")
    (folder / "my_open.lean").write_text(f"import {_false_module.NAME}\ntheorem proof : Goal := HcFalse.cheat.elim\n")
    project = _false_module.project(spec, folder, module)
    for name, lean, why in (("that another proof left", spec, "unknown module"),
                            ("in the Lean project", project, "a proof can use only Lean itself")):
        done = runs.op(file, "--inputs", "20", "--search", "1", "--lean", str(lean), "--proofs", str(folder), "--json")
        rows = {row["operation"]: row for row in json.loads(done.stdout).get("operations", [])}
        reasons = " ".join(f["why"] for f in rows["my_open"]["failures"]) if rows else ""
        runs.expect(f"refuses a false module {name}", done.returncode == 1 and rows["my_copy"]["proved"]
                    and not rows["my_open"]["proved"] and why in reasons, done.stdout + done.stderr)


def names(runs: Runs, scratch: Path) -> None:
    """A name means the same in a run and in the goal, and names of the goal are taken."""
    file, out = scratch / "names.sierra-ops", scratch / "names"
    more = ["-o", str(out), *(["--lean", str(runs.args.lean)] if runs.args.lean else [])]
    # `P` is a function of the shipped descriptions, and `limit` one of the file.
    for name in ("P", "limit"):
        text = copies("felt252", first=f"a: u8, {name}: u8").replace("op my", "fn limit = 10\n\nop my")
        file.write_text(text.replace("take => a", f"given {name} < 200\n  take => a + {name} - {name}"))
        done = runs.op(file, *more)
        goal = (out / "my_copy.lean").read_text() if done.returncode == 0 else ""
        runs.expect(f"the input {name} hides a function in the goal", f"(«{name}» < 200)" in goal, done.stdout + done.stderr + goal)
    file.write_text(copies("felt252").replace("take => a", "let small = a < 10\n  take if small => if(small, a, 0)\n  take => a"))
    done = runs.op(file, *more)
    goal = (out / "my_copy.lean").read_text() if done.returncode == 0 else ""
    [row] = json.loads((out / "report.json").read_text())["operations"]
    runs.expect("a condition can have a name", "«small» : Prop" in goal and (not runs.args.lean or row["proved"]),
                done.stdout + done.stderr + goal)
    file.write_text(copies("felt252").replace("take => a", "let out0 = a\n  take => out0"))
    done = runs.op(file)
    runs.expect("an output cell keeps its name", done.returncode == 2 and f"{file}:10: out0 is the name of an output cell" in done.stderr,
                done.stdout + done.stderr)


def limits(runs: Runs, scratch: Path) -> None:
    """The report names what the meaning leaves open and what the price does not pay."""
    file, out = scratch / "limits.sierra-ops", scratch / "limits"
    file.write_text(OWED)
    done = runs.op(file, "-o", str(out), *(["--lean", str(runs.args.lean)] if runs.args.lean else []))
    [row] = json.loads((out / "report.json").read_text())["operations"]
    says = "output cell 1 of main (owed(..): a later operation has to check it)"
    runs.expect("an owed cell is named", row["left_open"] == [says] and (not runs.args.lean or says in (row["proof_says"] or "")),
                done.stdout + done.stderr)
    file.write_text(copies("u8").replace("ap 1", "ap 101").replace("code\n", "code\n  each i in range(100)\n    unused = tmp\n  end\n")
                    .replace("cost 1", "cost 2").replace("  z == a", "  ap 100\n  z == a"))
    done = runs.op(file)
    runs.expect("holes that nobody pays for get a note", "a path leaves 100 memory holes, and the price pays for 0" in done.stdout,
                done.stdout + done.stderr)


def wording(runs: Runs, scratch: Path) -> None:
    """The report says what the proof covers, what it assumes, and what is left."""
    file, out = scratch / "small.sierra-ops", scratch / "small"
    file.write_text(SMALL)
    done = runs.op(file, "-o", str(out), *(["--lean", str(runs.args.lean)] if runs.args.lean else []))
    text = done.stdout + done.stderr
    runs.expect("a condition on the inputs is named", done.returncode == 0 and "do not have ah == 0 && bh == 0" in text, text)
    if runs.args.lean and done.returncode == 0:
        [row] = json.loads((out / "report.json").read_text())["operations"]
        says = row["proof_says"] or ""
        holds = "with ah == 0 && bh == 0" in says and "Not proved: that each input has such a run" in says
        runs.expect("the proof names its condition and its limit", holds and "owed(" not in says and says in text, text)
    # Lean's messages have the lines of the file that the report names, and are not cut.
    if runs.args.lean:
        out, proofs = scratch / "left", scratch / "proofs"
        proofs.mkdir()
        (proofs / "my_sqrt.lean").write_text("theorem proof : Goal := by\n  sorry\n")
        done = runs.op(SAMPLES / "recreated.sierra-ops", "-o", str(out), "--lean", str(runs.args.lean),
                       "--proofs", str(proofs))
        rows = {r["operation"]: r for r in json.loads((out / "report.json").read_text())["operations"]}
        left = [r["left_to_prove"] for r in rows.values() if not r["proved"]]
        whole = bool(left) and all(x and "Goal.lean" not in x and len(x.splitlines()) > 12 for x in left)
        runs.expect("the open goals are in the report", whole, done.stdout + done.stderr + "\n".join(map(str, left)))
        runs.expect("a proof that belongs to no operation gets a note", "warning: " in done.stderr and "my_sqrt.lean: no operation" in done.stderr,
                    done.stdout + done.stderr)
        # A copy of the written file with a finished proof at its end. The tool writes code and goal again itself.
        done = runs.op(scratch / "small.sierra-ops", "-o", str(scratch / "start"), "--inputs", "20", "--search", "1")
        whole_file = (scratch / "start" / "my_small_less.lean").read_text()
        (proofs / "my_small_less.lean").write_text(
            whole_file[:whole_file.index("/- `trace_state`")]
            + "theorem proof : Goal := by\n  refine Computes.of_tree (by decide) (by operation_tree) fun xs v given ins => ?_\n"
            "  match xs, given with\n  | [«al», «ah», «bl», «bh»], given =>\n"
            "  operation_facts [code, impl, meaning] at given ins\n  operation_linear\n\nend Operation\n")
        done = runs.op(scratch / "small.sierra-ops", "--inputs", "20", "--search", "1", "--lean", str(runs.args.lean), "--proofs", str(proofs))
        runs.expect("a finished copy of the written file is a proof", done.returncode == 0 and "proved    no wrong result" in done.stdout,
                    done.stdout + done.stderr)
        file = scratch / "add.sierra-ops"
        file.write_text(CHECKED_ADD)
        done = runs.op(file, "--inputs", "20", "--search", "1", "--lean", str(runs.args.lean))
        runs.expect("Lean proves an addition with a carry alone", done.returncode == 0 and "proved    no wrong result" in done.stdout,
                    done.stdout + done.stderr)
    # The names of hints are those of the pinned compiler.
    other = scratch / "hint.sierra-ops"
    other.write_text(LESS.replace("TestLessThan(", "TestLess("))
    line = next(i for i, text in enumerate(LESS.splitlines(), 1) if "hint " in text)
    done = runs.op(other)
    runs.expect("an unknown hint has its line and the list",
                done.returncode != 0 and f"{other}:{line}: no hint TestLess." in done.stderr
                and "TestLessThan(lhs, rhs)" in done.stderr, done.stdout + done.stderr)
    # Branches that meet with another `ap` have both numbers.
    other.write_text(EQUAL.replace("  goto Same\n  at Differ\n", "  one := diff + 1\n  at Differ\n  goto Same\n"))
    done = runs.op(other)
    runs.expect("branches that meet have their ap changes", done.returncode == 1 and "one moved ap by 1, the other by 2" in done.stdout,
                done.stdout + done.stderr)
    # A missing tool is named with the variable that sets it.
    env = runs.env | {"HC_HS": str(scratch / "missing-hs")}
    command = [str(runs.args.hc), "op", str(file)]
    done = subprocess.run(command, env=env, cwd=REPO, capture_output=True, text=True, check=False)
    runs.expect("a missing tool is named", done.returncode != 0 and "set HC_HS" in done.stderr, done.stdout + done.stderr)


def estimate(runs: Runs, scratch: Path) -> None:
    """`--on` multiplies the prices of the replaced lines with recorded runs of each branch."""
    folder = scratch / "recorded" / "loop_sum"
    folder.mkdir(parents=True)
    program = json.loads((REPO / "conformance" / "corpus" / "loop_sum" / "program.sierra.json").read_text())
    (folder / "input.sierra.json").write_text(json.dumps(program))
    names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in program["libfunc_declarations"]}
    calls = [s.get("Invocation") for s in program["statements"]]
    places = {n: [i for i, c in enumerate(calls) if c and names[c["libfunc_id"]["id"]] == n]
              for n in ("u64_eq", "u64_wide_mul")}
    # The first comparison ran ten times, and three of these found equal values.
    first = places["u64_eq"][0]
    other = calls[first]["branches"][1]["target"]["Statement"]
    visits = {str(first): 10, str(first + 1): 7, str(other): 3}
    (folder / "visits.json").write_text(json.dumps({"calls": 2, "visits": visits}))

    def ask(lines: str, code: str = WIDE) -> tuple[str, dict | None]:
        file, out = scratch / "worth.sierra-ops", scratch / "worth"
        file.write_text(f"{code}\nreplaces my_u8_eq\n{lines}")
        done = runs.op(file, "--on", str(scratch / "recorded"), "-o", str(out))
        text = done.stdout + done.stderr
        if done.returncode != 0:
            return text, None
        return text, json.loads((out / "report.json").read_text())["operations"][0]["recorded_calls"]

    # The branches cost 200 and 300 gas in both operations. Which one a run takes is known only for the old.
    text, found = ask("  u64_eq(a, b)\n")
    holds = found and [found["uses"], found["runs"], found["recorded_calls"]] == [len(places["u64_eq"]), 10, 2]
    holds = holds and found["before"]["gas"] == [2300, 2300] and found["after"]["gas"] == [2000, 3000]
    holds = holds and found["saves"]["gas"] == [-700, 300] and found["saves"]["steps"] == [-7, 3]
    runs.expect("the estimate is price times runs", holds and "  estimated worth" in text, text)
    # The product is checked by a cast, and the program goes on with the result.
    pair = "  0(p) = u64_wide_mul(a, b)\n  0(diff) = downcast<A, B>(p)\n"
    text, found = ask(pair)
    uses = len(places["u64_wide_mul"])
    runs.expect("a result that other code needs is not lost",
                found and [found["uses"], found["not_counted"]] == [0, uses] and "other code needs" in text, text)
    with_result = WIDE.replace("  out ; ap 1", "  out diff: felt252 tmp(0) ; ap 1").replace("like u64_eq\n  ", "")
    with_result = with_result.replace("take\n", "take => felt(a - b)\n")
    text, found = ask(pair, with_result)
    runs.expect("a result that the operation gives is not lost",
                found and [found["uses"], found["not_counted"]] == [uses, 0], text)
    # An operand of another type may have values that the new operation does not take.
    text, found = ask("  u64_eq(a, b)\n", EQUAL)
    runs.expect("a place with a wider operand does not count",
                found and [found["uses"], found["other_types"]] == [0, len(places["u64_eq"])] and "a has the type u64" in text, text)
    # The result goes on from both branches, and nothing says which one ran.
    source, merged = scratch / "adds.cairo", scratch / "merged" / "adds"
    merged.mkdir(parents=True)
    source.write_text(ADDS)
    subprocess.run([str(runs.args.hc_oracle), "compile", str(source), "-o", str(merged / "input.sierra.json")], check=True)
    for lines, uses in (("  u128_overflowing_add(ah, bh)\n", 0), ("  either(high) = u128_overflowing_add(ah, bh)\n", 1)):
        file, out = scratch / "merged.sierra-ops", scratch / "merged-out"
        low = "  either(low) = u128_overflowing_add(al, bl)\n" if uses else "  u128_overflowing_add(al, bl)\n"
        file.write_text(f"{CHECKED_ADD}\nreplaces my_checked_add\n{lines}{low}")
        done = runs.op(file, "--on", str(merged.parent), "--inputs", "20", "--search", "1", "-o", str(out))
        found = done.returncode == 0 and json.loads((out / "report.json").read_text())["operations"][0]["recorded_calls"]
        runs.expect(f"a value that both branches give is {'named' if uses else 'missed without a name'}",
                    found and found["uses"] == uses and (uses or found["not_counted"] > 0), done.stdout + done.stderr)
    source.write_text(AGAIN)
    subprocess.run([str(runs.args.hc_oracle), "compile", str(source), "-o", str(merged / "input.sierra.json")], check=True)
    file.write_text(f"{SMALL}\nreplaces my_small_less\n  u128_overflowing_sub(ah, bh)\n  u128_eq(ah, bh)\n  u128_overflowing_sub(al, bl)\n")
    done = runs.op(file, "--on", str(merged.parent), "--inputs", "20", "--search", "1", "-o", str(out))
    found = done.returncode == 0 and json.loads((out / "report.json").read_text())["operations"][0]["recorded_calls"]
    runs.expect("a result that is computed again is not needed",
                found and [found["uses"], found["not_counted"]] == [1, 0], done.stdout + done.stderr)
    for name, lines, says in [("unknown operation", "  u64_equal(a, b)\n", "no operation u64_equal"),
                              ("missing operand", "  u64_is_zero(a)\n", "takes b")]:
        text, found = ask(lines)
        runs.expect(f"`replaces` with a problem: {name}", found is None and says in text, text)


def programs(runs: Runs, scratch: Path) -> None:
    """`hc compile --operations` leaves other code alone, and never comes with a certificate."""
    program = REPO / "conformance" / "corpus" / "loop_sum" / "program.sierra.json"
    file = ["--operations", str(SAMPLES / "recreated.sierra-ops")]

    def compiled(name: str, *more: str) -> tuple[Path, subprocess.CompletedProcess[str]]:
        out = scratch / f"{name}.casm.json"
        command = [str(runs.args.hc), "compile", str(program), "-o", str(out), *more]
        return out, subprocess.run(command, env=runs.env, cwd=REPO, capture_output=True, text=True, check=False)

    (plain, _), (other, done) = compiled("plain"), compiled("other", *file)
    same = done.returncode == 0 and "proved nothing" in done.stderr
    if same:
        plain, other = (json.loads(f.read_text()) for f in (plain, other))
        same = plain["bytecode"] == other["bytecode"] and plain["producer"] != other["producer"]
    runs.expect("a program without the operations compiles to the same code", same, done.stderr)
    small = scratch / "assumes.sierra-ops"
    small.write_text(ASSUMES)
    _, done = compiled("assumes", "--operations", str(small))
    runs.expect("a condition that nothing checks gives a warning",
                done.returncode == 0 and "only if a < 2^63" in done.stderr, done.stderr)
    for more in (["--require-complete"], ["--cert-v1", str(scratch / "cert.json")]):
        out, done = compiled("refused", *file, *more)
        runs.expect(f"--operations refuses {more[0]}", done.returncode != 0 and not out.exists(), done.stderr)


def measurement(runs: Runs) -> None:
    """The recorded measurement is about the sample as it is now, and its page has its totals."""
    folder = REPO / "bench" / "operations"
    data = json.loads((folder / "checked-mul.json").read_text())
    text = (SAMPLES / f"{data['operation']}.sierra-ops").read_bytes()
    runs.expect("the measurement is about this description",
                data["description_sha256"] == hashlib.sha256(text).hexdigest() and not data["part_of_cairo"], "")
    page = (folder / "README.md").read_text()
    missing = [
        cell
        for row in data["contracts"].values()
        for key in ("steps", "range_checks", "gas_consumed")
        if (cell := f"{row[key][0]:,} to {row[key][1]:,}") not in page
    ]
    runs.expect("its page has its numbers", not missing, ", ".join(missing))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hc", type=Path, required=True)
    parser.add_argument("--hc-hs", type=Path, required=True)
    parser.add_argument("--hc-oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, help="the built spec directory")
    parser.add_argument("--every", action="store_true", help="Lean goals of shipped operations too")
    runs = Runs(parser.parse_args())
    with tempfile.TemporaryDirectory() as name:
        samples(runs, Path(name))
        mistakes(runs, Path(name))
        unfinished(runs, Path(name))
        forged(runs, Path(name))
        imported(runs, Path(name))
        names(runs, Path(name))
        limits(runs, Path(name))
        wording(runs, Path(name))
        estimate(runs, Path(name))
        programs(runs, Path(name))
    measurement(runs)
    for failure in runs.failures:
        print(f"\n{failure}")
    return 1 if runs.failures else 0


if __name__ == "__main__":
    sys.exit(main())
