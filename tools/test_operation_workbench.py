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
AUTOMATIC = 36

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

MISTAKES = [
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
        programs(runs, Path(name))
    measurement(runs)
    for failure in runs.failures:
        print(f"\n{failure}")
    return 1 if runs.failures else 0


if __name__ == "__main__":
    sys.exit(main())
