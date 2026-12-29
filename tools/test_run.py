#!/usr/bin/env python3
"""Test `hc run`: arguments, results, panics, the choice of the function, and the files of a report. Also test
what `hc` says after the first mistakes of a new user, with each command, and `hc explain`.

`hc run` takes values as they are written in Cairo, and CASM does not check what a caller passes. So
wrong values must stop before the program starts. The files of `hc certify -o` must be the ones that
the report names. The expected values come from the meaning of the functions, by hand.

Example: python3 tools/test_run.py HC_ORACLE HC HC_HS HC_CHECK
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION, envelope  # noqa: E402
from fetch_scarb import executable as scarb_program  # noqa: E402

VALUES = """
#[derive(Copy, Drop)]
struct Point { x: u32, y: i8 }
#[derive(Copy, Drop)]
enum Shape { Dot, Line: u32, Box: (u32, u8) }

fn number(x: felt252) -> felt252 { x }
fn small(x: i8) -> i8 { x }
fn wide(x: u256) -> u256 { x }
fn flag(x: bool) -> bool { !x }
fn text(x: ByteArray) -> ByteArray { x }
fn list(x: Array<(u32, bool)>) -> Array<(u32, bool)> { x }
fn nested(x: Array<Array<u8>>) -> Span<Array<u8>> { x.span() }
fn span(x: Span<u256>) -> u256 { let mut t = 0; for v in x { t += *v; } t }
fn point(p: Point) -> Point { Point { x: p.x + 1, y: p.y } }
fn shape(n: u8) -> Shape {
    if n == 0 { Shape::Dot } else if n == 1 { Shape::Line(7) } else { Shape::Box((8, 9)) }
}
fn maybe(n: u32) -> Option<u32> { if n == 0 { None } else { Some(n) } }
fn either(n: u32) -> Result<(u32, u8), felt252> { if n == 0 { Err('zero') } else { Ok((n, 1)) } }
fn boxed(n: u32) -> Box<Point> { BoxTrait::new(Point { x: n, y: -1 }) }
fn unit(x: NonZero<felt252>) -> felt252 { x.into() }
fn whole(x: NonZero<u256>) -> u256 { x.into() }
fn divide(a: u32, b: NonZero<u32>) -> (u32, u32) { DivRem::div_rem(a, b) }
fn change(ref a: Array<u32>) -> u32 { a.append(4); a.len() }
fn grow(ref a: u32) { a += 1; }
fn changed(mut a: Array<u32>) -> (Array<u32>, u32) { let n = change(ref a); (a, n) }
fn nothing() {}
fn checked(x: u8) { assert!(x == 1); }
fn single(x: u8) -> (u8,) { (x,) }
fn fail() -> u32 { assert!(1 == 2, "a \\"quoted\\" text that is longer than one word of 31 bytes"); 1 }
fn words() { panic(array!['one', 2]) }
fn endless(x: u32) -> u32 { endless(x) }
fn say(x: u32) -> u32 { println!("say {x}"); x }
fn shaped(s: Shape) -> u32 { match s { Shape::Dot => 0, Shape::Line(x) => x, Shape::Box((x, _)) => x } }
mod deep { pub fn zero(x: u8) -> bool { x == 0 } }
"""

# Function, arguments, exit code, text of the answer.
CALLS = [
    ("number", ["7"], 0, "7"), ("number", ["-1"], 0, str(2**251 + 17 * 2**192)), ("number", ["'ab'"], 0, "24930"),
    ("number", ["0x1F"], 0, "31"), ("number", ["0o17"], 0, "15"), ("number", ["0b1_01"], 0, "5"),
    ("small", ["'a'"], 0, "97"), ("unit", ["7"], 0, "7"), ("whole", ["(0, 1)"], 0, str(2**128)),
    ("small", ["-128"], 0, "-128"), ("small", ["127"], 0, "127"),
    ("wide", [str(2**256 - 1)], 0, str(2**256 - 1)), ("wide", [str(2**128)], 0, str(2**128)),
    ("flag", ["true"], 0, "false"), ("flag", ["false"], 0, "true"),
    ("text", ['""'], 0, '""'), ("text", ['"' + "x" * 31 + '"'], 0, '"' + "x" * 31 + '"'),
    ("text", ['"' + "ab" * 40 + '"'], 0, '"' + "ab" * 40 + '"'),
    ("list", ["[]"], 0, "[]"), ("list", ["[(1, true), (2, false)]"], 0, "[(1, true), (2, false)]"),
    ("nested", ["[[1, 2], [], [3]]"], 0, "[[1, 2], [], [3]]"),
    ("span", ["[1, 2, 3]"], 0, "6"), ("point", ["(4, -5)"], 0, "Point(5, -5)"),
    ("shape", ["0"], 0, "Shape variant 0"), ("shape", ["1"], 0, "Shape variant 1(7)"),
    ("shape", ["2"], 0, "Shape variant 2(8, 9)"),
    ("maybe", ["0"], 0, "None"), ("maybe", ["3"], 0, "Some(3)"),
    ("either", ["0"], 0, "Err(2053468783, as text 'zero')"), ("either", ["5"], 0, "Ok(5, 1)"),
    ("boxed", ["6"], 0, "Point(6, -1)"), ("divide", ["17", "5"], 0, "(3, 2)"),
    ("changed", ["[1, 2, 3]"], 0, "([1, 2, 3, 4], 4)"), ("nothing", [], 0, "()"), ("checked", ["1"], 0, "()"),
    ("single", ["1"], 0, "(1,)"),
    ("fail", [], 1, '"a \\"quoted\\" text that is longer than one word of 31 bytes"'),
    ("words", [], 1, "'one', 2"), ("point", ["(4294967295, 0)"], 1, "'u32_add Overflow'"),
    ("deep::zero", ["0"], 0, "true"), ("say", ["3"], 0, "3"),
]

# Function, arguments, a part of the message.
WRONG = [
    ("small", ["128"], "from -128 to 127"), ("small", ["-129"], "from -128 to 127"),
    ("wide", [str(2**256)], "u256"), ("wide", ["-1"], "u256"), ("flag", ["1"], "does not fit the type bool"), ("flag", ["yes"], "cannot read"),
    ("number", [str(2**252)], "felt252"), ("number", ["'" + "x" * 32 + "'"], "felt252"),
    ("small", ["'abc'"], "from -128 to 127"), ("text", ["'a'"], "ByteArray"), ("unit", ["''"], "zero"), ("whole", ["(0, 0)"], "zero"),
    ("list", ["[(1, 2)]"], "bool"), ("list", ["[1]"], "(u32, bool)"), ("list", ["7"], "Array"),
    ("point", ["(1)"], "(u32, i8)"), ("divide", ["1", "0"], "zero"), ("shaped", ["1"], "cannot pass"),
    ("number", [], "takes 1 argument"), ("number", ["1", "2"], "takes 1 argument"),
    ("number", ["seven"], "cannot read"), ("missing", [], "no function has the name missing"),
    ("change", ["[1]"], "has a `ref` parameter"), ("grow", ["1"], "has a `ref` parameter"),
]

# Literals as they stand in a program. The official compiler says what they mean, or refuses them.
SHORT = ["''", "'a'", r"'a\n'", r"'\''", r"'\\'", r"'\"'", r"'\x41'", r"'\x7f'", r"'\0'", r"'\101'", r"'\60'", r"'\400'", r"'\u{41}'", r"'\u0041'",
         r"'\/'", r"'\b\f\r\t\v'", "'\"'", "'x, y'", "'\t'", "'" + "x" * 31 + "'", r"'\x01" + "x" * 31 + "'"]
TEXTS = ['""', r'"a\n"', r'"\""', r'"\\"', r'"\\n"', '"it\'s"', r'"\0"', r'"\0001"', r'"\x00\x7f"', '"' + r"\t" * 40 + '"', '"a, [b)"']
REFUSED = [r"'\q'", r"'\x4'", r"'\xe9'", r"'\u{e9}'", "'\u00e9'", r"'\x'", r"'\u{110000}'", r"'\u41'", r"'\8'", "'" + "x" * 32 + "'",
           r'"\q"', '"\u00e9"', r'"\xff"', r'"\u{}"']


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(f"FAIL {message}")


class Tests:
    def __init__(self, args: argparse.Namespace, work: Path) -> None:
        self.hc, self.work = args.hc, work
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("HC_")} | {
            "HC_ORACLE": args.oracle, "HC_HS": args.hs, "HC_CHECK": args.checker, "HC_SCARB": str(scarb_program(UPSTREAM_VERSION))}

    def call(self, *args) -> subprocess.CompletedProcess:
        return subprocess.run([self.hc, *map(str, args)], env=self.env, capture_output=True, text=True, timeout=600)

    def run(self, path: Path, *args, code: int = 0) -> dict:
        done = self.call("run", path, "--json", *args)
        require(done.returncode == code, f"hc run {args}: exit {done.returncode}, not {code}: {done.stdout}{done.stderr}")
        return envelope(done.stdout, "run", code)

    def refuse(self, path: Path, *args, text: str) -> None:
        done = self.call("run", path, *args)
        require(done.returncode == 2 and not done.stdout and done.stderr.startswith("error: ") and text in done.stderr,
                f"hc run {args}: exit {done.returncode}, expected `{text}`: {done.stdout}{done.stderr}")

    def error(self, *args) -> dict:
        """An error in the form that all commands share."""
        done = self.call("run", *args, "--json")
        require(done.returncode == 2 and not done.stderr, f"hc run {args}: {done}")
        answer = json.loads(done.stdout)
        require((answer["format"], answer["command"], answer["exit_code"]) == ("hc-error/v1", "run", 2), f"{answer}")
        return answer


def calls(t: Tests, path: Path, *options, certified: bool = False) -> None:
    for name, args, code, text in CALLS:
        answer = t.run(path, *options, "--entry", name, *args, code=code)
        require(answer["text"] == text, f"{name}{args}: {answer['text']}, not {text}")
        require(answer["certified"] is certified, f"{name}{args}: {answer}")
        require(answer["result"] == ("panicked" if code else "returned"), f"{name}{args}: {answer['result']}")
        # A function that neither loops nor calls another one has no gas counter.
        if name in ("span", "number"):
            counted = name == "span" and "--no-gas" not in options
            require((answer["gas"] is not None) == counted, f"{name}{args}: the gas {answer}")
        require(answer["steps"] > 0, f"{name}{args}: the steps {answer}")
    for name, args, text in WRONG:
        t.refuse(path, *options, "--entry", name, *args, text=text)


def certified(t: Tests, source: Path) -> None:
    """The files of a report, and only these."""
    out = t.work / "out"
    done = t.call("certify", source, "-o", out)
    require(done.returncode == 0, f"hc certify: {done.stdout}{done.stderr}")
    calls(t, out, certified=True)
    done = t.call("run", out, "--entry", "say", "3")
    lines = done.stdout.splitlines()
    require(done.returncode == 0 and lines[0] == "say 3" and lines[1].endswith("::say(3) = 3")
            and "certified code" in lines[-1] and "proves nothing" in lines[-1], f"the text: {done.stdout}")
    done = t.call("run", source, "--entry", "say", "3")
    require("Nothing checked the code" in done.stdout, f"a run without checks: {done.stdout}")
    t.refuse(out / "casm.json", "--entry", "number", "7", text="the directory of hc certify -o")
    t.refuse(out, "--no-gas", "--entry", "number", "7", text="for a source")
    t.refuse(out, "--edition", "2025_12", "--entry", "number", "7", text="for a source")
    for name in ("casm.json", "sierra.json"):
        changed = t.work / f"changed-{name}"
        shutil.copytree(out, changed)
        (changed / name).write_bytes((changed / name).read_bytes() + b" ")
        t.refuse(changed, "--entry", "number", "7", text="not the file that was certified")
    for key, value in (("result", "not-certified"), ("format", "other")):
        changed = t.work / f"changed-{key}"
        shutil.copytree(out, changed)
        report = json.loads((changed / "report.json").read_text())
        (changed / "report.json").write_text(json.dumps(report | {key: value}))
        t.refuse(changed, "--entry", "number", "7", text="no report of a certified program")
    # One key twice has two answers, and none of them counts.
    changed = t.work / "changed-twice"
    shutil.copytree(out, changed)
    text = (changed / "report.json").read_text()
    (changed / "report.json").write_text('{"result":"error",' + text[text.index("{") + 1:])
    t.refuse(changed, "--entry", "number", "7", text="duplicate JSON key at result")


def literals(t: Tests) -> None:
    """A text in the shell means what the same text in a program means for the official compiler."""
    functions = [f"fn s{n}() -> felt252 {{ {text} }}\n" for n, text in enumerate(SHORT)]
    functions += [f"fn t{n}() -> ByteArray {{ {text} }}\n" for n, text in enumerate(TEXTS)]
    source, out, echo = t.work / "literals.cairo", t.work / "literals", t.work / "echo.cairo"
    source.write_text("".join(functions))
    echo.write_text("fn number(x: felt252) -> felt252 { x }\nfn text(x: ByteArray) -> (ByteArray, u32) { let n = x.len(); (x, n) }\n")
    done = t.call("certify", source, "--frontend", "upstream", "-o", out)
    require(done.returncode == 0, f"the literals: {done.stdout}{done.stderr}")
    for n, text in enumerate(SHORT):
        want, found = t.run(out, "--entry", f"s{n}"), t.run(echo, "--entry", "number", text)
        require(want["values"] == found["values"], f"{text} is {want['values']} in a program, and {found['values']} for hc run")
    for n, text in enumerate(TEXTS):
        want, found = t.run(out, "--entry", f"t{n}"), t.run(echo, "--entry", "text", text)
        require(found["text"].rsplit(", ", 1)[0] == f"({want['text']}", f"{text} is {want['text']} in a program, and {found['text']} for hc run")
        # What is shown can be given again.
        again = t.run(echo, "--entry", "text", want["text"])
        require(again["text"] == found["text"], f"{want['text']} is not what it shows: {again['text']}")
    program = t.work / "refused.cairo"
    for text in REFUSED:
        entry, ty = ("text", "ByteArray") if text.startswith('"') else ("number", "felt252")
        program.write_text(f"fn main() -> {ty} {{ {text} }}\n")
        done = subprocess.run([t.env["HC_ORACLE"], "compile", program, "-o", t.work / "refused.json"], capture_output=True, text=True)
        require(done.returncode != 0, f"the official compiler accepts {text}")
        done = t.call("run", echo, "--entry", entry, text)
        require(done.returncode == 2 and not done.stdout, f"hc run accepts {text}: {done.stdout}")


def reports(t: Tests, source: Path) -> None:
    """A report in a project is no directory of `hc certify -o`, and no report replaces a file that a run reads."""
    project, out = t.work / "project", t.work / "kept"
    (project / "src").mkdir(parents=True)
    (project / "Scarb.toml").write_text('[package]\nname = "p"\nversion = "0.1.0"\nedition = "2024_07"\n\n'
                                        '[dependencies]\n\n[lib]\n')
    (project / "src/lib.cairo").write_text("fn twice(x: u32) -> u32 { x * 2 }\n")
    report = project / "report.json"
    for _ in range(2):
        done = t.call("certify", project, "--report", report)
        require(done.returncode == 0 and json.loads(report.read_text())["result"] == "certified", f"hc certify --report: {done}")
    require(t.run(project, "21")["text"] == "42", "a report in the project")
    done = t.call("certify", source, "-o", out)
    require(done.returncode == 0, f"hc certify -o: {done.stdout}{done.stderr}")
    for name in ("sierra.json", "casm.json", "report.json"):
        before = (out / name).read_bytes()
        t.refuse(out, "--entry", "number", "7", "--report", out / name, text="overlapping input or output")
        require((out / name).read_bytes() == before, f"--report replaced {name}")


def choices(t: Tests, source: Path) -> None:
    """Which function runs, and how it can end."""
    t.refuse(source, text="Choose one with --entry")
    done = t.call("run", source)
    require("values::list(Array<(u32, bool)>)" in done.stderr, f"the list of functions: {done.stderr}")
    one = t.work / "one.cairo"
    one.write_text("fn double(x: u32) -> u32 { x * 2 }\n")
    require(t.run(one, "21")["text"] == "42", "the only function")
    # The file of --report has the answer, and never replaces the program.
    file = t.work / "answer.json"
    done = t.call("run", one, "21", "--json", "--report", file)
    require(envelope(done.stdout, "run", 0, file)["text"] == "42", f"--report: {done}")
    t.refuse(one, "21", "--report", one, text="one.cairo")
    require("double" in one.read_text(), "--report replaced the program")
    done = t.call("run", source, "--entry", "fail")
    require(done.returncode == 1 and "\nnext: look for this text in " in done.stdout, f"a panic: {done}")
    # The place of a panic, through calls that the compiler keeps.
    deep = t.work / "deep.cairo"
    deep.write_text("#[inline(never)]\nfn take(xs: Array<u32>, at: u32) -> u32 { *xs[at] }\n"
                    "#[inline(never)]\nfn poor(x: u32) -> u32 { assert(x > 9, 'too poor'); x }\n"
                    "#[inline(never)]\nfn middle(x: u32) -> u32 { if x > 5 { take(array![1], x) } else { poor(x) } }\n"
                    "fn main(x: u32) -> u32 { middle(x) + 1 }\n")
    for options in ((), ("--no-gas",)):
        for arg, name, text in (("1", "poor", "look for this text"), ("6", "take", "core library")):
            answer = t.run(deep, *options, "--entry", "main", arg, code=1)
            own = [f for f in answer["raised"] if not f.startswith("core::")]
            require(own == [f"deep::deep::{f}" for f in (name, "middle", "main")], f"the place of a panic: {answer}")
            require(f"deep::deep::{name}" in answer["next"] and text in answer["next"], f"the next step: {answer}")
    done = t.call("run", deep, "--entry", "main", "1")
    require("\n  raised in deep::deep::poor, called by deep::deep::middle, called by deep::deep::main\n" in done.stdout,
            f"the place in the text: {done.stdout}")
    require(t.run(deep, "--entry", "poor", "10")["raised"] == [], "a result has no place of a panic")
    # That place comes from a second run, which must not print again.
    loud = t.work / "loud.cairo"
    loud.write_text('fn main(x: u8) { println!("once"); assert!(x < 3, "bad"); }\n')
    for options in ((), ("--no-gas",)):
        for arg, code in (("1", 0), ("5", 1)):
            done = t.call("run", loud, *options, arg)
            require(done.returncode == code and done.stdout.count("once") == 1, f"what a program prints: {done}")
            done = t.call("run", loud, *options, "--json", arg)
            require(done.returncode == code and done.stderr.count("once") == 1, f"what a program prints with --json: {done}")
    both = t.work / "both.cairo"
    both.write_text("fn helper(x: u32) -> u32 { x }\nfn main() -> u32 { helper(3) }\n")
    require(t.run(both)["function"].endswith("::main"), "main is the default")
    twice = t.work / "twice.cairo"
    twice.write_text("mod a { pub fn f() -> u8 { 1 } }\nmod b { pub fn f() -> u8 { 2 } }\n")
    t.refuse(twice, "--entry", "f", text="more than one function")
    require(t.run(twice, "--entry", "b::f")["text"] == "2", "a longer name")
    t.refuse(source, "--available-gas", "1", "--entry", "number", "7", text="gas before it starts")
    answer = t.run(source, "--available-gas", "200000", "--entry", "endless", "1", code=1)
    require(answer["text"] == "'Out of gas'" and "--available-gas" in answer["next"], f"no gas left: {answer}")
    answer = t.run(source, "--no-gas", "--entry", "endless", "1", code=1)
    require(answer["result"] == "stopped" and "steps" in answer["text"], f"an endless program: {answer}")
    warning = t.work / "warning.cairo"
    warning.write_text("fn main() -> u32 { let x = 1_u32; 2 }\n")
    done = t.call("run", warning)
    require(done.returncode == 0 and "unused variable x" in done.stderr, f"a warning: {done}")
    broken = t.work / "broken.cairo"
    broken.write_text("fn main() -> u32 { y }\n")
    t.refuse(broken, text=f"{broken}:1:20")
    answer = t.error(broken)
    require(answer["code"] == "build-failed" and "official compiler" in answer["next"], f"a refused program: {answer}")
    # A part of Cairo that our front end does not know is no fault of the program.
    unknown = t.work / "unknown.cairo"
    unknown.write_text('fn main() { assert_eq!(1_u8, 1_u8); }\n')
    done = t.call("run", unknown)
    require(done.returncode == 3 and done.stderr.startswith("unknown: ") and "code: unsupported" in done.stderr
            and "can still be right" in done.stderr, f"an unsupported program: {done}")
    empty = t.work / "empty.cairo"
    empty.write_text("fn f<T, +Drop<T>>(x: T) {}\n")
    t.refuse(empty, text="There is nothing to compile")
    # A wrong argument has one code and a next step, wherever it is found.
    for args in ((source, "--entry", "missing"), (source, "--entry", "small", "128"), (source, "--entry", "number"),
                 (source, "--available-gas", "1", "--entry", "number", "7"), (source, "-p", "absent", "--entry", "number", "7"),
                 (t.work / "answer.json",), (t.work,)):
        answer = t.error(*args)
        require(answer["code"] == "usage" and answer["next"], f"{args}: {answer}")
    # An option after the path or after the values is an option, and no value of the function.
    for args in (("--entries", "x"), ("--entry", "small", "-1", "--entries", "x")):
        answer = t.error(source, *args)
        require(answer["code"] == "usage" and "--entries" in answer["reason"], f"an unknown option: {answer}")
    done = t.call("run", source, "--entry", "small", "-1", "--json")
    require(done.returncode == 0 and json.loads(done.stdout)["values"], f"an option after the values: {done}")
    t.refuse(t.work / "absent.cairo", text="absent.cairo")
    contract = t.work / "contract.cairo"
    contract.write_text("#[starknet::contract]\nmod c {\n    #[storage]\n    struct Storage { x: u32 }\n"
                        "    #[external(v0)]\n    fn f(self: @ContractState) -> u32 { 1 }\n}\n")
    t.refuse(contract, text="does not call contracts")


def mistakes(t: Tests) -> None:
    """The first mistakes of a new user. The message must name what the user meant."""
    here = t.work / "mistakes"
    here.mkdir()
    (here / "total.cairo").write_text("fn main(x: u8) -> u8 { x }\nfn other() -> u8 { 1 }\n")
    (here / "build/target/dev").mkdir(parents=True)
    (here / "build/target/dev/a_A.contract_class.json").write_text("{}")

    def say(*args, code: str | None, says: str, status: int = 2) -> str:
        done = subprocess.run([t.hc, *args], env=t.env, cwd=here, capture_output=True, text=True, timeout=600)
        want = done.returncode == status and says in done.stderr and "\nnext: " in done.stderr
        require(want and (code is None or f"\ncode: {code}\n" in done.stderr), f"hc {args}: expected `{says}`: {done}")
        return done.stderr

    say("runn", "total.cairo", code="usage", says="use `hc run`")
    say("optimise", "total.cairo", code="usage", says="use `hc optimize`")
    say("total.cairo", code="usage", says="`hc run total.cairo`")
    say("gas", "dif", "a", "b", code="usage", says="use `hc gas diff OLD NEW`")
    say("run", code="usage", says="`hc run total.cairo`")
    say("optimize", "total.cairo", code="usage", says="--no-gas -o")
    say("optimize", "total.cairo", "-o", "out", code="usage", says="--no-gas for a program")
    say("optimize", "a_A.contract_class.json", "-o", "out", code="usage", says="next: add --contract")
    say("certify", "total.cairo", "--requre", "typed", code="usage", says="use --require,")
    say("certify", "total.cairo", "--require", "typd", code="usage", says="use typed,")
    for command in ("run", "facts", "panics", "bound"):
        text = say(command, "total.cario", code="missing-file", says="next: use total.cairo, if you mean this one")
        require("\nhelp: hc explain missing-file\n" in text, text)
    (here / "old.cairo").write_text("fn main() {}\n")
    say("diff", "total.cario", "old.cairo", code="missing-file", says="next: use total.cairo,")
    # The other version is not what the user meant: that would compare a file with itself.
    text = say("diff", "total.cario", "total.cairo", code="missing-file", says="total.cario does not exist")
    require("use total.cairo," not in text, text)
    say("run", "nothing-like-it.cairo", code="missing-file", says=str(here))
    say("run", "total.cairo", "--entry", "mian", code="usage", says="next: use --entry main,")
    say("run", "total.cairo", "--entry", "main", code="usage", says="one value for each parameter")
    say("run", "total.cairo", "--entry", "main", "700", code="usage", says="next: write each value as in Cairo")
    say("run", "total.cairo", "--entry", "other", "7", code="usage", says="next: leave out the values")
    # Little in common with --no-gas, which compiles another program.
    say("run", "total.cairo", "--bogus", code="usage", says="next: `hc run --help` lists the arguments")
    (here / "proj").mkdir()
    text = say("review", "proj", "proj3", code="usage", says="proj3 does not exist")
    require("use proj," not in text, text)
    (here / "build/Scarb.toml").write_text("")
    say("facts", "build", code="usage", says="next: give build/target/dev, ")
    say("bound", "build/target/dev", code="usage", says="next: give build/target/dev/a_A.contract_class.json")
    say("optimize", "total.cairo", "--no-gas", "-o", "build", code="output-exists", says="nothing in it was changed".capitalize())
    # Another version of Scarb is no answer about the bundle or the program.
    (here / "scarb").write_text("#!/bin/sh\necho 'scarb 2.1.0 (x)'\n")
    (here / "scarb").chmod(0o755)
    before, t.env = t.env, t.env | {"HC_SCARB": str(here / "scarb")}
    say("run", "build", code="wrong-version", says="set HC_SCARB")
    done = t.call("certify", here / "build", "--json")
    require(done.returncode == 2 and json.loads(done.stdout)["code"] == "wrong-version", f"another Scarb: {done}")
    t.env = before
    # The text of an explanation is the one of the page.
    done = t.call("explain", "wrong-version")
    require(done.returncode == 0 and done.stdout.startswith("wrong-version\n") and "docs/errors.md" in done.stdout, f"{done}")
    require("OBL-COMPLETE" in t.call("explain", "refused: OBL-COMPLETE: x").stdout, "a code in a message")
    require("stale-class" in t.call("explain").stdout, "the list of codes")
    require(t.call("explain", "").stdout == t.call("explain").stdout, "an empty word is no word")
    require("use after move" in t.call("explain", "E3001").stdout, "a code of the compiler")
    require("sierra-to-casm" in t.call("explain", "typed-family").stdout, "a claim that stands on its own")
    say("explain", "stale-clas", code="usage", says="use `hc explain stale-class`")
    say("explain", "nothing like that", code="usage", says="no page explains")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hc", "hs", "checker"):
        parser.add_argument(name, type=lambda p: str(Path(p).resolve(strict=True)))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-run-test-") as folder:
        t = Tests(args, Path(folder).resolve())
        source = t.work / "values.cairo"
        source.write_text(VALUES)
        mistakes(t)
        choices(t, source)
        calls(t, source)
        calls(t, source, "--no-gas")
        certified(t, source)
        literals(t)
        reports(t, source)
    print(f"hc run: ok ({len(CALLS)} calls and {len(WRONG)} wrong calls, on three kinds of code)")


if __name__ == "__main__":
    main()
