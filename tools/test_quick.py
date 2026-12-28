"""Tests for tools/quick.py and tools/_groups.py: a partial run never looks like a whole one, and no failure is lost.

Usage: python3 -I tools/test_quick.py
"""

from __future__ import annotations

import argparse
import contextlib
import io
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _groups  # noqa: E402
from _common import REPO  # noqa: E402
import quick  # noqa: E402

MAKEFILE = (REPO / "Makefile").read_text()
KNOWN = {name: command for _, name, command in reversed(list(quick.recipes(MAKEFILE)))}
VALUES = {name: name.lower() for name in ("HC", "HC_ORACLE", "HC_CONFORM", "HC_CHECK", "HC_HS", "HC_OPT", "HC_SYNTAX", "RS_BIN",
                                          "RUNNERS", "USER_TOOLS", "CORPUS", "PROFILE", "SCRATCH")} | {"PYTHON": "python3 -I"}


def names(files: list[str]) -> list[str]:
    return [step.title() for step in quick.plan(files, KNOWN, VALUES)[0]]


class Groups(unittest.TestCase):
    def selection(self, *words: str):
        parser = argparse.ArgumentParser()
        selection = _groups.Selection(parser, ["one", "two-a", "two-b"], {"both": ["two-*"]})
        with contextlib.redirect_stderr(io.StringIO()):
            selection.read(parser.parse_args(words).only)
        return selection

    def said(self, selection) -> str:
        with contextlib.redirect_stdout(io.StringIO()) as out:
            selection.summary("all passed")
        return out.getvalue()

    def test_whole_run(self):
        self.assertEqual(self.selection().chosen, ["one", "two-a", "two-b"])
        self.assertEqual(self.said(self.selection()), "all passed\n")

    def test_partial_run_says_so(self):
        for words, chosen in ((["--only", "one"], ["one"]), (["--only", "both"], ["two-a", "two-b"]),
                              (["--only=two-b,one"], ["one", "two-b"]), (["--only", "one", "--only", "two-a"], ["one", "two-a"]),
                              (["--only", "*"], ["one", "two-a", "two-b"])):
            selection = self.selection(*words)
            self.assertEqual(selection.chosen, chosen)
            text = self.said(selection)
            self.assertTrue(text.startswith("PARTIAL, not a result of ") and "all passed" not in text, text)
            for group in set(selection.groups) - set(chosen):
                self.assertIn(group, text.split("Not run: ")[1])

    def test_a_typo_is_an_error(self):
        # A short form of the option would get past the lint of the Makefile.
        for words in (["--only", "three"], ["--only", ""], ["--only", "one,"], ["--onl", "one"]):
            with self.assertRaises(SystemExit) as stopped:
                self.selection(*words)
            self.assertEqual(stopped.exception.code, 2, words)

    def test_an_area_names_groups(self):
        with self.assertRaises(ValueError):
            _groups.Selection(argparse.ArgumentParser(), ["one"], {"area": ["two"]})

    def test_every_failure_counts(self):
        def fail(text):
            raise ValueError(text)

        for bad in (["b"], ["a", "c"]):
            pool = _groups.Pool(2)
            for group in "abc":
                pool.submit(group, fail if group in bad else str, f"fault {group}")
            with contextlib.redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit) as stopped:
                pool.finish()
            self.assertIn(f"{len(bad)} of 3 tasks failed, in {', '.join(bad)}", str(stopped.exception.code))
            self.assertIn(f"--only {','.join(bad)}", str(stopped.exception.code))
            for group in bad:
                self.assertIn(f"fault {group}", err.getvalue())

    def test_a_script_that_stops_is_a_failure(self):
        pool = _groups.Pool(1)
        pool.submit("a", sys.exit, "stopped")
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            pool.finish()

    def test_tasks_can_add_tasks(self):
        pool, done = _groups.Pool(1), []
        pool.submit("a", lambda: pool.submit("b", lambda: pool.submit("c", done.append, 1)))
        pool.finish()
        self.assertEqual(done, [1])

    def test_map(self):
        for workers in (1, 2, 5):
            pool, seen, lock = _groups.Pool(workers), [], threading.Lock()

            def double(n):
                with lock:
                    seen.append(n)
                if n == 70:
                    raise ValueError("fault 70")
                return 2 * n

            # Tasks that all use the pool themselves do not wait for each other for ever.
            results = pool.map(lambda n: pool.map(double, range(n, n + 10)), (0, 10, 20))
            self.assertEqual(sum(results, []), [2 * n for n in range(30)])
            self.assertEqual(sorted(seen), list(range(30)))
            self.assertEqual(pool.map(double, []), [])
            with self.assertRaisesRegex(ValueError, "fault 70"):
                pool.map(double, range(60, 80))


class Quick(unittest.TestCase):
    def test_each_rule_names_files_and_groups(self):
        tracked = subprocess.run(["git", "ls-files"], cwd=REPO, capture_output=True, text=True, check=True).stdout.split("\n")
        groups: dict[str, set[str]] = {}
        for patterns, scripts in quick.RULES:
            for pattern in patterns.split():
                self.assertTrue(any(quick.fits(file, pattern) for file in tracked), f"no file fits {pattern}")
            for script, _, chosen in (name.partition(":") for name in scripts.split()):
                self.assertIn(script, KNOWN)
                if chosen:
                    if script not in groups:
                        out = subprocess.run([sys.executable, "-I", REPO / "tools" / script, "--list"], capture_output=True, text=True,
                                             check=True).stdout
                        groups[script] = {line.split(" = ")[0] for line in out.splitlines()}
                    self.assertLessEqual(set(chosen.split(",")), groups[script])
        self.assertLessEqual(set(quick.SECONDS), set(KNOWN))

    def test_the_makefile_gives_each_variable(self):
        rule = MAKEFILE.split("\nquick: ")[1].split("\n\n")[0]
        given = dict.fromkeys(re.findall(r"--set '(\w+)=", rule), "x")
        for _, scripts in quick.RULES:
            for name in scripts.split():
                quick.expand(KNOWN[name.partition(":")[0]], given)
        for name in quick.SECONDS:
            quick.expand(KNOWN[name], given)

    def test_files_with_unit_tests_only(self):
        self.assertEqual(quick.plan(["rs/hc-conform/src/main.rs", "rs/hc-cli/src/gas/mod.rs"], KNOWN, VALUES)[3], ["rs/hc-conform/src/main.rs"])

    def test_no_group_is_forgotten(self):
        # A merge can bring a new test without its name in GROUPS. Then nothing would call it.
        for path in (REPO / "tools").glob("*.py"):
            text = path.read_text()
            if "from _groups import" in text and path.name != "test_quick.py":
                unused = [name for name in re.findall(r"^def (\w+)", text, re.M) if len(re.findall(rf"\b{name}\b", text)) < 2]
                self.assertEqual(unused, [], path.name)

    def test_commands_come_from_the_makefile(self):
        text = "a:\n\t$(PYTHON) tools/x.py $(HC) \\\n\t  --jobs $(or $(JOBS),4)\nb: a\n\tHC=$(HC) $(PYTHON) tools/y.py\n"
        text += "w:\n\t$(PYTHON) tools/z.py --write\n"
        rows = list(quick.recipes(text))
        self.assertEqual([row[:2] for row in rows], [("a", "x.py"), ("b", "y.py")])
        self.assertEqual(quick.expand(rows[0][2], VALUES), ["python3", "-I", "tools/x.py", "hc", "--jobs", "4"])
        self.assertEqual(quick.expand(rows[0][2], VALUES | {"JOBS": "8"})[-1], "8")
        self.assertEqual(quick.expand(rows[1][2], VALUES), ["env", "HC=hc", "python3", "-I", "tools/y.py"])
        with self.assertRaises(ValueError):
            quick.expand("$(PYTHON) tools/x.py $(UNKNOWN)", VALUES)
        text += "check: a\n\t$(MAKE) b\n"
        self.assertEqual(quick.targets(text, "check"), {"check", "a", "b"})
        self.assertEqual(quick.left_out(text, {"x.py"}), {"b": ["y.py"]})
        self.assertEqual(quick.left_out(text, set(), "a"), {"a": ["x.py"]})
        self.assertLessEqual({"conform", "test-assurance", "test-lean", "lint-structure"}, set(quick.left_out(MAKEFILE, set())))

    def test_builds_come_before_their_tests(self):
        steps, unknown, _, _ = quick.plan(["rs/hc-cli/src/same/mod.rs", "checker/HairyCairoChecker/Same/Build.lean", "nothing.xyz"], KNOWN, VALUES)
        order = [step.name for step in steps]
        self.assertEqual(unknown, ["nothing.xyz"])
        for step in steps:
            for need in step.needs:
                self.assertLess(order.index(f"make {need}"), order.index(step.name), step.name)
        for name in ("lint_structure.py", "cargo fmt --check", "make rs", "make lean", "make audit-axioms", "cargo clippy hc-cli",
                     "cargo test hc-cli", "check_same.py", "check_same_command.py"):
            self.assertIn(name, order)

    def test_the_corpus_is_made_again_if_its_tools_change(self):
        for file, again in (("tools/check_improvement.py", False), ("rs/hc-oracle/src/lib.rs", True), ("conformance/corpus/fib/program.cairo", True)):
            steps = quick.plan([file, "tools/check_improvement.py"], KNOWN, VALUES)[0]
            (corpus,) = [step for step in steps if step.name == "make corpus"]
            self.assertEqual(corpus.command == ["make", "corpus"], again, file)

    def test_groups_add_up(self):
        self.assertIn("test_certify.py --only class,source", names(["rs/hc-cli/src/certify/adapters.rs", "rs/hc-cli/src/certify/calls.rs"]))
        self.assertIn("test_bound.py --only command,forged", names(["checker/HairyCairoChecker/Gas/Any.lean"]))
        self.assertIn("check_diff_command.py", names(["rs/hc-cli/src/diff/pairs.rs"]))
        # One file needs the whole script, so all of it runs.
        self.assertIn("test_bound.py", names(["checker/HairyCairoChecker/Gas/Any.lean", "rs/hc-cli/src/gas/bound/mod.rs"]))
        self.assertIn("test_docs.py --run --only docs/certify.md", names(["docs/certify.md"]))
        # A page of the path for a contract also runs after the pages before it.
        self.assertIn("test_docs.py --run --only docs/guide/README.md,docs/guide/ci.md", names(["docs/guide/ci.md"]))
        self.assertIn("make test-rs", names(["rs/Cargo.lock"]))
        self.assertNotIn("make test-rs", names(["rs/hc-core/Cargo.toml"]))

    def test_a_failed_build_stops_its_tests(self):
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            marks = [temp / name for name in ("good", "after")]
            steps = [quick.Step("make rs", ["false"]), quick.Step("uses rs", ["touch", str(marks[1])], {"rs"}),
                     quick.Step("other", ["touch", str(marks[0])])]
            old = quick.plan, quick.changed, quick.LOGS, quick.REPO, sys.argv
            quick.plan, quick.changed = lambda *_: (steps, [], [], []), lambda _: ("main", ["a"])
            quick.LOGS, sys.argv = quick.REPO / "build/quick-test", ["quick.py"]
            try:
                with contextlib.redirect_stdout(io.StringIO()) as out:
                    self.assertEqual(quick.main(), 1)
                self.assertTrue(marks[0].exists() and not marks[1].exists())
                self.assertRegex(out.getvalue(), "FAILED. This is a PARTIAL test")
                self.assertRegex(out.getvalue(), "Not run after a failure: uses rs")
                steps[0].command = ["true"]
                with contextlib.redirect_stdout(io.StringIO()) as out:
                    self.assertEqual(quick.main(), 0)
                self.assertRegex(out.getvalue(), "ok. This is a PARTIAL test and not make check")
                self.assertTrue(marks[1].exists())
            finally:
                for log in quick.LOGS.glob("*"):
                    log.unlink()
                if quick.LOGS.is_dir():
                    quick.LOGS.rmdir()
                quick.plan, quick.changed, quick.LOGS, quick.REPO, sys.argv = old


if __name__ == "__main__":
    unittest.main()
