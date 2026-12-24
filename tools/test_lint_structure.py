"""Test the rule TRACKED of tools/lint_structure.py on small repositories.

Usage: python3 -I tools/test_lint_structure.py
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lint_structure  # noqa: E402

# Joined here, because the rule reads this file too.
HOME = "/Us" + "ers/somebody"
LINUX = "/ho" + "me/somebody"
SCRATCH = "/pri" + "vate/tm" + "p/session/7"
SHARED = "/tm" + "p/run"
FOLDERS = "/var/fol" + "ders/ab/cd"


class Tracked(unittest.TestCase):
    def setUp(self):
        self.work = tempfile.TemporaryDirectory()
        self.addCleanup(self.work.cleanup)
        self.root = Path(self.work.name)
        self.git("init", "-q")
        self.add("README.md", "text\n")

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True)

    def add(self, name, content):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content if isinstance(content, bytes) else content.encode())
        self.git("add", "-f", name)

    def problems(self):
        return lint_structure.tracked_problems(self.root)

    def test_clean(self):
        self.add("docs/a.md", "~/.cache/x $WORK/tm" + "p/x a/tm" + "p/b https://example.org/ho" + "me/page /path/to/x\n")
        self.add("src/target.rs", "// the word target alone is allowed\n")
        self.assertEqual(self.problems(), [])

    def test_build_output(self):
        # The first one is the directory that a merge once added.
        names = ["rs/oracle-219/target/release/libx.rlib", "rs/target/.rustc_info.json", "hs/dist-newstyle/cache/plan.json",
                 "spec/.lake/build/x.trace", "build/report.json", "tools/__pycache__/a.txt", "lib/x.o", "lib/x.olean"]
        for name in names:
            self.add(name, "x")
        self.assertEqual(sorted(self.problems()), sorted(f"{name} is build output" for name in names))

    def test_compiled(self):
        self.add("bin/tool", b"\xcf\xfa\xed\xfe" + bytes(20))
        self.assertEqual(self.problems(), ["bin/tool is a compiled program"])

    def test_size(self):
        self.add("data/ok.json", b" " * lint_structure.MAX_TRACKED)
        self.assertEqual(self.problems(), [])
        self.add("data/big.json", b" " * (lint_structure.MAX_TRACKED + 1))
        self.assertEqual(len(self.problems()), 1)

    def test_private_paths(self):
        for n, path in enumerate((HOME, LINUX, SCRATCH, SHARED, FOLDERS, "C:" + "\\Us" + "ers\\x")):
            for text in (f"one\nsee {path}/x.json", f'{{"command": "{path}/run"}}', f"file://{path}/x", f"--lib={path}/x"):
                with self.subTest(text=text):
                    self.add(f"f{n}.txt", text)
                    found = self.problems()
                    self.assertEqual(len(found), 1, found)
                    self.assertIn("private path", found[0])
            self.add(f"f{n}.txt", "clean")
        self.add("binary.dat", b"\0\xff" + HOME.encode() + b"/x\0")
        self.assertEqual(len(self.problems()), 1)

    def test_untracked_files_are_ignored(self):
        (self.root / "note.txt").write_text(HOME)
        self.assertEqual(self.problems(), [])

    def test_link(self):
        (self.root / "link").symlink_to(HOME)
        self.git("add", "link")
        self.assertEqual(self.problems(), ["link links to a private path"])


if __name__ == "__main__":
    unittest.main()
