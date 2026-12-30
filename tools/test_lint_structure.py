"""Test the rule TRACKED of tools/lint_structure.py on small repositories.

Usage: python3 -I tools/test_lint_structure.py
"""

from __future__ import annotations

from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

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

    def test_source_receipt_identity_has_one_consumer(self):
        decoder = "rs/hc-cli/src/certify/cairo.rs"
        label, = lint_structure.PUBLIC_LABELS[decoder]
        with patch.object(lint_structure, "REPO", self.root), patch.object(lint_structure, "fail") as fail:
            self.add(decoder, label)
            lint_structure.check_impl_deps()
            fail.assert_not_called()
            for bad in (label * 2, label.replace(".follows", ".other"), label + "\nuse HairyCairoChecker;"):
                self.add(decoder, bad)
                lint_structure.check_impl_deps()
                self.assertTrue(fail.called)
                fail.reset_mock()
            self.add(decoder, label)
            self.add("rs/other.rs", label)
            lint_structure.check_impl_deps()
            self.assertTrue(fail.called)

    def test_build_output(self):
        # The first one is the directory that a merge once added.
        names = ["rs/oracle-219/target/release/libx.rlib", "rs/target/.rustc_info.json", "hs/dist-newstyle/cache/plan.json",
                 "spec/.lake/build/x.trace", "build/report.json", "tools/__pycache__/a.txt", "lib/x.o", "lib/x.olean",
                 "rs/x/build/out.txt", "bin/x.exe", "web/x.wasm", "lib/x.jar"]
        for name in names:
            self.add(name, "x")
        self.assertEqual(sorted(self.problems()), sorted(f"{name} is build output" for name in names))

    def test_compiled(self):
        for start in (b"\xcf\xfa\xed\xfe", b"\xce\xfa\xed\xfe", b"\0asm"):
            self.add("bin/tool", start + bytes(20))
            self.assertEqual(self.problems(), ["bin/tool is a compiled program"])

    def test_size(self):
        self.add("data/ok.json", b" " * lint_structure.MAX_TRACKED)
        self.assertEqual(self.problems(), [])
        self.add("data/big.json", b" " * (lint_structure.MAX_TRACKED + 1))
        self.assertEqual(len(self.problems()), 1)

    def test_private_paths(self):
        texts = {}
        for n, path in enumerate((HOME, LINUX, SCRATCH, SHARED, FOLDERS, "C:" + "\\Us" + "ers\\x")):
            for k, text in enumerate((f"one\nsee {path}/x.json", f'{{"command": "{path}/run"}}', f"file://{path}/x", f"--lib={path}/x",
                         f"cc -I{path}/x", f"cc -L{path}/x", f'{{"log": "error\\n{path}/x"}}', f"\x1b[1;31m{path}/x",
                         f"\\u001b[0m{path}/x", '"' + path.replace("/", "\\/") + '\\/x"', f"-I{path}/x",
                         f"cc -isystem{path}/x", f"\x1b[K{path}/x", f"\x1b[m{path}/x",
                         "file%3A%2F%2F" + path.replace("/", "%2F") + "%2Fx", "?p=" + path.replace("/", "%2F"))):
                texts[f"f{n}-{k:02}.txt"] = text
        # One file for each text, so that git runs once and not once for each text.
        for name, text in texts.items():
            (self.root / name).write_bytes(text.encode())
        self.git("add", "-f", *texts)
        found = self.problems()
        for name, text in texts.items():
            with self.subTest(text=text):
                own = [problem for problem in found if problem.startswith(name + ":")]
                self.assertEqual(len(own), 1, own)
                self.assertIn("private path", own[0])
        self.assertEqual(len(found), len(texts))
        for name in texts:
            (self.root / name).write_text("clean")
        self.assertEqual(self.problems(), [])
        self.add("folded.txt", "projects/" + HOME.replace("/", "-") + "-code/x")
        self.assertEqual(len(self.problems()), 1)
        self.add("folded.txt", "clean")
        self.add("binary.dat", b"\0\xff" + HOME.encode() + b"/x\0")
        self.assertEqual(len(self.problems()), 1)

    def test_the_quick_search_finds_the_same(self):
        """`private_path` reads only parts of a file. A plain search must find the same place."""
        pick = random.Random(7)
        junk = [b"/", b"\\/", b"%2F", b"x", b"-", b"-I", b"-isystem", b"-iquote", b"C:", b"\\", b".", b" ", b"\\n", b"%3A",
                b"\x1b[K", b"\x1b[1m", b"\n", b"~", b"\xff", b"1", b'"', b"}", *lint_structure.PRIVATE_WORDS]
        paths = [HOME, LINUX, SCRATCH, SHARED, FOLDERS, "/pri" + "vate" + FOLDERS, "/var/tm" + "p/x", "C:" + "\\Us" + "ers\\x",
                 HOME.replace("/", "-") + "-x"]
        found = 0
        for _ in range(40000):
            parts = [pick.choice(junk) for _ in range(pick.randrange(6))]
            for _ in range(pick.randrange(3)):
                path = pick.choice(paths).replace("/", pick.choice(["/", "/", "\\/", "%2F"])).encode()
                parts.insert(pick.randrange(len(parts) + 1), path[:pick.randrange(len(path) + 1)] if pick.random() < 0.2 else path)
            data = b"".join(parts)
            slow, quick = lint_structure.PRIVATE_PATH.search(data), lint_structure.private_path(data)
            self.assertEqual(slow and slow.span(), quick and quick.span(), data)
            found += slow is not None
        self.assertGreater(found, 5000)

    def test_lean_comments(self):
        for text, code in (("a -- b\nc", "a \nc"), ("a /- b /- c -/ d -/ e", "a  e"), ("a /- b", "a "), ("a -/ b", "a -/ b"),
                           ("a /-/ b -/ c", "a  c"), ("a /- -- -/ b", "a  b"), ("-- a /- b\nc -/", "\nc -/"), ("a -- b", "a "),
                           ("a -/- b -/ c", "a - c"), ("a --/ b\n/- c -/d", "a \nd")):
            self.assertEqual(lint_structure.strip_lean_comments(text), code)

    def test_partial_runs(self):
        quick = "quick: rs\n\tpython3 -I tools/quick.py\n"
        whole = ".PHONY: quick\nconform:\n\tpython3 -I tools/test_x.py $(HC) \\\n\t  --strict\n\tcabal build --only-dependencies\n"
        self.assertEqual(lint_structure.partial_runs(quick + whole), [])
        for text in ("conform:\n\tpython3 -I tools/test_x.py --only a\n", "check: conform quick\n", "ci:\n\t$(MAKE) quick\n",
                     "check:\n\tpython3 -I tools/quick.py\n", "ARGS := --only a\n",
                     "conform:\n\tpython3 -I tools/test_x.py $(HC) \\\n\t  --only=a\n"):
            self.assertEqual(len(lint_structure.partial_runs(quick + whole + text)), 1, text)

    def test_untracked_files_are_ignored(self):
        (self.root / "note.txt").write_text(HOME)
        self.assertEqual(self.problems(), [])

    def test_link(self):
        (self.root / "link").symlink_to(HOME)
        self.git("add", "link")
        self.assertEqual(self.problems(), ["link links to a private path"])


if __name__ == "__main__":
    unittest.main()
