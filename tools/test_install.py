"""Check that the installer reports missing and wrong tools, and replaces programs safely.

Fake programs stand in for the toolchains. Nothing is built or downloaded.
"""

import ast
from contextlib import redirect_stderr, redirect_stdout
import io
import os
from pathlib import Path
import sys
import tempfile
from unittest import TestCase, main
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import install  # noqa: E402

RUST = install.pinned("rs/rust-toolchain.toml", r'^channel = "([^"]+)"')
GHC = install.pinned("hs/cabal.project", r"^with-compiler: ghc-(\S+)")
LEAN = install.pinned("checker/lean-toolchain", r"^(\S+)")
GOOD = {
    "cargo": f"cargo {RUST} (test)",
    "rustc": f"rustc {RUST} (test)",
    "rustup": f"stable-test\n{RUST}-test",
    f"ghc-{GHC}": GHC,
    "cabal": install.TESTED_CABAL,
    "lake": "Lake version test",
    "lean": f"Lean (version {LEAN.rpartition(':v')[2]}, test)",
    "elan": LEAN,
}


class Install(TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.root = Path(root.name)
        self.tools = self.root / "tools"
        self.tools.mkdir()
        environment = patch.dict(os.environ, {"PATH": str(self.tools)})
        environment.start()
        self.addCleanup(environment.stop)
        for name, output in GOOD.items():
            self.fake(name, output)

    def fake(self, name, output, code=0):
        path = self.tools / name
        path.write_text(f"#!/bin/sh\n/bin/cat <<'END'\n{output}\nEND\nexit {code}\n")
        path.chmod(0o755)

    def report(self, check):
        result = check()
        return result.ok, "\n".join(result.lines())

    def refused(self, check, *words):
        ok, text = self.report(check)
        self.assertFalse(ok)
        self.assertIn("PROBLEM", text)
        for word in words:
            self.assertIn(word, text)

    def test_exact_versions(self):
        for check in (install.check_rust, install.check_ghc, install.check_cabal, install.check_lean):
            with self.subTest(check=check.__name__):
                self.assertTrue(check().ok)

    def test_missing(self):
        for name in GOOD:
            (self.tools / name).unlink()
        self.refused(install.check_rust, "https://rustup.rs", f"rustup toolchain install {RUST}")
        self.refused(install.check_ghc, f"ghcup install ghc {GHC}")
        self.refused(install.check_cabal, f"ghcup install cabal {install.TESTED_CABAL}")
        self.refused(install.check_lean, "elan", LEAN)

    def test_wrong_versions(self):
        # 1.96.0 must not match another patch release or the moving 1.96 channel.
        self.fake("rustup", f"{RUST}1-test\n{RUST.rpartition('.')[0]}-test")
        self.refused(install.check_rust, f"rustup toolchain install {RUST}")
        self.fake("rustup", GOOD["rustup"])
        self.fake("rustc", "rustc 1.80.0 (hides rustup)")
        self.refused(install.check_rust, "rustc 1.80.0", "first on PATH")
        self.fake("elan", "leanprover/lean4:v4.0.0")
        self.refused(install.check_lean, f"elan toolchain install {LEAN}")
        self.fake("elan", "", code=1)
        self.fake("lean", "Lean (version 4.0.0, test)")
        self.refused(install.check_lean, "4.0.0")
        self.fake("cabal", "3.4.0.0")
        result = install.check_cabal()
        self.assertTrue(result.warning and not result.ok)
        with patch.object(install.platform, "python_version", return_value="3.9.6"), \
                patch.object(install.sys, "version_info", (3, 9, 6)):
            self.refused(install.check_python, "3.9.6", "3.12 or newer")

    def test_platforms(self):
        for system, machine, stops in (("Darwin", "arm64", False), ("Linux", "x86_64", False), ("Windows", "AMD64", True)):
            with self.subTest(system=system), patch.object(install.platform, "system", return_value=system), \
                    patch.object(install.platform, "machine", return_value=machine):
                result = install.check_platform()
                self.assertEqual(result.ok, (system, machine) in install.TESTED_PLATFORMS)
                self.assertEqual(not result.ok and not result.warning, stops)

    def test_every_problem_is_reported_before_building(self):
        (self.tools / "cargo").unlink()
        (self.tools / f"ghc-{GHC}").unlink()
        out, err = io.StringIO(), io.StringIO()

        def available_linker():
            return install.Check("C linker", "", "test", True)

        # doctor iterates the functions cached in CHECKS at import time.
        checks = tuple(available_linker if check is install.check_linker else check for check in install.CHECKS)
        with patch.object(sys, "argv", ["install.py"]), redirect_stdout(out), redirect_stderr(err), \
                patch.object(install, "CHECKS", checks), \
                patch.object(install, "build", side_effect=AssertionError("built with missing tools")):
            self.assertEqual(install.main(), 1)
        self.assertEqual(out.getvalue().count("PROBLEM"), 2)
        self.assertIn("2 problems to fix: Rust, GHC", err.getvalue())

    def test_failed_step_names_the_command(self):
        with redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(install.InstallError, r"exit code 3[\s\S]*step/sh[\s\S]*try this"):
                step = self.root / "step"
                step.mkdir()
                (step / "sh").write_text("#!/bin/sh\nexit 3\n")
                (step / "sh").chmod(0o755)
                install.run("Test", [step / "sh"], hint="try this")

    def test_install_replaces_programs(self):
        source, target = self.root / "hc", self.root / "bin"
        source.write_text("new")
        target.mkdir()
        (target / "hc").write_text("old")
        with (target / "hc").open() as running:
            install.install({"hc": source}, target)
            self.assertEqual(running.read(), "old")
        self.assertEqual((target / "hc").read_text(), "new")
        self.assertTrue(os.access(target / "hc", os.X_OK))
        self.assertEqual([path.name for path in target.iterdir()], ["hc"])
        with self.assertRaisesRegex(install.InstallError, "make install PREFIX="):
            install.install({"hc": source}, source / "bin")

    def test_the_reports_get_the_commit(self):
        commit = "0123456789abcdef" * 2 + "01234567"
        for changes, expected in (("", commit), (" M rs/Cargo.toml", commit + " with local changes")):
            (self.tools / "git").write_text(f"#!/bin/sh\n[ $1 = rev-parse ] && echo {commit} || echo '{changes}'\n")
            (self.tools / "git").chmod(0o755)
            self.assertEqual(install.commit(), expected)
        # A downloaded archive has no repository, and a computer can lack git.
        self.fake("git", "", code=128)
        self.assertEqual(install.commit(), "unknown")
        (self.tools / "git").unlink()
        self.assertEqual(install.commit(), "unknown")

    def test_old_python_can_start_the_script(self):
        ast.parse(Path(install.__file__).read_text(), feature_version=(3, 6))


if __name__ == "__main__":
    main()
