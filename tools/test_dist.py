"""Check that the tools for the download refuse private paths, unknown licences and changed archives.

Small text files stand in for the programs. Nothing is built, downloaded or run.
"""

from hashlib import sha256
from pathlib import Path
import sys
import tarfile
import tempfile
from unittest import TestCase, main
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _notices as notices  # noqa: E402
import check_dist  # noqa: E402
import dist  # noqa: E402
import test_docs  # noqa: E402
from package_preview import encode, pack  # noqa: E402

def path_of(*names):
    """A path that is not in one piece in this file, because the structure lint refuses private paths."""
    return "/".join(("", *names))


HOME = path_of("Users", "somebody")


class Paths(TestCase):
    def test_found_inside_other_text(self):
        for path in (HOME + "/code/x.rs", path_of("private", "tmp", "a"), path_of("home", "runner", "work"),
                     path_of("opt", "homebrew", "lib")):
            for before in (b"", b"\0", b"word"):
                with self.subTest(path=path, before=before):
                    self.assertEqual(dist.private_paths(before + path.encode() + b"\0rest"), [path])

    def test_not_found(self):
        for text in (b"/usr/lib/libSystem.B.dylib", b"/rustc/1234/library", b"/cargo/registry", b"src/private/de.rs"):
            self.assertEqual(dist.private_paths(text), [])

    def test_own_words(self):
        self.assertEqual(len(dist.private_paths(b"\0by somebody\0", (b"somebody",))), 1)

    def test_every_directory_gets_a_neutral_name(self):
        with patch.object(dist, "command", return_value=HOME + "/rust"):
            flags = dist.neutral_names()["CARGO_ENCODED_RUSTFLAGS"].split("\x1f")
        self.assertEqual(len(flags), 3)
        self.assertIn(f"--remap-path-prefix={dist.REPO}=/hairy-cairo", flags)


class Release(TestCase):
    def test_the_first_heading_names_the_release(self):
        self.assertEqual(dist.release_name("# Changes\n\n## v0.2.0\n\n### Added\n\n## v0.1.0\n"), "v0.2.0")

    def test_the_changes_have_a_heading(self):
        name = dist.release_name((dist.REPO / "CHANGELOG.md").read_text(encoding="utf-8"))
        # The source-only candidate is also the title used for a local preview.
        self.assertRegex(name, r"^(Unreleased|v\d+\.\d+\.\d+(?:-rc-alpha)?)$")


class Home(TestCase):
    def test_only_the_cache_of_the_system_python_is_left_out(self):
        with tempfile.TemporaryDirectory() as directory:
            home = Path(directory)
            for name in (check_dist.APPLE + "/a.pyc", ".cache/hairy-cairo/b", "Library/Caches/c"):
                (home / name).parent.mkdir(parents=True, exist_ok=True)
                (home / name).touch()
            (home / ".empty").mkdir()
            self.assertEqual(check_dist.files_in(home), [".cache/hairy-cairo/b", ".empty", "Library/Caches/c"])


class Licences(TestCase):
    def test_expressions(self):
        for text in ("MIT", "MIT/Apache-2.0", "MIT OR GPL-3.0-only", "(MIT OR Apache-2.0) AND Unicode-3.0"):
            self.assertTrue(notices.allowed(text), text)
        for text in ("GPL-3.0-only", "MIT AND GPL-3.0-only", "", "(MIT OR Apache-2.0) AND Unknown"):
            self.assertFalse(notices.allowed(text), text)

    def test_every_package_needs_a_text(self):
        shown = notices.listing("Title", [("b 1", "MIT", "url", ["same  text"]), ("a 1", "MIT", "url", ["same text"])])
        self.assertEqual(shown.count("same"), 1)
        self.assertIn("for a 1, b 1", shown)
        with self.assertRaisesRegex(ValueError, "no licence text"):
            notices.listing("Title", [("a 1", "MIT", "url", [])])

    def test_stored_texts(self):
        self.assertEqual(notices.stored("no-such-package", "MIT"), [])
        self.assertIn("Mozilla", notices.stored("no-such-package", "MPL-2.0")[0])


class Archive(TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.base = Path(directory.name)
        self.root = self.base / "stage"
        self.manifest = {"format": dist.FORMAT, "cairo": dist.UPSTREAM_VERSION, "commit": "a" * 40,
                         "platform": {"os": "Test", "arch": "test"},
                         "paths_from_the_lean_release": [HOME + "/lean.cpp"]}
        files = {f"bin/{name}": name for name in dist.PROGRAMS}
        files["bin/hc-check"] += "\0" + HOME + "/lean.cpp\0"
        files.update({f"LICENSES/{name}": name for name in check_dist.LICENCES})
        files.update({"LICENSE": "text", "README.md": "a" * 40, f"{dist.CORELIB}/src/lib.cairo": "mod a;",
                      "THIRD_PARTY.md": " ".join(f"LICENSES/{name}" for name in check_dist.LICENCES)})
        for name, text in files.items():
            self.write(name, text)
        for name, value in (("system", "Test"), ("machine", "test")):
            patched = patch.object(check_dist.platform, name, return_value=value)
            patched.start()
            self.addCleanup(patched.stop)
        patched = patch.object(check_dist, "verify_tree")
        patched.start()
        self.addCleanup(patched.stop)

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def check(self, sums=True):
        (self.root / "manifest.json").write_bytes(encode(self.manifest))
        if sums:
            names = sorted(str(p.relative_to(self.root)) for p in self.root.rglob("*") if p.is_file())
            self.write("SHA256SUMS", "".join(f"{sha256((self.root / n).read_bytes()).hexdigest()}  {n}\n"
                                             for n in names if n != "SHA256SUMS"))
        return check_dist.contents(self.root)

    def test_accepted(self):
        self.assertEqual(self.check(), self.manifest)

    def test_changed_file(self):
        self.check()
        self.write("bin/hc", "other")
        with self.assertRaisesRegex(ValueError, "SHA256SUMS"):
            self.check(sums=False)

    def test_missing_and_additional_files(self):
        for name, words in (("bin/hc-parse-dump", "exactly the programs"), ("LICENSES/new.txt", "expected texts")):
            with self.subTest(name=name):
                self.write(name, "text")
                with self.assertRaisesRegex(ValueError, words):
                    self.check()
                (self.root / name).unlink()
        self.write("THIRD_PARTY.md", "nothing")
        with self.assertRaisesRegex(ValueError, "does not explain"):
            self.check()

    def test_private_paths(self):
        for name in ("bin/hc", "bin/hc-check", "README.md"):
            with self.subTest(name=name):
                before = (self.root / name).read_text()
                self.write(name, before + HOME + "/x.rs")
                with self.assertRaisesRegex(ValueError, "paths of a build machine"):
                    self.check()
                self.write(name, before)

    def test_unpack(self):
        self.check()
        (self.root / "manifest.json").unlink()
        sources = {str(p.relative_to(self.root)): p for p in self.root.rglob("*") if p.is_file()}
        archive = self.base / "good.tar.gz"
        pack(archive, self.manifest, sources)
        sidecar = self.base / "good.tar.gz.sha256"
        sidecar.write_text(f"{'0' * 64}  good.tar.gz\n")
        with self.assertRaisesRegex(ValueError, "digest"):
            check_dist.unpack(archive, self.base / "a")
        sidecar.write_text(f"{sha256(archive.read_bytes()).hexdigest()}  good.tar.gz\n")
        self.assertEqual(check_dist.contents(check_dist.unpack(archive, self.base / "b")), self.manifest)
        for change in ({"type": tarfile.SYMTYPE, "linkname": "x", "size": 0}, {"name": "../x"}, {"name": "other/x"},
                       {"mode": 0o777}, {"uname": "somebody"}):
            with self.subTest(change=change):
                bad = self.base / "bad.tar.gz"
                with tarfile.open(archive, "r:gz") as source, tarfile.open(bad, "w:gz") as target:
                    for member in source:
                        data = source.extractfile(member)
                        if member.name.endswith("/bin/hc"):
                            for field, value in change.items():
                                setattr(member, field, value)
                        target.addfile(member, data if member.isfile() else None)
                bad.with_name("bad.tar.gz.sha256").write_text(f"{sha256(bad.read_bytes()).hexdigest()}  bad.tar.gz\n")
                with self.assertRaisesRegex(ValueError, "unexpected entry|build machine"):
                    check_dist.unpack(bad, self.base / "c")


class Commands(TestCase):
    def test_the_page_installs_and_removes(self):
        bodies = [block.body for block in test_docs.blocks(check_dist.PAGE) if block.mark == check_dist.REASON]
        self.assertIn(check_dist.DOCUMENTED, bodies[0])
        self.assertIn("rm -r hairy-cairo", bodies[-1])

    def test_pages_without_the_network(self):
        self.assertGreater(len(check_dist.commands("docs/guide/optimize-off-chain.md", False)), 2)
        self.assertGreater(len(check_dist.commands("docs/guide/optimize.md", True)), 2)
        self.assertEqual(check_dist.commands("docs/guide/ci.md", False), [])


if __name__ == "__main__":
    main()
