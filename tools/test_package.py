"""Check package integrity, normalized archive metadata and rejection paths."""

from pathlib import Path
import sys
import tarfile
import tempfile
from unittest import TestCase, main

sys.path.insert(0, str(Path(__file__).resolve().parent))
import package_preview as package  # noqa: E402


class Preview(TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.directory = Path(root.name)
        self.sources = {}
        for name in package.PAYLOAD:
            path = self.directory / name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(name + "\n")
            self.sources[name] = path
        self.info = dict(format=package.FORMAT, cairo=package.UPSTREAM_VERSION,
                         commit="a" * 40, platform={"os": "test", "arch": "test"},
                         tools={name: "test" for name in ["cabal", "rustc", "ghc", "lean"]},
                         pins={name: "1" * 64 for name in package.LOCKS},
                         files={name: package.sha256_file(path) for name, path in self.sources.items()})
        self.path = self.archive("base")

    def archive(self, name):
        dst = self.directory / (name + ".tar.gz")
        package.pack(dst, self.info, self.sources)
        return dst

    def verify(self, path):
        return package.verify(path, package.sha256_file(path))

    def test_canonical(self):
        self.assertEqual(self.info, self.verify(self.path))
        for path in self.sources.values():
            path.chmod(0o600)
            path.touch()
        self.assertEqual(self.path.read_bytes(), self.archive("other").read_bytes())
        with self.assertRaisesRegex(ValueError, "archive digest"):
            package.verify(self.path, "0" * 64)

    def test_mismatched_or_missing(self):
        self.sources["bin/hc"].write_text("wrong")
        with self.assertRaisesRegex(ValueError, "mismatched"):
            self.verify(self.archive("mutated"))
        self.sources.pop("bin/hc")
        self.info["files"].pop("bin/hc")
        with self.assertRaisesRegex(ValueError, "incomplete"):
            self.verify(self.archive("missing"))
        self.sources["../outside"] = self.sources["bin/hc-check"]
        with self.assertRaisesRegex(ValueError, "invalid package entry"):
            self.verify(self.archive("extra"))

    def test_duplicate_or_link(self):
        # Repack the fixture with one duplicate or one substituted symbolic link.
        for link in (False, True):
            dst = self.directory / f"bad-{link}.tar.gz"
            with tarfile.open(self.path, "r:gz") as src, tarfile.open(dst, "w:gz") as out:
                for member in src:
                    if member.name.endswith("/hc-check") and link:
                        member.type, member.size, member.linkname = tarfile.SYMTYPE, 0, "other"
                        out.addfile(member)
                    else:
                        out.addfile(member, src.extractfile(member))
                        if member.name.endswith("/hc-check"):
                            out.addfile(member, src.extractfile(member))
            with self.assertRaisesRegex(ValueError, "invalid package entry"):
                self.verify(dst)


if __name__ == "__main__":
    main()
