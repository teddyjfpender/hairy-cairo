"""Exercise offline cache integrity checks using an isolated local extraction."""

from __future__ import annotations

import argparse
import shutil
import sys
import tempfile
from functools import partial
from pathlib import Path
from unittest import TestCase, main
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fetch_corelib as cache  # noqa: E402


RELEASES = [cache.CURRENT]


class CorelibTest(TestCase):
    @patch("urllib.request.urlopen", side_effect=AssertionError("unexpected network access"))
    def test_cache(self, _request) -> None:
        for release in RELEASES:
            with self.subTest(version=release.version):
                self.check_install(release)

    def check_install(self, release: cache.Release) -> None:
        install = partial(cache.install, release=release)
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            archive = base / release.archive.name
            target = base / release.target.name
            with self.assertRaises(ValueError):
                install(archive, target, offline=True)
            self.assertFalse(archive.exists())
            self.assertFalse(target.exists())
            shutil.copyfile(release.archive, archive)
            with self.assertRaises(ValueError):
                install(archive, target, offline=True)
            install(archive, target, offline=False)
            install(archive, target, offline=True)
            for other in cache.RELEASES.values():
                if other != release:
                    with self.assertRaisesRegex(ValueError, "SHA-256"):
                        cache.verify_archive(archive, other)
                    with self.assertRaisesRegex(ValueError, "tree digest"):
                        cache.verify_tree(target / "corelib", other)
            src = target / "corelib" / "src"
            entry = src / "lib.cairo"
            self.assertTrue(entry.is_file())
            manifest = src.parent / "Scarb.toml"
            saved = manifest.read_bytes()
            manifest.unlink()
            with self.assertRaisesRegex(ValueError, "tree digest"):
                install(archive, target, offline=True)
            manifest.write_bytes(saved + b"\n")
            with self.assertRaisesRegex(ValueError, "tree digest"):
                install(archive, target, offline=False)
            self.assertEqual(manifest.read_bytes(), saved + b"\n")
            manifest.write_bytes(saved)
            extra = src / "extra.cairo"
            extra.write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "tree digest"):
                install(archive, target, offline=True)
            extra.unlink()
            extra.symlink_to(entry)
            with self.assertRaisesRegex(ValueError, "symlink"):
                install(archive, target, offline=True)
            extra.unlink()
            install(archive, target, offline=True)
            archive.write_bytes(b"damaged")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                install(archive, target, offline=False)
            self.assertEqual(archive.read_bytes(), b"damaged")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--all", action="store_true")
    group.add_argument("--target-cairo", default=cache.CURRENT.version, choices=tuple(cache.RELEASES))
    options, rest = parser.parse_known_args()
    RELEASES = list(cache.RELEASES.values()) if options.all else [cache.RELEASES[options.target_cairo]]
    main(argv=[sys.argv[0], *rest])
