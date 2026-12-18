"""Exercise offline cache integrity checks using an isolated local extraction."""

from __future__ import annotations

import shutil
import sys
import tempfile
from pathlib import Path
from unittest import TestCase, main
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fetch_corelib as cache  # noqa: E402


class CorelibTest(TestCase):
    @patch("urllib.request.urlopen", side_effect=AssertionError("unexpected network access"))
    def test_cache(self, _request) -> None:
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            archive = base / cache.ARCHIVE.name
            target = base / cache.TARGET.name
            with self.assertRaises(ValueError):
                cache.install(archive, target, offline=True)
            self.assertFalse(archive.exists())
            self.assertFalse(target.exists())
            shutil.copyfile(cache.ARCHIVE, archive)
            with self.assertRaises(ValueError):
                cache.install(archive, target, offline=True)
            cache.install(archive, target, offline=False)
            cache.install(archive, target, offline=True)
            src = target / "corelib" / "src"
            entry = src / "lib.cairo"
            self.assertTrue(entry.is_file())
            manifest = src.parent / "Scarb.toml"
            saved = manifest.read_bytes()
            manifest.unlink()
            with self.assertRaisesRegex(ValueError, "tree digest"):
                cache.install(archive, target, offline=True)
            manifest.write_bytes(saved + b"\n")
            with self.assertRaisesRegex(ValueError, "tree digest"):
                cache.install(archive, target, offline=False)
            self.assertEqual(manifest.read_bytes(), saved + b"\n")
            manifest.write_bytes(saved)
            extra = src / "extra.cairo"
            extra.write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "tree digest"):
                cache.install(archive, target, offline=True)
            extra.unlink()
            extra.symlink_to(entry)
            with self.assertRaisesRegex(ValueError, "symlink"):
                cache.install(archive, target, offline=True)
            extra.unlink()
            cache.install(archive, target, offline=True)
            archive.write_bytes(b"damaged")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                cache.install(archive, target, offline=False)
            self.assertEqual(archive.read_bytes(), b"damaged")


if __name__ == "__main__":
    main()
