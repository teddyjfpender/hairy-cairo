"""Exercise the Lean PIE reader on a real Cairo return and malformed evidence."""
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


def cell(segment, offset, value):
    return struct.pack("<Q", 2**63 + (segment << 47) + offset) + value.to_bytes(32, "little")


RET = cell(0, 0, 0x208b7fff7fff7ffe)
FRAME = cell(1, 11, 2**255 + (13 << 47)) + cell(1, 12, 2**255 + (14 << 47))
ROW = struct.pack("<4Q", 0, 0, 13, 13)


class Trace(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Exercise the same optimized reader used by hc os verify. Elaborate the
        # proof imports only once across the positive and mutation controls.
        subprocess.run(["lake", "--wfail", "build", "hc-os-trace"], cwd=ROOT / "checker", check=True)
        cls.checker = ROOT / "checker" / ".lake" / "build" / "bin" / "hc-os-trace"

    def check(self, memory, trace, message, valid=False, extras=()):
        with tempfile.TemporaryDirectory() as d:
            m, t = Path(d) / "mem", Path(d) / "trace"
            m.write_bytes(memory)
            t.write_bytes(trace)
            result = subprocess.run([self.checker, m, t, "0", "1", "1", "13",
                                     *(["0"] * 13), *map(str, extras)], text=True, capture_output=True,
                                    cwd=ROOT / "checker")
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode == 0, valid, output)
            self.assertIn(message, output)

    def test_return(self):
        self.check(RET + FRAME, ROW, "Lean checked 1 transitions", True)

    def test_stored_values_do_not_allocate_or_alias(self):
        past = RET + FRAME + cell(1, 0, 2**255 + (15 << 47) + 7)
        self.check(past, ROW, "past the final extra segment: 1", True, extras=(1,))
        self.check(past, ROW, "pointer beyond segment")
        self.check(past, ROW, "pointer beyond segment", extras=(1, 10))
        self.check(RET + FRAME + cell(15, 7, 0), ROW, "pointer beyond segment", extras=(1,))

    def test_reference_controls(self):
        # Only the table is under test. The deliberately missing OS frame must
        # fail after either a consistent observation or a proposed fill.
        with tempfile.TemporaryDirectory() as d:
            m, t, table = (Path(d) / name for name in ("mem", "trace", "rows"))
            t.write_bytes(struct.pack("<4Q", 0, 16090, 13, 13))
            inputs = cell(3, 0, 1) + cell(3, 1, 2)
            complete = inputs + cell(3, 2, 3)
            for data, lines, reason in [
                (complete, "3 0 3", "Proposed 0"),
                (inputs, "3 0 3", "Proposed 1"),
                (complete, "3 0 4", "observed output differs"),
                (complete, "3 1 3", "reference position"),
                (complete, "3 0 3\n3 0 3", "unexpected extra reference"),
                (b"", "3 0 3", "missing reference input"),
                (inputs, "3 0 " + str(2**254), "noncanonical reference"),
            ]:
                with self.subTest(reason=reason):
                    m.write_bytes(data)
                    table.write_text(lines + "\n")
                    result = subprocess.run(
                        [self.checker, "--records", table, m, t, "16090", "1",
                         "16091", "13", "0", "3", *(["0"] * 11)],
                        text=True, capture_output=True, cwd=ROOT / "checker")
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(reason, result.stdout + result.stderr)

    def test_controls(self):
        for memory, trace, reason in [
            (RET, ROW, "VM step 0 failed"),
            (cell(0, 0, 0) + FRAME, ROW, "VM step 0 failed"),
            (RET + FRAME + RET, ROW, "duplicate memory address"),
            (RET + FRAME, ROW[1:], "truncated or extended trace"),
            (RET + FRAME, ROW + ROW, "truncated or extended trace"),
            (RET + FRAME, struct.pack("<4Q", 0, 0, 12, 13), "wrong main frame"),
            (RET + FRAME + cell(1, 0, 2**254), ROW, "noncanonical value"),
            (RET + FRAME + cell(1, 13, 1), ROW, "pointer beyond segment"),
        ]:
            with self.subTest(reason=reason):
                self.check(memory, trace, reason)


if __name__ == "__main__":
    unittest.main()
