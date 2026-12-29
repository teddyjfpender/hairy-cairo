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
    def check(self, memory, trace, message, valid=False):
        with tempfile.TemporaryDirectory() as d:
            m, t = Path(d) / "mem", Path(d) / "trace"
            m.write_bytes(memory)
            t.write_bytes(trace)
            result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                                     "../tools/check_os_trace.lean", m, t, "0", "1", "1", "13",
                                     *(["0"] * 13)], text=True, capture_output=True, cwd=ROOT / "checker")
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode == 0, valid, output)
            self.assertIn(message, output)

    def test_return(self):
        self.check(RET + FRAME, ROW, "Lean checked 1 transitions", True)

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
