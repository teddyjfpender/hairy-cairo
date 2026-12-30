"""Offline controls for the optional historical Core comparison. No network or Cairo installation."""
import contextlib
import io
import json
from pathlib import Path
import sys
import unittest
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_snapshot as snapshot  # noqa: E402


class SnapshotTest(unittest.TestCase):
    def setUp(self):
        self.pin = json.loads(snapshot.SNAPSHOT.read_text())
        self.height = self.pin["block"]
        self.block = dict(number=hex(self.height), timestamp=hex(self.pin["timestamp"]), hash=self.pin["block_hash"])
        self.words = {selector: f"{int(self.pin[key], 16):#066x}" for key, selector in snapshot.GETTERS.items()}
        self.seen = []

    def call(self, method, params):
        if method == "eth_chainId":
            return "0x1"
        if method == "eth_getBlockByNumber":
            self.assertIn(params, [[hex(self.height), False], ["finalized", False]])
            return self.block
        self.assertEqual(method, "eth_call")
        tx, ref = params
        self.assertEqual(ref, {"blockHash": self.block["hash"], "requireCanonical": True})
        self.assertEqual(tx["to"], self.pin["proxy"])
        self.seen.append(tx["data"])
        return self.words[tx["data"]]

    def test_every_pinned_instruction_and_immediate_matters(self):
        program = {}
        for _, start, words in snapshot.fragments():
            for pc, value in enumerate(words, start):
                self.assertNotIn(pc, program)
                program[pc] = value
        snapshot.check_words(program)
        for pc in program:
            program[pc] ^= 1
            with self.assertRaisesRegex(ValueError, f"word {pc} differs"):
                snapshot.check_words(program)
            program[pc] ^= 1

    def test_pinned_fragments_in_december_replay(self):
        with zipfile.ZipFile(snapshot.SNAPSHOT.with_name("os-20217068.zip")) as replay:
            program = json.loads(replay.read("metadata.json"))["program"]
        self.assertEqual(program["main"], 16090)
        data = program["data"]
        snapshot.check_words(data)
        self.assertEqual(data[8899], 0x1104800180018000)
        self.assertEqual((8899 + data[8900]) % snapshot.PRIME, 1373)

    def test_reads_all_getters_at_one_block(self):
        with contextlib.redirect_stdout(io.StringIO()):
            snapshot.compare_core(self.pin, self.call)
        self.assertCountEqual(self.seen, ["0x5c60da1b", "0x8a9bf090", "0xeb27feeb"])

    def test_wrong_block_rejected_before_calls(self):
        self.block["hash"] = "0x" + "00" * 32
        with self.assertRaisesRegex(ValueError, "block hash"):
            snapshot.compare_core(self.pin, self.call)
        self.assertFalse(self.seen)

    def test_new_implementation_or_program_reopens_review(self):
        self.block.update(number=hex(self.height + 10), hash="0x" + "ff" * 32)
        for key, selector in snapshot.GETTERS.items():
            with self.subTest(key=key):
                old = self.words[selector]
                self.words[selector] = f"{int(old, 16) + 1:#066x}"
                with self.assertRaisesRegex(ValueError, "Reopen"):
                    snapshot.compare_core(self.pin, self.call, finalized=True)
                self.words[selector] = old

    def test_raw_aggregator_and_empty_word_refused(self):
        for wrong in (self.pin["aggregator"], "0x"):
            self.words["0xeb27feeb"] = wrong
            with self.assertRaises(ValueError):
                snapshot.compare_core(self.pin, self.call)


if __name__ == "__main__":
    unittest.main()
