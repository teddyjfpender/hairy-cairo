"""Offline controls for comparison at a common finalized Ethereum block."""
from pathlib import Path
import json
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_upgrade as upgrade  # noqa: E402
from check_os_snapshot import SNAPSHOT  # noqa: E402

HEAD = {"height": 99, "hash": "0x" + "bc"*32}


class Finality(unittest.TestCase):
    def test_provider_agreement(self):
        later = dict(height=100, hash="0x" + "cc"*32)

        def lookup(method, params):
            self.assertEqual((method, params), ("eth_getBlockByNumber", ["0x63", False]))
            return dict(number="0x63", hash=HEAD["hash"])

        self.assertEqual(upgrade.common_head([later, HEAD], [lookup, None]), HEAD)
        self.assertEqual(upgrade.common_head([HEAD, HEAD], [None, None]), HEAD)
        with self.assertRaisesRegex(ValueError, "finalized hash"):
            upgrade.common_head([HEAD, {**later, "height": 99}], [None, None])
        with self.assertRaisesRegex(ValueError, "common hash"):
            upgrade.common_head([HEAD, later], [None, lambda *_: dict(number="0x63", hash=later["hash"])])
        with self.assertRaises(ValueError):
            upgrade.common_head([], [])
        with self.assertRaises(ValueError):
            upgrade.canonical_head(dict(height=1, hash="0x0"))

    def test_complete_route(self):
        # Use deterministic stand-ins for the bytecode digests and loader here.
        # The pinned Cairo environment exercises the actual hashes in test_os_binding.
        import hashlib
        core = json.loads(SNAPSHOT.read_bytes())
        pin = json.loads(upgrade.binding.BINDING.read_bytes())
        addr = pin["addresses"]
        responses = {}

        def digest(data):
            return "0x" + (data[1:] if data.startswith(b"\xff") else hashlib.sha256(data).digest()).hex()

        def key(method, params):
            return json.dumps([method, *params], sort_keys=True)

        with patch.object(upgrade.binding, "digest", digest), patch.object(upgrade.binding, "validate") as validate:
            getters, slots, codes = upgrade.expectations(pin, core)
            for contract, _, selector, expected in getters:
                responses[key("eth_call", [{"to": addr[contract], "data": selector}])] = f"{expected:#066x}"
            loader = key("eth_call", [{"to": addr["boot"], "data": digest(b"getCompiledProgram()")[:10]}])
            responses[loader] = "0x" + "00"*32
            for owner, pos, expected in slots:
                responses[key("eth_getStorageAt", [addr[owner], hex(pos)])] = f"{int(expected, 16):#066x}"
            responses[key("eth_getStorageAt", [addr["gps"], "0x5"])] = f"{pin['cpu_index']+1:#066x}"
            for address, expected in codes.items():
                responses[key("eth_getCode", [address])] = "0xff" + expected[2:]
            used = set()

            def call(method, params):
                self.assertEqual(params[-1], {"blockHash": HEAD["hash"], "requireCanonical": True})
                k = key(method, params[:-1])
                used.add(k)
                return responses[k]

            result = upgrade.compare_route(core, HEAD, call)
            self.assertEqual(set(responses), used)
            self.assertEqual((result["getters"], result["storage_slots"]), (6, 17))
            self.assertEqual(result["owner_review"], "open")
            validate.assert_called_once_with(pin, core, [0])
            for k in responses:
                if k != loader:
                    with self.subTest(slot=k), patch.dict(responses, {k: "0x"+"00"*32}):
                        with self.assertRaises(ValueError):
                            upgrade.compare_route(core, HEAD, call)
            validate.side_effect = ValueError("changed loader")
            with self.assertRaisesRegex(ValueError, "changed loader"):
                upgrade.compare_route(core, HEAD, call)


if __name__ == "__main__":
    unittest.main()
