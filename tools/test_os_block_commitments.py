"""Offline tests for the December block commitments. Use the OS Python to check real hashes."""
from copy import deepcopy
import gzip
from importlib.util import find_spec
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_block_commitments as checks  # noqa: E402


def sample():
    return json.loads(checks.corpus.PIN.with_name("os-block-commitments.json").read_text())


class Projection(unittest.TestCase):
    def test_indexed_tree(self):
        with patch.object(checks, "poseidon_hash", side_effect=[10, 20, 30, 40]) as compress:
            self.assertEqual(checks.indexed_root([]), 0)
            self.assertEqual(checks.indexed_root([1, 2, 3]), 40 + 62)
        self.assertEqual([call.args for call in compress.call_args_list],
                         [(1, 2), (3, 0), (10, 21), (30, 0)])
        with patch.object(checks, "poseidon_hash", return_value=10):
            self.assertEqual(checks.indexed_root([100]), 74)

    def test_state_diff_validation(self):
        diff = sample()["state_diff"]
        for field, reason in [("declared_classes", "declared_classes"), ("replaced_classes", "replaced_classes"),
                              ("migrated_compiled_classes", "migrated_compiled_classes")]:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, reason):
                checks.state_changes({**diff, field: [{}]})
        for key in ("storage_diffs", "nonces"):
            with self.subTest(field=key), self.assertRaisesRegex(ValueError, "duplicate"):
                checks.state_changes({**diff, key: diff[key] * 2})

    def test_system_updates(self):
        storage = {1: {30: 10}, 2: {0: 150, 162: 148, 801: 149}, 162: {801: 1}}
        self.assertEqual(checks.alias_changes({}, {}, storage, 148), 150)
        with self.assertRaisesRegex(ValueError, "counter"):
            checks.alias_changes({}, {}, storage, 147)
        for aliases, reason in [({0: 150, 162: 148, 801: 148}, "sequence"), ({0: 149, 802: 148}, "unrelated")]:
            with self.assertRaisesRegex(ValueError, reason):
                checks.alias_changes({}, {}, {**storage, 2: aliases}, 148)
        history = {30: (10, 11), 39: (12, 13), 40: (14, 15)}
        reported = {162: {801: 1}}
        self.assertEqual(checks.compare_storage(reported, storage, history, 40, None, None), 0)
        with self.assertRaisesRegex(ValueError, "net storage"):
            checks.compare_storage({162: {801: 2}}, storage, history, 40, None, None)
        with self.assertRaisesRegex(ValueError, "stored block"):
            checks.compare_storage(reported, {**storage, 1: {30: 0}}, history, 40, None, None)
        reported[162][802] = 90
        with patch.object(checks, "check_slot") as proof:
            self.assertEqual(checks.compare_storage(reported, storage, history, 40, None, None), 1)
        self.assertEqual([call.args[2:] for call in proof.call_args_list],
                         [(n, history[n], 162, 802, 90) for n in [39, 40]])

    def test_fact_cache_rejects_changed_payload(self):
        source = sample()["transactions"][0]["transaction"]
        wire = dict(source, transaction_hash="0x1", type="INVOKE_FUNCTION", proof_facts=["0x4"],
                    nonce_data_availability_mode=0, fee_data_availability_mode=0)
        wire["resource_bounds"] = {k.upper(): v for k, v in source["resource_bounds"].items()}
        reply = dict(block=dict(block_hash="0x2", block_number=100, transactions=[wire]))
        with tempfile.TemporaryDirectory() as tmp:
            def read(tx, block, url=None):
                return checks.complete_facts(tx, 1, 100, block, Path(tmp), url)

            with patch.object(checks, "transaction_hash", return_value=(1, 8)), patch.object(
                    checks.urllib.request, "urlopen", return_value=io.BytesIO(checks.canonical(reply))) as get:
                self.assertEqual(read(source, 2, "https://example.invalid"), dict(source, proof_facts=["0x4"]))
                self.assertEqual(read(source, 2)["proof_facts"], ["0x4"])
                get.assert_called_once()
            with self.assertRaisesRegex(ValueError, "block"):
                read(source, 3)
            with self.assertRaisesRegex(ValueError, "payload"):
                read(dict(source, tip="0x22"), 2)
            with self.assertRaisesRegex(ValueError, "payload"):
                read(dict(source, proof_facts=[]), 2)
            with patch.object(checks, "transaction_hash", return_value=(123, 8)), \
                    self.assertRaisesRegex(ValueError, "supplied facts"):
                read(source, 2)

    def test_order_and_constructor_uniqueness(self):
        event = dict(order=0, keys=[], data=["0x34"])
        ctor = dict(contract_address="0x50", entry_point_type="CONSTRUCTOR", class_hash="0x77",
                    events=[event], calls=[])
        events, deployments = {}, {}
        checks.collect(ctor, events, deployments)
        self.assertEqual(deployments, {80: 119})
        self.assertEqual(events, {0: dict(from_address=80, keys=[], data=[52])})
        with self.assertRaisesRegex(ValueError, "duplicate constructor"):
            checks.collect(ctor, {}, deployments)
        with self.assertRaisesRegex(ValueError, "duplicate event"):
            checks.collect(ctor, events, {})


@unittest.skipUnless(find_spec("starkware"), "requires the pinned OS environment")
class December(unittest.TestCase):
    def setUp(self):
        self.row = sample()
        self.header = json.loads(checks.corpus.PIN.with_name("os-class-proof.json").read_text())["header"]

    def test_core_final_header_and_four_commitments(self):
        output = json.loads(checks.corpus.BINDING.read_text())["output"]
        self.assertEqual(checks.block_hash(self.header), checks.word(output[5]))
        txs, receipts, events = [], [], []
        for pair in self.row["transactions"]:
            tx, receipt = pair["transaction"], pair["receipt"]
            digest, _ = checks.transaction_hash(tx)
            self.assertEqual(digest, checks.word(receipt["transaction_hash"]))
            txs.append(checks.poseidon_hash_many([digest, *checks.words(tx["signature"])]))
            receipts.append(checks.receipt_leaf(digest, receipt))
            events.extend(checks.event_leaf(digest, event) for event in receipt["events"])
        for name, leaves in [("transaction", txs), ("receipt", receipts), ("event", events)]:
            expected = checks.word(self.header[name + "_commitment"])
            self.assertEqual(checks.indexed_root(leaves), expected)
            self.assertNotEqual(checks.indexed_root(leaves[::-1]), expected)
        deployed, nonces, storage = checks.state_changes(self.row["state_diff"])
        expected = checks.word(self.header["state_diff_commitment"]), self.header["state_diff_length"]
        self.assertEqual(checks.state_commitment(deployed, nonces, storage), expected)
        storage[1].clear()
        self.assertNotEqual(checks.state_commitment(deployed, nonces, storage), expected)

    def test_committed_transactions_published_only_for_complete_chain(self):
        data = json.loads(checks.corpus.PIN.with_name("os-tx-info.json").read_bytes())
        block, headers = data["block"], data["headers"]
        n, parent = block["block_number"], headers[-1]
        output = json.loads(checks.corpus.BINDING.read_text())["output"]
        output[:6] = [parent["new_root"], block["new_root"], hex(n-1), hex(n),
                      parent["block_hash"], block["block_hash"]]
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            for header in headers[:-1]:
                (cache / f"header-{header['block_number']}.json").write_bytes(checks.canonical(header))
            (cache / f"{n-1}-starknet_getBlockWithTxHashes.json").write_bytes(checks.canonical(parent))
            for name, row in zip(checks.corpus.METHODS, (block, data["traces"]), strict=True):
                (cache / f"{n}-{name}.json").write_bytes(checks.canonical(row))
            (cache / f"{n}.json.gz").write_bytes(gzip.compress(checks.canonical(data["update"])))

            def run(destination, last):
                binding = cache / "binding.json"
                binding.write_bytes(checks.canonical(dict(output=output[:5]+[last]+output[6:])))
                with patch.object(checks.corpus, "BINDING", binding):
                    checks.verify(cache, cache, None, None, checked=(n, {}, {n: []}), txs_out=destination)

            txs = {}
            with self.assertRaisesRegex(ValueError, "Core final hash"):
                run(txs, "0x0")
            self.assertEqual(txs, {})
            run(txs, output[5])
            self.assertEqual(txs, {checks.word(pair["receipt"]["transaction_hash"]):
                                   (pair["transaction"], checks.word(pair["transaction"]["sender_address"]))
                                   for pair in block["transactions"]})
            with self.assertRaisesRegex(ValueError, "duplicate transaction"):
                run(txs, output[5])

    def test_completed_payload_reaches_tx_info_after_all_commitments(self):
        # Build an internally consistent synthetic block with one omission like the 12 feeder recoveries.
        data = json.loads(checks.corpus.PIN.with_name("os-tx-info.json").read_bytes())
        block, traces, update = data["block"], data["traces"], data["update"]
        n = block["block_number"]
        config = checks.word(json.loads(checks.corpus.BINDING.read_text())["output"][7])
        history = {h["block_number"]: (checks.word(h["block_hash"]), None) for h in data["headers"]}
        facts = self.row["invoke_with_facts"]["proof_facts"]
        facts[4:6] = [hex(n-10), hex(history[n-10][0])]
        pair = block["transactions"][0]
        completed = dict(pair["transaction"], proof_facts=facts)
        digest, account = checks.transaction_hash(completed)
        pair["receipt"]["transaction_hash"] = traces[0]["transaction_hash"] = hex(digest)
        txs, receipts, events = [], [], []
        for row in block["transactions"]:
            receipt = row["receipt"]
            key = checks.word(receipt["transaction_hash"])
            txs.append(checks.poseidon_hash_many([key, *checks.words(row["transaction"]["signature"])]))
            receipts.append(checks.receipt_leaf(key, receipt))
            events.extend(checks.event_leaf(key, e) for e in receipt["events"])
        for name, leaves in (("transaction", txs), ("receipt", receipts), ("event", events)):
            block[name+"_commitment"] = hex(checks.indexed_root(leaves))
        update["block_hash"] = block["block_hash"] = hex(checks.block_hash(block))
        payloads = {}

        def run(view):
            with patch.object(checks, "complete_facts", return_value=completed) as recover:
                checks.check_block(view, traces, update, history, None, None, None, None, config, txs_out=payloads)
                recover.assert_called_once()

        with self.assertRaisesRegex(ValueError, "event commitment"):
            run(dict(block, event_commitment="0x0"))
        self.assertEqual(payloads, {})
        run(block)
        self.assertEqual(payloads[digest], (completed, account))
        self.assertNotIn("proof_facts", pair["transaction"])
        with self.assertRaisesRegex(ValueError, "duplicate transaction across blocks"):
            run(block)

    def test_v3_payload_changes(self):
        tx = self.row["transactions"][0]["transaction"]
        expected = checks.transaction_hash(tx)[0]
        for changed in (dict(tx, nonce="0x1"), dict(tx, calldata=tx["calldata"][1:]),
                        dict(tx, proof_facts=["0x1"]), dict(tx, fee_data_availability_mode="L2")):
            self.assertNotEqual(checks.transaction_hash(changed)[0], expected)
        more = deepcopy(tx)
        more["resource_bounds"]["l2_gas"]["max_amount"] = hex(2**64)
        with self.assertRaisesRegex(ValueError, "u64"):
            checks.transaction_hash(more)
        deploy = self.row["deploy_account"]
        self.assertEqual(checks.transaction_hash(deploy["transaction"]),
                         (checks.word(deploy["transaction_hash"]), checks.word(deploy["contract_address"])))

    def test_missing_invoke_facts_and_config(self):
        case = self.row["invoke_with_facts"]
        tx, values = case["transaction"], case["proof_facts"]
        digest = checks.word(case["transaction_hash"])
        self.assertNotEqual(checks.transaction_hash(tx)[0], digest)
        self.assertEqual(checks.transaction_hash(dict(tx, proof_facts=values))[0], digest)
        output = json.loads(checks.corpus.BINDING.read_text())["output"]
        fee = self.row["transactions"][0]["receipt"]["events"][-1]
        config = checks.word(output[7])
        self.assertEqual(checks.config_hash(checks.word(fee["from_address"])), config)
        self.assertNotEqual(checks.config_hash(1), config)
        history = {20216499: (checks.word(values[5]), None)}
        checks.check_facts(values, 20216514, history, config)
        for i in range(8):
            changed = values.copy()
            changed[i] = "0x0"
            with self.subTest(index=i), self.assertRaises(ValueError):
                checks.check_facts(changed, 20216514, history, config)
        with self.assertRaisesRegex(ValueError, "base block"):
            checks.check_facts(values, 20216500, history, config)
        with self.assertRaisesRegex(ValueError, "length"):
            checks.check_facts(values[:-1], 20216514, history, config)

    def test_phase_and_event_links(self):
        pair = self.row["transactions"][0]
        tx, receipt = pair["transaction"], pair["receipt"]
        first, transfer = receipt["events"]
        account = checks.word(tx["sender_address"])
        sequencer = checks.word(self.header["sequencer_address"])

        def phase(name):
            return dict(contract_address=hex(account), entry_point_type="EXTERNAL", call_type="CALL",
                        caller_address="0x0", calldata=tx["calldata"], calls=[], events=[],
                        entry_point_selector=hex(checks.starknet_keccak(name)))

        def ordered(event):
            return [dict(order=0, keys=event["keys"], data=event["data"])]

        fee = dict(phase("transfer"), contract_address=transfer["from_address"], caller_address=hex(account),
                   calldata=[hex(sequencer), *transfer["data"]], events=ordered(transfer))
        execution = phase("__execute__")
        execution["calls"] = [dict(contract_address=first["from_address"], entry_point_type="EXTERNAL",
                                   calls=[], events=ordered(first))]
        delta = {name: [] for name in self.row["state_diff"]}
        delta["nonces"] = [dict(contract_address=hex(account), nonce=hex(checks.word(tx["nonce"]) + 1))]
        root = dict(validate_invocation=phase("__validate__"), execute_invocation=execution,
                    fee_transfer_invocation=fee, state_diff=delta)

        def check(view):
            checks.trace_projection(tx, receipt, view, account, sequencer)

        check(root)
        for mutation, reason in [(dict(fee, caller_address="0x0"), "caller"),
                                 (dict(fee, calldata=[]), "calldata"),
                                 (dict(fee, events=[dict(order=0, keys=[], data=[])]), "ordered events"),
                                 (dict(fee, events=[dict(order=1, keys=[], data=[])]), "event order")]:
            with self.assertRaisesRegex(ValueError, reason):
                check(dict(root, fee_transfer_invocation=mutation))
        receipt.update(events=[transfer], execution_status="REVERTED", revert_reason="A")
        check(dict(root, execute_invocation={"revert_reason": "A"}))
        with self.assertRaisesRegex(ValueError, "reverted subtree"):
            check(dict(root, execute_invocation={"revert_reason": "B"}))

    def test_receipt_scope(self):
        receipt = self.row["transactions"][0]["receipt"]
        digest = checks.word(receipt["transaction_hash"])
        original = checks.receipt_leaf(digest, receipt)
        receipt["execution_resources"]["l2_gas"] += 1
        self.assertEqual(checks.receipt_leaf(digest, receipt), original)
        receipt["execution_resources"]["l1_gas"] += 1
        self.assertNotEqual(checks.receipt_leaf(digest, receipt), original)
        receipt["execution_status"] = "REVERTED"
        with self.assertRaisesRegex(ValueError, "reason"):
            checks.receipt_leaf(digest, receipt)
        self.assertNotEqual(checks.receipt_leaf(digest, dict(receipt, revert_reason="A")),
                            checks.receipt_leaf(digest, dict(receipt, revert_reason="B")))


if __name__ == "__main__":
    unittest.main()
