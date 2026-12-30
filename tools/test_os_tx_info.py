"""Check V3 TxInfo controls and, with --runner, Invoke and Deploy Account frames in all ten pinned PIEs."""
import argparse
from importlib.metadata import version
from importlib.util import find_spec
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_replay as replay  # noqa: E402
import os_block_commitments as blocks  # noqa: E402
import os_class_state as state  # noqa: E402
import os_corpus as corpus  # noqa: E402
import os_dispatch as dispatch  # noqa: E402
import os_evidence as evidence  # noqa: E402
import test_os_december as december  # noqa: E402
from os_class_state import tag, word  # noqa: E402
from os_corpus import same  # noqa: E402
from os_qualify import Observer, check_tx, check_tx_frame, checked_header  # noqa: E402

# Height -> Invoke count, Deploy Account count, reverted receipt count, observed calls.
SAMPLES = {
    20216429: (1, 0, 0, 4),
    20216482: (1, 1, 0, 7),
    20216537: (2, 0, 0, 88),
    20216624: (1, 0, 1, 2),
    20216734: (2, 0, 0, 9),
    20216797: (2, 0, 0, 9),
    20216963: (2, 0, 0, 8),
    20217010: (2, 0, 0, 49),
    20217068: (2, 0, 0, 8),
    20217359: (5, 0, 0, 58),
}
# The Cairo 0 external entry occurs at these zero-based positions in dispatch order.
LEGACY = {20216734: (6,), 20217359: (18, 23)}
RUNNER = None


def tx_fixture(height):
    name = "os-tx-info.json" if height == 20217068 else f"os-tx-info-{height}.json"
    return json.loads(corpus.PIN.with_name(name).read_bytes())


def public_inputs(height, work):
    from starkware.crypto.signature.fast_pedersen_hash import pedersen_hash
    same("cairo-lang", version("cairo-lang"), json.loads(corpus.SNAPSHOT.read_bytes())["cairo_lang"])
    archive, pin = december.fixture(height, work)
    data = tx_fixture(height)
    block, traces, update = data["block"], data["traces"], data["update"]
    heights = range(height - 10, height + 1)
    history = {}
    for n, header in zip(heights, [*data["headers"], block], strict=True):
        same("height", header["block_number"], n)
        if history:
            same("parent", word(header["parent_hash"]), history[n-1][0])
        history[n] = state.block_hash(header), word(header["new_root"])
        same("block hash", word(header["block_hash"]), history[n][0])
    _, rows = corpus.block_observations(block, traces, height, hex(history[height-1][0]), set())
    same("previous state", word(update["old_root"]), history[height-1][1])
    words = list(map(word, pin["output_header"]))
    transactions = {}
    with tempfile.TemporaryDirectory() as tmp:
        counts, _, _ = blocks.check_block(block, traces, update, history, None, Path(tmp), None, None, words[7],
                                          txs_out=transactions)
    invokes, deploys, reverted, frame_count = SAMPLES[height]
    same("transaction mix", (counts["INVOKE"], counts["DEPLOY_ACCOUNT"], counts["REVERTED"]),
         (invokes, deploys, reverted))
    same("transaction count", len(transactions), invokes + deploys)
    same("successful receipts", counts["SUCCEEDED"], len(transactions) - reverted)
    accounts = [hex(account) for _, account in transactions.values()]
    roots = {}
    same("account boundary proofs", len(data["proofs"]), 2)
    for i, proof in enumerate(data["proofs"]):
        n = height-1+i
        roots[n] = root = proof["global_roots"]
        same("state proof", (word(root["block_hash"]), state.global_root(root)), history[n])
        classes = state.address_leaves(root, proof, accounts, pedersen_hash)
        leaves = proof["contracts_proof"]["contract_leaves_data"]
        for account, (tx, _), trace, leaf in zip(accounts, transactions.values(), traces, leaves, strict=True):
            same("sender nonce", word(leaf["nonce"]), word(tx["nonce"])+i)
            trace_root = trace["trace_root"]
            if tx["type"] == "DEPLOY_ACCOUNT":
                same("deployment pre-state" if not i else "deployment class",
                     classes[account], tx["class_hash"] if i else None)
                if not i:
                    continue
                same("constructor class", classes[account], trace_root["constructor_invocation"]["class_hash"])
            elif "revert_reason" not in trace_root["execute_invocation"]:
                same("execution class", classes[account], trace_root["execute_invocation"]["class_hash"])
            same("validation class", classes[account], trace_root["validate_invocation"]["class_hash"])
    boundaries = checked_header(words, [height, height], roots)
    contexts = list(dispatch.calls(traces, corpus.PHASES))
    same("pinned dispatches", dispatch.summary({height: contexts}), pin["corpus"]["dispatch"])
    entries = [call for _, _, _, calls in rows for call in calls]
    same("dispatch and entry counts", (len(entries), len(contexts)), (frame_count, frame_count))
    return archive, pin, transactions, entries, contexts, boundaries


class TransactionTest(unittest.TestCase):
    def test_scalars_and_bounded_arrays(self):
        tx = json.loads(corpus.PIN.with_name("os-tx-info.json").read_bytes())["block"]["transactions"][0]["transaction"]
        ptr, sig, limits = replay.Ptr(1, 0), replay.Ptr(5, 5), replay.Ptr(6, 7)
        fields = [3, word(tx["sender_address"]), 0, sig, sig+2, 7, tag("SN_MAIN"), word(tx["nonce"]), limits,
                  limits+9, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        data = [tag("L1_GAS"), 0, 0x2de90ecd231d, tag("L2_GAS"), 0x5d4620, 0x5984ef15f,
                tag("L1_DATA"), 0x420, 0xfac075690]
        m = {ptr+i: x for i, x in enumerate(fields)}
        m.update({sig+i: x for i, x in enumerate(blocks.words(tx["signature"]))})
        m.update({limits+i: x for i, x in enumerate(data)})
        account = word(tx["sender_address"])
        check_tx(m, ptr, 7, tx, account)
        for p in m:
            value = m[p]
            with self.subTest(cell=p), self.assertRaises(ValueError):
                check_tx(m | {p: value+1}, ptr, 7, tx, account)
        with self.assertRaisesRegex(ValueError, "crosses segments"):
            check_tx(m | {ptr+4: limits+2}, ptr, 7, tx, account)

    def test_account_deployment_and_proof_facts(self):
        # These two payload vectors omit signatures. Supply synthetic signature spans for the memory test.
        data = json.loads(corpus.PIN.with_name("os-block-commitments.json").read_bytes())
        deploy, invoke = data["deploy_account"], data["invoke_with_facts"]
        for case, expected_account in ((deploy, deploy["contract_address"]),
                                       (invoke, invoke["transaction"]["sender_address"])):
            tx = dict(case["transaction"], signature=["0xa"])
            if "proof_facts" in case:
                tx["proof_facts"] = case["proof_facts"]
            account, digest = word(expected_account), word(case["transaction_hash"])
            if find_spec("starkware"):
                self.assertEqual(blocks.transaction_hash(tx), (digest, account))
            ctx, info, ptr, sig, limits, facts = [replay.Ptr(s, 0) for s in range(3, 9)]
            site = replay.Step(0, replay.Ptr(0, 6918), replay.Ptr(1, 7), replay.Ptr(1, 6))
            words = blocks.words(tx.get("proof_facts", []))
            fields = [3, account, 0, sig, sig+1, digest, tag("SN_MAIN"), word(tx["nonce"]), limits, limits+9,
                      word(tx["tip"]), 0, 0, 0, 0, 0, 0, facts, facts+len(words)]
            m = {site.fp-3: ctx, ctx+4: info, info+1: ptr, info+4: 5, sig: 10}
            m.update({ptr+i: x for i, x in enumerate(fields)})
            m.update({facts+i: x for i, x in enumerate(words)})
            for i, resource in enumerate(("l1_gas", "l2_gas", "l1_data_gas")):
                limit = tx["resource_bounds"][resource]
                m[limits+3*i] = tag(("L1_GAS", "L2_GAS", "L1_DATA")[i])
                m[limits+3*i+1] = word(limit["max_amount"])
                m[limits+3*i+2] = word(limit["max_price_per_unit"])
            transactions = {digest: (tx, account)}
            check_tx_frame(m, site, digest, 5, transactions)
            for changed in ({info+4: 4}, {ptr+1: account+1}, {ptr+15: sig, ptr+16: sig+1}, {sig: 20},
                            {ptr+5: digest+1}, {ptr+17: 0, ptr+18: 0} if words else {ptr+18: facts+1}):
                with self.subTest(tx=tx["type"], changed=changed), self.assertRaises(ValueError):
                    check_tx_frame(m | changed, site, digest, 5, transactions)
            if words:
                with self.assertRaisesRegex(ValueError, "span 17 word 8"):
                    check_tx_frame(m | {facts+8: 0}, site, digest, 5, transactions)
            with self.assertRaisesRegex(ValueError, "missing committed"):
                check_tx_frame(m, site, digest, 5, {})

    def test_observer_cannot_skip_or_reorder_contexts(self):
        site = replay.Step(0, replay.Ptr(0, 6918), replay.Ptr(1, 7), replay.Ptr(1, 6))
        m = {(2, i): value for i, value in enumerate([0, 0, 11, 12, 0, 0, 0, 0, 0, 0])}
        ctx, info = replay.Ptr(3, 0), replay.Ptr(4, 0)
        m.update({site.fp-3: ctx, ctx+4: info, info+4: 5})
        call = dispatch.Call(6, 7, 8, (), ())
        observer = Observer({}, {12: [call]}, {}, {12: [("0x1", 0, "0x2")]})
        with self.assertRaisesRegex(ValueError, "context selector"):
            observer.trace(b"", [(site,)], m)
        with self.assertRaisesRegex(ValueError, "missing committed"):
            observer.trace(b"", [(site,)], m | {info+4: 2})
        with self.assertRaises(ValueError):
            observer.trace(b"", [], m)
        with self.assertRaisesRegex(ValueError, "outside transaction range"):
            observer.trace(b"", [], m | {(2, 3): 13})
        self.assertEqual(observer.tx_info_frames, 0)

    def test_all_pinned_heights(self):
        self.assertEqual(tuple(SAMPLES), december.SAMPLES)
        transactions, frames = set(), 0
        for height, (invokes, deploys, _, count) in SAMPLES.items():
            with self.subTest(height=height):
                data = tx_fixture(height)
                pin = json.loads(corpus.PIN.with_name(f"os-{height}.json").read_bytes())
                self.assertEqual(data["block"]["block_number"], height)
                self.assertEqual(len(data["traces"]), invokes + deploys)
                for trace in data["traces"]:
                    digest = word(trace["transaction_hash"])
                    self.assertNotIn(digest, transactions)
                    transactions.add(digest)
                rows = list(dispatch.calls(data["traces"], corpus.PHASES))
                self.assertEqual(dispatch.summary({height: rows}), pin["corpus"]["dispatch"])
                self.assertEqual(len(rows), count)
                frames += len(rows)
        self.assertEqual((len(transactions), frames), (21, 242))

    @unittest.skipUnless(find_spec("starkware"), "requires the pinned OS environment")
    def test_committed_inputs(self):
        for height in SAMPLES:
            with self.subTest(height=height), tempfile.TemporaryDirectory() as tmp:
                public_inputs(height, Path(tmp))

    def test_vm_contexts(self):
        if not RUNNER:
            self.skipTest("use --runner for secure replay")
        for height in SAMPLES:
            with self.subTest(height=height):
                self.check_vm(height)

    def check_vm(self, height):
        archive, pin, transactions, entries, contexts, boundaries = public_inputs(
            height, Path(self.enterContext(tempfile.TemporaryDirectory())))
        legacy = LEGACY.get(height, ())

        class PinnedObserver(Observer):
            # The fixture omits CASM bodies. The live path additionally checks them against state.
            def __call__(self, memory, key, old, kind, selector, offset, slots, code, length):
                same("dispatch format", old, self.calls in legacy)
                same("entry", (hex(key), kind, hex(selector)), entries[self.calls][:3])
                self.calls += 1

        observer = PinnedObserver({}, {height: contexts}, transactions, {height: entries})
        args = argparse.Namespace(runner=RUNNER, historical=False, observe_class=observer, eth=[], starknet=None)
        runner_hash = evidence.digest(RUNNER)
        summary, calls = replay.audit(archive, args)
        same("runner", evidence.digest(RUNNER), runner_hash)
        for key in ("blocks", "calls", "program_hash", "steps", "sha256"):
            same(key, summary[key], pin["replay"][key])
        paths = {"account": 1} if height == 20216482 else {}
        if legacy:
            paths["legacy_syscall"] = len(legacy)
        same("deployment paths", summary.get("deployment_paths", {}), paths)
        same("all entry selectors", observer.calls, len(entries))
        same("Cairo 0 frames", summary["outcomes"].get("legacy", 0), len(legacy))
        same("returned frames", summary["outcomes"]["returned"], SAMPLES[height][3] - len(legacy))
        corpus.account(summary, calls, boundaries, {height: entries}, set())
        same("actual output", observer.header, list(map(word, pin["output_header"])))
        same("validated contexts", observer.tx_info_frames, SAMPLES[height][3])
        totals = observer.totals(summary["calls"], summary["blocks"])
        same("dispatch", totals["dispatch"], pin["corpus"]["dispatch"])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--runner", type=Path, help="trusted VM executable for all pinned dispatch checks")
    RUNNER = p.parse_args().runner
    unittest.main(argv=[sys.argv[0]])
