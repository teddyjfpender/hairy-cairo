"""Check the two pinned Invoke payloads and, with --runner, their TxInfo in all eight VM calls."""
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
from os_class_state import tag, word  # noqa: E402
from os_corpus import require, same  # noqa: E402
from os_qualify import checked_header  # noqa: E402

HEIGHT = 20217068
ARCHIVE = corpus.PIN.with_name(f"os-{HEIGHT}.zip")
RUNNER = None


def public_inputs():
    from starkware.crypto.signature.fast_pedersen_hash import pedersen_hash
    same("cairo-lang", version("cairo-lang"), json.loads(corpus.SNAPSHOT.read_bytes())["cairo_lang"])
    pin = json.loads(ARCHIVE.with_suffix(".json").read_bytes())
    same("archive digest", evidence.digest(ARCHIVE), pin["replay"]["sha256"])
    data = json.loads(corpus.PIN.with_name("os-tx-info.json").read_bytes())
    block, traces, update = data["block"], data["traces"], data["update"]
    heights = range(HEIGHT - 10, HEIGHT + 1)
    history = {}
    for n, header in zip(heights, [*data["headers"], block], strict=True):
        same("height", header["block_number"], n)
        if history:
            same("parent", word(header["parent_hash"]), history[n-1][0])
        history[n] = state.block_hash(header), word(header["new_root"])
        same("block hash", word(header["block_hash"]), history[n][0])
    _, rows = corpus.block_observations(block, traces, HEIGHT, hex(history[HEIGHT-1][0]), set())
    same("previous state", word(update["old_root"]), history[HEIGHT-1][1])
    words = list(map(word, pin["output_header"]))
    with tempfile.TemporaryDirectory() as tmp:
        counts, _, _ = blocks.check_block(block, traces, update, history, None, Path(tmp), None, None, words[7])
    same("successful Invoke count", (counts["INVOKE"], counts["SUCCEEDED"], counts["transactions"]), (2, 2, 2))
    transactions = {word(row["receipt"]["transaction_hash"]): row["transaction"] for row in block["transactions"]}
    accounts = [tx["sender_address"] for tx in transactions.values()]
    roots = {}
    same("account boundary proofs", len(data["proofs"]), 2)
    for i, proof in enumerate(data["proofs"]):
        n = HEIGHT-1+i
        roots[n] = root = proof["global_roots"]
        same("state proof", (word(root["block_hash"]), state.global_root(root)), history[n])
        classes = state.address_leaves(root, proof, accounts, pedersen_hash)
        leaves = proof["contracts_proof"]["contract_leaves_data"]
        for account, tx, trace, leaf in zip(accounts, transactions.values(), traces, leaves, strict=True):
            same("sender nonce", word(leaf["nonce"]), word(tx["nonce"])+i)
            for phase in ("validate_invocation", "execute_invocation"):
                same("account class", classes[account], trace["trace_root"][phase]["class_hash"])
    boundaries = checked_header(words, [HEIGHT, HEIGHT], roots)
    contexts = list(dispatch.calls(traces, corpus.PHASES))
    same("pinned dispatches", dispatch.summary({HEIGHT: contexts}), pin["corpus"]["dispatch"])
    entries = [call for _, _, _, calls in rows for call in calls]
    return pin, transactions, entries, contexts, boundaries


def check_tx(memory, ptr, digest, tx):
    """new_syscalls.cairo TxInfo. Span comparisons include the length and all ordered felts."""
    require(isinstance(ptr, replay.Ptr), "invalid TxInfo pointer")
    expected = {0: 3, 1: word(tx["sender_address"]), 2: 0, 5: digest, 6: tag("SN_MAIN"),
                7: word(tx["nonce"]), 10: word(tx["tip"])}
    for i, name in ((13, "nonce"), (14, "fee")):
        expected[i] = ("L1", "L2").index(tx[name + "_data_availability_mode"])
    for offset, value in expected.items():
        same(f"TxInfo word {offset}", dispatch.felt(memory[ptr+offset]), value)
    bounds = []
    for name, label in (("l1_gas", "L1_GAS"), ("l2_gas", "L2_GAS"), ("l1_data_gas", "L1_DATA")):
        limit = tx["resource_bounds"][name]
        bounds.extend([tag(label), word(limit["max_amount"]), word(limit["max_price_per_unit"])])
    for offset, values in ((3, blocks.words(tx["signature"])), (8, bounds),
                           (11, blocks.words(tx["paymaster_data"])), (15, blocks.words(tx["account_deployment_data"])),
                           (17, blocks.words(tx.get("proof_facts", [])))):
        start, end = memory[ptr+offset], memory[ptr+offset+1]
        size = dispatch.length(start, end)
        same(f"TxInfo length {offset}", size, len(values))
        same(f"TxInfo span {offset}", dispatch.span(memory, start, size), dispatch.words(values))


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
        check_tx(m, ptr, 7, tx)
        for p in m:
            value = m[p]
            with self.subTest(cell=p), self.assertRaises(ValueError):
                check_tx(m | {p: value+1}, ptr, 7, tx)
        with self.assertRaisesRegex(ValueError, "crosses segments"):
            check_tx(m | {ptr+4: limits+2}, ptr, 7, tx)

    @unittest.skipUnless(find_spec("starkware"), "requires the pinned OS environment")
    def test_committed_inputs(self):
        _, txs, entries, contexts, _ = public_inputs()
        self.assertEqual((len(txs), len(entries), len(contexts)), (2, 8, 8))

    def test_vm_contexts(self):
        if not RUNNER:
            self.skipTest("use --runner for secure replay")
        pin, transactions, entries, contexts, boundaries = public_inputs()

        class Observer:
            calls = 0

            def trace(self, stream, frames, memory):
                same("actual output", [memory[2, i] for i in range(10)], list(map(word, pin["output_header"])))
                for row, call, entry in zip(frames, contexts, entries, strict=True):
                    same("dispatch", dispatch.frame(memory, *row[:3]), call)
                    ctx = memory[row[0].fp-3]
                    info = memory[ctx+4]
                    same("context selector", memory[info+4], word(entry[2]))
                    check_tx(memory, memory[info+1], call.transaction, transactions[call.transaction])

            def __call__(self, memory, key, old, kind, selector, offset, slots, code, length):
                require(not old, "unexpected legacy dispatch")
                same("entry", (hex(key), kind, hex(selector)), entries[self.calls][:3])
                self.calls += 1

        observer = Observer()
        args = argparse.Namespace(runner=RUNNER, historical=False, observe_class=observer, eth=[], starknet=None)
        runner_hash = evidence.digest(RUNNER)
        summary, calls = replay.audit(ARCHIVE, args)
        same("runner", evidence.digest(RUNNER), runner_hash)
        for key in ("blocks", "calls", "program_hash", "steps", "sha256"):
            same(key, summary[key], pin["replay"][key])
        corpus.account(summary, calls, boundaries, {HEIGHT: entries}, set())
        same("validated contexts", observer.calls, 8)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--runner", type=Path, help="trusted VM executable for the eight dispatch checks")
    RUNNER = p.parse_args().runner
    unittest.main(argv=[sys.argv[0]])
