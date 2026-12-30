"""Offline checks on receipt coverage, legacy classes and the independent PIE comparison."""
import base64
import gzip
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_corpus as corpus  # noqa: E402


def event(children=None):
    return dict(entry_point_type="EXTERNAL", call_type="CALL", class_hash="0x11", entry_point_selector="0x21",
                contract_address="0x41", calls=children or [], is_reverted=False)


def run(block, trace):
    return corpus.block_observations(block, trace, 5, "0x12", set())


def replay_observer(classes, *calls, memory=None):
    stream = bytearray()
    frames = []
    for pcs in calls:
        start = corpus.replay.Step(len(stream)//32, pcs[0], None, None)
        for pc in pcs:
            stream.extend(corpus.replay.REGS.pack(*pc, 0, 0))
        end = corpus.replay.Step(len(stream)//32, None, None, None)
        frames.append((None, start, end))
    observer = corpus.CheckClass(classes)
    if memory is None:
        # Tests of interval and digest checks use a register-relative operand.
        memory = {pc: corpus.CASM_RET for pcs in calls for pc in pcs}
    observer.trace(stream, frames, memory)
    return observer


class Dispatch(unittest.TestCase):
    def setUp(self):
        p, row = corpus.replay.Ptr, corpus.replay.Step
        self.site = row(1, p(0, 6918), None, p(1, 11))
        self.start = row(2, p(10, 4), None, p(1, 28))
        self.back = row(9, p(0, 6919), p(1, 43), None)
        ctx, info, tx, data, out = (p(i, 0) for i in range(2, 7))
        self.cells = {self.site.fp-3: ctx, ctx+2: 2, ctx+3: data, ctx+4: info,
                      info+1: tx, info+2: 6, info+3: 9, tx+5: 11,
                      self.start.fp-4: data, self.start.fp-3: data+2, data: 17, data+1: 18,
                      self.back.ap-2: out, self.back.ap-1: out+1, out: 42}
        self.call = dict(caller_address="0x6", contract_address="0x9", calldata=["0x11", "0x12"],
                         result=["0x2a"], is_reverted=False, calls=[])
        self.rows = [dict(transaction_hash="0xb", trace_root={"execute_invocation": self.call})]

    def test_deploy_account_executes_constructor_before_validation(self):
        d = corpus.os_dispatch
        def at(n, children=()):
            return dict(self.call, contract_address=hex(n), calls=children)
        root = dict(type="DEPLOY_ACCOUNT", validate_invocation=at(2), fee_transfer_invocation=at(3),
                    constructor_invocation=at(0, [at(1)]))
        traces = [dict(transaction_hash="0xa", trace_root=root), *self.rows]
        actual = list(d.calls(traces, corpus.PHASES))
        self.assertEqual([(c.transaction, c.address) for c in actual],
                         [(10, 0), (10, 1), (10, 2), (10, 3), (11, 9)])
        with self.assertRaises(ValueError):
            d.compare({9: actual}, [9, 9], [actual[2], *actual[:2], *actual[3:]])

    def test_order_contents_and_both_abis(self):
        d = corpus.os_dispatch
        actual = d.frame(self.cells, self.site, self.start, self.back)
        expected = {9: list(d.calls(self.rows, corpus.PHASES))}
        self.assertEqual(d.compare(expected, [9, 9], [actual])["calldata_words"], 2)
        old = dict(self.cells)
        old[self.start.fp-4], old[self.start.fp-3] = 2, old[self.start.fp-4]
        old[self.back.ap-2], old[self.back.ap-1] = 1, old[self.back.ap-2]
        legacy = self.site._replace(pc=corpus.replay.Ptr(0, 8906))
        self.assertEqual(d.frame(old, legacy, self.start, self.back), actual)
        for key in [self.start.fp-4, self.start.fp-3]:
            with self.assertRaisesRegex(ValueError, "legacy"):
                d.frame({**old, key: 0}, legacy, self.start, self.back)
        with self.assertRaisesRegex(ValueError, "dispatch count"):
            d.compare(expected, [9, 9], [])
        for field in d.Call._fields:
            changed = actual._replace(**{field: 0})
            with self.assertRaisesRegex(ValueError, field):
                d.compare(expected, [9, 9], [changed])
        with self.assertRaisesRegex(ValueError, "transaction"):
            d.compare({9: [actual], 10: [actual._replace(transaction=12)]}, [9, 10],
                      [actual._replace(transaction=12), actual])

    def test_arrays_and_omitted_subtrees(self):
        d = corpus.os_dispatch
        p = corpus.replay.Ptr
        for key, value in [(self.start.fp-4, 0), (self.start.fp-3, p(5, 3)),
                           (self.back.ap-1, p(7, 1)), (self.back.ap-1, p(6, -1)),
                           (p(5, 0), corpus.PRIME), (p(6, 0), p(0, 2))]:
            with self.assertRaises(ValueError):
                d.frame({**self.cells, key: value}, self.site, self.start, self.back)
        self.assertEqual(d.span({}, 0, 0), d.words([]))
        with self.assertRaises(ValueError):
            d.span({}, 0, 1)
        self.call["calls"] = [{"revert_reason": "RPC omitted execution"}]
        self.assertEqual(len(list(d.calls(self.rows, corpus.PHASES))), 1)
        self.call["is_reverted"] = True
        with self.assertRaises(ValueError):
            list(d.calls(self.rows, corpus.PHASES))



class Corpus(unittest.TestCase):
    def setUp(self):
        self.receipt = dict(transaction_hash="0x19", type="INVOKE", finality_status="ACCEPTED_ON_L1",
                            execution_status="SUCCEEDED")
        pair = dict(transaction=dict(type="INVOKE"), receipt=self.receipt)
        self.block = dict(parent_hash="0x12", block_number=5, starknet_version="0.14.4", transactions=[pair],
                          status="ACCEPTED_ON_L1", transaction_count=1)
        self.body = dict(type="INVOKE", execute_invocation=event([event()]), state_diff=dict(replaced_classes=[]))
        self.trace = [dict(transaction_hash="0x19", trace_root=self.body)]

    def test_branches_are_individual_gates(self):
        totals = dict(contract_syscalls=1, library_syscalls=1, deployments=1, replacements=1)
        outcomes = dict(returned=10000, failed=1, legacy=1, no_slots=1)
        corpus.require_branches(totals, outcomes)
        for group in (totals, outcomes):
            for key in group:
                original, group[key] = group[key], 0
                with self.assertRaisesRegex(ValueError, key):
                    corpus.require_branches(totals, outcomes)
                group[key] = original

    def test_pinned_to_core_output(self):
        pin = json.loads(corpus.PIN.read_bytes())
        header = [int(x, 16) for x in json.loads(corpus.BINDING.read_bytes())["output"][:7]]
        self.assertEqual(pin["core_output"], [hex(x) for x in header])
        self.assertEqual((pin["first"], pin["last"]), (header[2]+1, header[3]))
        self.assertEqual(header[6], int(json.loads(corpus.SNAPSHOT.read_bytes())["os"], 16))
        totals = pin["rpc_totals"]
        self.assertEqual(totals["blocks"], header[3] - header[2])
        self.assertEqual(totals["SUCCEEDED"] + totals["REVERTED"], totals["transactions"])
        classes = pin["rpc_classes"]
        self.assertEqual(classes["matched_legacy_nodes"] + classes["matched_casm_nodes"], totals["invocations"])
        self.assertNotIn("vm", pin)
        old = json.loads(corpus.HISTORY.read_bytes())
        self.assertEqual(old["blocks"], list(corpus.replay.FIXTURES[old["sha256"]][:2]))
        self.assertLess(old["blocks"][1], pin["first"])

    def test_reverts_do_not_inflate_executions(self):
        totals, _ = run(self.block, self.trace)
        self.assertEqual((totals["invocations"], totals["nested"]), (2, 1))
        self.body["execute_invocation"] = dict(revert_reason="reverted")
        with self.assertRaisesRegex(ValueError, "successful"):
            run(self.block, self.trace)
        self.receipt["execution_status"] = "REVERTED"
        totals, rows = run(self.block, self.trace)
        self.assertEqual((totals["revert_only"], totals["invocations"]), (1, 0))
        self.assertFalse(rows[0][-1])
        self.body["execute_invocation"].update(event())
        with self.assertRaisesRegex(ValueError, "revert-only"):
            run(self.block, self.trace)

    def test_block_and_receipt_binding(self):
        for key, value in [("parent_hash", "0x13"), ("block_number", 7), ("transaction_count", 0),
                           ("status", "PENDING"), ("starknet_version", "0.14.3")]:
            with self.assertRaises(ValueError):
                run({**self.block, key: value}, self.trace)
        for trace in [[], [{**self.trace[0], "transaction_hash": "0x77"}]]:
            with self.assertRaises(ValueError):
                run(self.block, trace)
        with self.assertRaisesRegex(ValueError, "repeated"):
            corpus.block_observations(self.block, self.trace, 5, "0x12", {"0x19"})

    def test_legacy_and_fallback(self):
        program = dict(data=["0x1", "0x2"], builtins=["pedersen"])
        wrapped = base64.b64encode(gzip.compress(corpus.canonical(program)))
        cases = dict(EXTERNAL=[dict(selector="0x0", offset="0x1")], L1_HANDLER=[], CONSTRUCTOR=[])
        legacy = dict(program=wrapped, entry_points_by_type=cases)
        old, _, table = corpus.class_table(dict(legacy=legacy))
        self.assertEqual(corpus.entry(table, old, 0, "0x9"), (1, ("pedersen",)))
        with self.assertRaisesRegex(ValueError, "missing"):
            corpus.entry(table, False, 0, "0x9")
        with self.assertRaisesRegex(ValueError, "fallback"):
            corpus.entry({(0, "0x2"): 1, **table}, True, 0, "0x9")

    def test_word_and_slot_binding(self):
        cases = dict(EXTERNAL=[dict(selector="0x21", offset=1, builtins=["pedersen", "poseidon"])],
                     L1_HANDLER=[], CONSTRUCTOR=[])
        casm = dict(bytecode=["0x17", "0x18"], entry_points_by_type=cases)
        classes = {"0x11": corpus.class_table(casm)}
        code = corpus.replay.Ptr(3, 10)
        args = [{code: 23, code+1: 24}, 17, False, 0, 33, 1, ("pedersen", "poseidon"), code, 2]
        observer = replay_observer(classes, [code+1])
        observer(*args)
        self.assertEqual(observer.calls, 1)
        for i, changed in [(0, {code: 23, code+1: 25}), (1, 16), (2, True), (3, 2), (4, 31), (5, 0),
                           (6, ("poseidon", "pedersen")), (8, 1)]:
            with self.assertRaises(ValueError):
                replay_observer(classes, [code+1])(*args[:i], changed, *args[i+1:])
        cases["EXTERNAL"].append(cases["EXTERNAL"][0])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            corpus.class_table(casm)

    def test_segment_markers_and_pc_windows(self):
        code = corpus.replay.Ptr(9, 41)
        cases = dict(EXTERNAL=[dict(selector="0x21", offset=0, builtins=[])], L1_HANDLER=[], CONSTRUCTOR=[])
        casm = dict(bytecode=["0x1", "0x2", "0x3", "0x4"], bytecode_segment_lengths=[2, 2],
                    entry_points_by_type=cases)
        classes = {"0x11": corpus.class_table(casm)}
        marker = corpus.PRIME-1
        memory = {code: 1, code+1: 2, code+2: marker, code+3: 4}
        args = (17, False, 0, 33, 0, (), code, 4)
        observer = replay_observer(classes, [code, code+1])
        observer(memory, *args)
        self.assertEqual(observer.totals(1), dict(class_regions=1, class_steps=2, skip_markers=1,
                                                  code_segment_operands=0))
        for change in [{code+2: 99}, {code+1: marker}, {code+3: 99}]:
            with self.assertRaisesRegex(ValueError, "class words"):
                replay_observer(classes, [code])({**memory, **change}, *args)
        for bad in (code+2, code+3):
            with self.assertRaisesRegex(ValueError, "skipped segment"):
                replay_observer(classes, [code], [code, bad])(memory, *args)
        for bad in (code-1, code+5):
            with self.assertRaisesRegex(ValueError, "outside class"):
                replay_observer(classes, [code, bad])(memory, *args)
        tail = {**memory, code+4: corpus.CASM_RET, code+5: corpus.replay.Ptr(1, 56)}
        replay_observer(classes, [code, code+4])(tail, *args)
        for bad in ({code+4: 2}, {code+5: 56}):
            with self.assertRaises(ValueError):
                replay_observer(classes, [code, code+4])({**tail, **bad}, *args)
        with self.assertRaisesRegex(ValueError, "changed code segment"):
            replay_observer(classes, [code, corpus.replay.Ptr(10, 42)])
        for lengths in ([0], None):
            casm["bytecode_segment_lengths"] = lengths
            full = {"0x11": corpus.class_table(casm)}
            with self.assertRaisesRegex(ValueError, "class words"):
                replay_observer(full, [code])(memory, *args)
            self.assertNotEqual(corpus.class_inventory({}, full), corpus.class_inventory({}, classes))
        for lengths in ([1, 1], [2, 3], [0, 4], [False], [[1, 1], 2], []):
            casm["bytecode_segment_lengths"] = lengths
            with self.assertRaises(ValueError):
                corpus.class_table(casm)

    def test_operand_addressing(self):
        ptr = corpus.replay.Ptr
        pc = ptr(9, 30)

        def access(flags, second=-3, first=-2):
            word = (flags << 48) | ((32768+second) << 32) | ((32768+first) << 16) | 32768
            return corpus.operand({pc: word, ptr(1, 18): pc, ptr(1, 8): ptr(8, 6)}, pc, 20, 10)

        self.assertEqual(access(0), pc-3)
        self.assertEqual(access(2), ptr(8, 3))
        self.assertEqual(access(4, 1), pc+1)
        self.assertEqual(access(8), ptr(1, 7))
        self.assertEqual(access(16), ptr(1, 17))
        for args in [(4,), (12,), (0, -31), (0, 1, -21)]:
            with self.assertRaises(ValueError):
                access(*args)

    def test_skipped_segment_cannot_supply_operand(self):
        ptr = corpus.replay.Ptr
        head = ptr(9, 4)
        other = ptr(11, 1)
        marker = corpus.PRIME-1
        immediate = 0x480680017fff8000
        indirect = 0x800080008000
        cases = dict(EXTERNAL=[dict(selector="0x21", offset=0, builtins=[])], L1_HANDLER=[], CONSTRUCTOR=[])
        for instruction, more, extra in [(immediate, [], {}), (corpus.CASM_RET, [[other]],
                                              {other: indirect, ptr(1, 0): head+2})]:
            casm = dict(bytecode=[hex(instruction), "0x2", "0x3"], bytecode_segment_lengths=[1, 2],
                        entry_points_by_type=cases)
            classes = {"0x11": corpus.class_table(casm)}
            memory = {head: instruction, head+1: marker, head+2: 3, **extra}
            observer = replay_observer(classes, [head], *more, memory=memory)
            self.assertEqual(observer.code_operands, 1)
            with self.assertRaisesRegex(ValueError, "operand in skipped segment"):
                observer(memory, 17, False, 0, 33, 0, (), head, 3)

    def test_plan_modes_do_not_fill_missing_or_reverted_calls(self):
        entries = {i: [("0x2",)] * (i % 4 + 1) for i in range(1, 151)}
        entries[4] = []
        roots = {i: hex(i) for i in range(151)}
        reverted = {3, 8}

        def selected(mode):
            plan = corpus.generation_plan(55, entries, roots, reverted, mode)
            self.assertEqual(plan.get("mode", "dense"), mode)
            self.assertEqual(plan["os"], "0x37")
            return [row["block"] for row in plan["inputs"]]

        self.assertEqual(selected("pilot"), [12])
        self.assertIn(3, selected("dense"))
        self.assertEqual(len(selected("no-reverts")), 100)
        self.assertTrue(reverted.isdisjoint(selected("no-reverts")))
        self.assertEqual(set(selected("all")), set(entries) - {4})
        with self.assertRaisesRegex(ValueError, "unknown plan"):
            selected("unverified")
        with self.assertRaisesRegex(ValueError, "no nonempty"):
            corpus.generation_plan(55, entries, roots, set(entries), "pilot")

    def test_input_plan_breaks_ties_by_height(self):
        entries = {6: [1, 2], 5: [1, 2], 7: [1, 2, 3]}
        roots = {4: "0xa", 5: "0xb", 6: "0xc", 7: "0xd"}
        self.assertEqual(corpus.bake_plan(entries, roots, 2), [
            dict(block=7, before="0xc", after="0xd", rpc_nodes=3),
            dict(block=5, before="0xa", after="0xb", rpc_nodes=2)])

    def test_deduplication_and_order(self):
        summary = dict(blocks=[5, 6], initial_root="0xa", final_root="0xc", calls=2, checks=20)
        identity = [((i, 0, 33, 1), "returned", (), ()) for i in (17, 18)]
        entries = {5: [("0x11", 0, "0x21")], 6: [("0x12", 0, "0x21")]}
        roots = {4: "0xa", 5: "0xb", 6: "0xc"}
        covered = set()
        corpus.account(summary, identity, roots, entries, covered)
        self.assertEqual(covered, {5, 6})
        with self.assertRaisesRegex(ValueError, "overlapping"):
            corpus.account(summary, identity, roots, entries, covered)
        with self.assertRaisesRegex(ValueError, "invocation"):
            corpus.account(summary, identity[::-1], roots, entries, set())
        with self.assertRaisesRegex(ValueError, "root"):
            corpus.account(dict(summary, final_root="0xb"), identity, roots, entries, set())


if __name__ == "__main__":
    unittest.main()
