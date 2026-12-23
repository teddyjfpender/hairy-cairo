"""Check the call-ready list on small programs, without a compiler or a report."""
from collections import Counter
import json
from pathlib import Path
from random import Random
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import call_ready as ready  # noqa: E402
import obligation_frontier  # noqa: E402

V = ready.VERSION


def program(calls, entries, size):
    """Functions at the given entries. calls maps a statement to its callee's index."""
    declared = [{"id": {"id": 100 + i}, "long_id": {"generic_id": "function_call",
                 "generic_args": [{"UserFunc": {"id": i}}]}} for i in range(len(entries))]
    declared.append({"id": {"id": 1}, "long_id": {"generic_id": "drop", "generic_args": []}})
    ends = {*(e - 1 for e in entries[1:]), size - 1}
    stmts = [{"Return": []} if i in ends else
             {"Invocation": dict(libfunc_id={"id": 100 + calls[i] if i in calls else 1}, args=[],
                                 branches=[dict(target="Fallthrough", results=[])])} for i in range(size)]
    funcs = [dict(id={"id": i, "debug_name": f"program::program::f{i}"}, params=[],
                  signature={"ret_types": []}, entry_point=e) for i, e in enumerate(entries)]
    return dict(funcs=funcs, libfunc_declarations=declared, statements=stmts)


def row(name, sierra, native=None, uncovered=()):
    def report(p):
        ids = {d["id"]["id"]: d["long_id"]["generic_id"] for d in p["libfunc_declarations"]}
        uses = [None if "Return" in st else
                [st["Invocation"]["libfunc_id"]["id"], ids[st["Invocation"]["libfunc_id"]["id"]]]
                for st in p["statements"]]
        return dict(statements=len(uses), obligations=[], rows=[
            use and [*use, None if use[1] == ready.CALL or i in uncovered else "hc-math/drop/v1"]
            for i, use in enumerate(uses)], **ready.returned_calls.fields([]))
    native = native or sierra
    return dict(case=name, functions=len(sierra["funcs"]), statements=len(sierra["statements"]),
                status="typed", reason=None, signature_refusals=[], native_sierra=json.dumps(native),
                operations=dict(reference=report(sierra), native=report(native)))


def reference_order(blocks):
    """The order's definition, written out: most rows finished, then most rows
    still blocked, then most uncovered invocations left, then the first name."""
    left = {r: dict(uses) for r, uses in blocks.items()}
    order = []
    while any(left.values()):
        def key(b):
            rows = [uses for uses in left.values() if b in uses]
            return -sum(len(uses) == 1 for uses in rows), -len(rows), -sum(uses[b] for uses in rows), b
        best = min({b for uses in left.values() for b in uses}, key=key)
        order.append((best, -key(best)[0]))
        for uses in left.values():
            uses.pop(best, None)
    return order


class CallReady(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)

    def test_the_order_is_the_frontiers(self):
        self.assertIs(ready.rank, obligation_frontier.rank)
        random = Random(7)
        for trial in range(200):
            blocks = {f"r{i}": Counter({f"b{b}": random.randrange(4) for b in range(7) if random.random() < 0.35})
                      for i in range(random.randrange(9))}
            before = {r: dict(uses) for r, uses in blocks.items()}
            order = ready.frontier_order(blocks)
            with self.subTest(trial=trial):
                self.assertEqual([(p["blocker"], p["rows_finished"]) for p in order], reference_order(blocks))
                self.assertEqual([p["step"] for p in order], list(range(1, len(order) + 1)))
                self.assertEqual({r: dict(uses) for r, uses in blocks.items()}, before)

    def build(self, rows, lines):
        for item in rows:
            (self.base / item["case"]).mkdir(exist_ok=True)
            # The reference and native Sierra are the same unless a test says otherwise.
            sierra = item.pop("reference_sierra", item["native_sierra"])
            (self.base / item["case"] / "program.sierra.json").write_text(sierra)
        return ready.build(rows, lines, self.base)

    @staticmethod
    def open_lines(name, calls):
        return [f"{V}/{name}: missing paired source proof (no registered source proof)",
                *(f"{V}/{name}/{r}: {calls} uncovered invocations across 1 operation IDs" for r in ready.ROUTES)]

    def test_ready_program_and_order(self):
        few = row("few", program({2: 0}, [0, 2], 4))
        many = row("many", program({2: 0, 3: 0}, [0, 2], 5))
        blocked = row("blocked", program({2: 0, 3: 0, 4: 0}, [0, 2], 6))
        lines = self.open_lines("few", 1) + self.open_lines("many", 2) + self.open_lines("blocked", 3)
        lines.append(f"{V}/blocked: incomplete typing")
        result = self.build([blocked, few, many], lines)
        # Finished rows come first, then the number of uncovered calls.
        self.assertEqual([p["program"] for p in result["programs"]], ["many", "few", "blocked"])
        self.assertEqual([p["priority"] for p in result["programs"]], [1, 2, 3])
        self.assertEqual(result["counts"]["routes"], 6)
        self.assertEqual(result["counts"]["call_sites"], 12)
        last = result["programs"][2]["routes"]["native"]
        self.assertEqual(last["other_blockers"], [f"{V}/blocked: incomplete typing"])
        self.assertEqual(last["call_sites"][0], dict(statement=2, caller="program::program::f1",
                         callee="program::program::f0", callee_entry=0, recursive=False))

    def test_reads_every_typing_line(self):
        """The gate names the routes that are only exact up to allocation. Nothing else is accepted."""
        for routes in ("reference", "native", "reference,native"):
            line = f"{V}/few: incomplete typing (only exact-up-to-allocation on {routes})"
            self.assertEqual(ready.read_line(line)[:3], ("few", None, "typing"))
        with self.assertRaisesRegex(ValueError, "unclassified gate line"):
            ready.read_line(f"{V}/few: incomplete typing (discharged)")

    def test_other_operations_are_not_ready(self):
        item = row("mixed", program({2: 0}, [0, 2], 4), uncovered=(0,))
        lines = [line.replace("1 uncovered invocations across 1", "2 uncovered invocations across 2")
                 for line in self.open_lines("mixed", 1)]
        self.assertEqual(self.build([item], lines)["programs"], [])
        # One ready route keeps the program, and names what the other route lacks.
        item["operations"]["native"]["rows"][0][2] = "hc-math/drop/v1"
        lines[2] = self.open_lines("mixed", 1)[2]
        listed, = self.build([item], lines)["programs"]
        self.assertFalse(listed["routes"]["reference"]["call_ready"])
        self.assertEqual(listed["routes"]["reference"]["uncovered"], {"drop": 1, "function_call": 1})
        self.assertIn(lines[1], listed["routes"]["reference"]["other_blockers"])
        self.assertTrue(listed["routes"]["native"]["call_ready"])

    def test_counted_calls_keep_the_program_on_the_list(self):
        """The gate has no operation line for them. The missing source proof still ranks the program."""
        item = row("few", program({2: 0}, [0, 2], 4))
        for route in ready.ROUTES:
            item["operations"][route].update(ready.returned_calls.fields([[2, 0]], "exact-family"))
        with self.assertRaisesRegex(ValueError, "differ"):
            self.build([item], self.open_lines("few", 1))
        result = self.build([item], self.open_lines("few", 1)[:1])
        listed, = result["programs"]
        self.assertEqual([listed["routes"][r]["counted_calls"] for r in ready.ROUTES], [1, 1])
        self.assertTrue(listed["routes"]["native"]["call_ready"])
        self.assertIn("| 1 | `few` | 1 | 1 | 1, 1 | 0, 0 |", ready.markdown(result))

    def test_paired_program_is_done(self):
        result = self.build([row("done", program({2: 0}, [0, 2], 4))], [])
        self.assertEqual((result["programs"], result["already_paired"]), ([], ["done"]))

    def test_returned_view_keeps_the_paired_blocker(self):
        """The weaker claim removes the calls' lines, never the missing source proof."""
        item = row("few", program({2: 0}, [0, 2], 4))
        for route in ready.ROUTES:
            item["operations"][route].update(ready.returned_calls.fields([[2, 0]]))
        coverage = {"profiles": {V: {"cases": [item]}, "2.19.6": {}}}
        data = ready.returned_view(coverage, self.open_lines("few", 1))
        self.assertEqual(data["open"], self.open_lines("few", 1)[:1])
        self.assertEqual(data["frontier"], dict(default=[["paired @ few", 2]], view=[["paired @ few", 2]]))
        self.assertEqual(data["rows"], dict(total=2, clean=0, clean_in_view=0))
        self.assertTrue(data["same_blockers"] and not data["counted"])

    def test_recursion(self):
        # f0 and f1 call each other, and f2 only calls into the cycle.
        sites = ready.call_sites("cycle", program({0: 1, 2: 0, 4: 0}, [0, 2, 4], 6))
        self.assertEqual([s["recursive"] for s in sites], [True, True, False])

    def test_route_differences(self):
        first, second = program({2: 0}, [0, 2], 4), program({3: 0}, [0, 3], 5)
        item = row("moved", first, second)
        item["reference_sierra"] = json.dumps(first)
        listed, = self.build([item], self.open_lines("moved", 1))["programs"]
        self.assertEqual(listed["route_differences"], ["direct_calls", "statements"])

    def test_refusals(self):
        item = row("few", program({2: 0}, [0, 2], 4))
        lines = self.open_lines("few", 1)
        for bad, error in [(f"{V}/few: new kind of gap", "unclassified"),
                           (f"{V}/other: incomplete typing", "outside the report"),
                           (f"{V}/few/third: incomplete typing", "unexpected gate line"),
                           ("2.19.6/few: incomplete typing", "unexpected gate line"),
                           (f"{V}/few/native: 2 uncovered invocations across 1 operation IDs", "differ")]:
            with self.subTest(bad), self.assertRaisesRegex(ValueError, error):
                self.build([item], [*lines, bad])
        item["operations"]["native"]["rows"][2][1] = "drop"
        with self.assertRaisesRegex(ValueError, "differ"):
            self.build([item], lines)

    def test_names(self):
        panic = "core::panic_with_const_felt252::<{}>"
        self.assertEqual(ready.short_name(panic.format(int.from_bytes(b"Out of gas", "big"))), "panic 'Out of gas'")
        for name in (panic.format(0), panic.format(255), panic.format(ord("|"))):
            self.assertEqual(ready.short_name(name), name)
        self.assertEqual(ready.short_name("program::program::main"), "main")

    def test_document_section(self):
        text = "before\n" + ready.BEGIN + "old\n" + ready.END + "after\n"
        self.assertEqual(ready.splice(text, "new\n"), text.replace("old", "new"))
        with self.assertRaises(ValueError):
            ready.splice("no markers", "new")
        self.assertEqual(ready.DOC.read_text().count(ready.BEGIN), 1)


if __name__ == "__main__":
    unittest.main()
