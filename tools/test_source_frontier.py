"""Test the source frontier: its record, its ranking, its page, and the pieces of the reader.

Usage: python3 -I tools/test_source_frontier.py [HC_CHECK HC_PARSE_DUMP]

Without the two programs, the tests that ask the reader itself are skipped.
"""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import re
import sys
import tempfile
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _cairo_needs as cairo  # noqa: E402
import source_frontier as frontier  # noqa: E402

TOOLS = None
RECORD = json.loads(frontier.RECORD.read_text())
CLAIMS = json.loads(frontier.CLAIMS.read_text())

STRUCT = "#[derive(Copy, Drop)]\nstruct S {\n    a: u8,\n}\n"
# One small text for each piece of the reader. The walk must find exactly these pieces, and the reader must refuse.
WITNESSES = {
    "arrays": "fn f() -> u32 {\n    array![1, 2_u8].len()\n}\n",
    "array-arguments arrays": "fn f(x: Array<u8>) -> u8 {\n    1\n}\n",
    "fixed-arrays": "fn f(x: [u8; 2]) -> u8 {\n    1\n}\n",
    "for": "fn f() -> u8 {\n    let mut s = 0;\n    for i in 0..3_u8 {\n        s += i;\n    }\n    s\n}\n",
    "snapshots": "fn f(x: @u8) -> u8 {\n    *x\n}\n",
    "moves": "#[derive(Drop)]\nstruct S {\n    a: u8,\n}\nfn f(x: u8) -> u8 {\n    x\n}\n",
    "u256": "fn f(x: u256, y: NonZero<u256>) -> (u256, u256) {\n    core::integer::u256_safe_div_rem(x, y)\n}\n",
    "u512": "use core::integer::u512_safe_divmod_by_u256;\nfn f(x: u8) -> u8 {\n    x\n}\n",
    "consts": "const A: u8 = 1;\nfn f() -> u8 {\n    1\n}\n",
    "modules": "mod m {\n    fn g() -> u8 {\n        1\n    }\n}\nfn f() -> u8 {\n    1\n}\n",
    "aliases": "type A = u8;\nfn f(x: A) -> u8 {\n    x\n}\n",
    "generics": "fn g<T>(x: u8) -> u8 {\n    x\n}\n",
    "traits": "trait T {\n    fn g(x: u8) -> u8;\n}\nfn f(x: u8) -> u8 {\n    x\n}\n",
    "defaults": "#[derive(Copy, Drop, Default)]\nstruct S {\n    a: u8,\n}\nfn f(x: u8) -> u8 {\n    x\n}\n",
    "attributes": "#[must_use]\nfn f(x: u8) -> u8 {\n    x\n}\n",
    "patterns": "fn f(x: u8) -> u8 {\n    match x {\n        0 => 1,\n        _ => 2,\n    }\n}\n",
    "closures": "fn f(x: u8) -> u8 {\n    let g = |y: u8| y + 1;\n    g(x)\n}\n",
    "extern": "extern fn g(x: u8) -> u8 nopanic;\nfn f(x: u8) -> u8 {\n    x\n}\n",
    "strings": "fn f(x: u8) -> u8 {\n    assert!(x != 0, \"zero\");\n    x\n}\n",
    "options": "fn f(x: Result<u8, u8>) -> u8 {\n    x.unwrap_or(1)\n}\n",
    "integers": "use core::num::traits::CheckedAdd;\nfn f(x: u8) -> Option<u8> {\n    x.checked_add(1)\n}\n",
    "bounded": "fn f(x: core::internal::bounded_int::BoundedInt<0, 3>) -> u8 {\n    1\n}\n",
    "gas": "fn f() -> u128 {\n    core::testing::get_available_gas()\n}\n",
    "boxes": "fn f(x: Box<u8>) -> u8 {\n    x.unbox()\n}\n",
    "dictionaries": "fn f(ref x: Felt252Dict<u8>) -> u8 {\n    x.get(1)\n}\n",
    "hashes": "fn f(x: felt252) -> felt252 {\n    core::pedersen::pedersen(x, x)\n}\n",
    "curves": "fn f(x: core::ec::EcPoint) -> u8 {\n    1\n}\n",
    "circuits": "use core::circuit::u384;\nfn f(x: u384) -> u8 {\n    1\n}\n",
    "qm31": "use core::qm31::qm31;\nfn f(x: qm31) -> u8 {\n    1\n}\n",
    "serde": "#[derive(Copy, Drop, Serde)]\nstruct S {\n    a: u8,\n}\nfn f(x: u8) -> u8 {\n    x\n}\n",
    "syscalls": "fn f() -> starknet::ContractAddress {\n    starknet::get_caller_address()\n}\n",
    "contracts modules moves": "#[starknet::contract]\nmod c {\n    #[storage]\n    struct Storage {\n        a: u8,\n    }\n}\n",
    "testing": "fn f() {\n    starknet::testing::set_block_number(1)\n}\n",
}
# Texts that the reader takes.
TAKEN = {
    "loop": "fn f(n: u8) -> u8 {\n    let mut i: u8 = 0;\n    while i != n {\n        i += 1;\n    }\n    i\n}\n",
    "struct": STRUCT + "fn f(x: S) -> u8 {\n    let S { a } = x;\n    a\n}\n",
    "match": "fn f(x: Option<u8>) -> u8 {\n    match x {\n        Some(v) => v,\n        None => 0,\n    }\n}\n",
    "panic": "fn f(x: u8) -> u8 {\n    if x == 0 {\n        panic(array!['zero', 1]);\n    }\n    x\n}\n",
    "felt division": "fn f(x: felt252, y: NonZero<felt252>) -> felt252 {\n    core::felt252_div(x, y)\n}\n",
    "traits": "use core::num::traits::WideMul;\nfn f(x: u8) -> u16 {\n    x.wide_mul(x)\n}\n",
    "wide": "use core::integer::{u512, u512_safe_div_rem_by_u256};\nuse core::num::traits::{Sqrt, WideMul};\n"
            "fn g(x: u512) -> u128 {\n    x.limb0\n}\nfn f(x: u256, n: NonZero<u256>) -> u128 {\n"
            "    let (q, r) = u512_safe_div_rem_by_u256((x + 1_u256).wide_mul(x), n);\n"
            "    let u256 { low, high: _ } = r;\n    g(q) / 2 + low.wide_mul(low).sqrt()\n}\n",
    "felt division": "fn f(x: felt252, y: NonZero<felt252>) -> felt252 {\n    core::felt252_div(x, y)\n}\n",
    "ref": "fn g(ref x: u8) {\n    x += 1;\n}\nfn f(x: u8) -> u8 {\n    let mut y = x;\n    g(ref y);\n    y\n}\n",
}
# The first refusal of the reader, and the piece that it belongs to.
FIRST = [
    (r"`for` in", "for"), (r"`extern`", "extern"), (r"explicit type arguments", "generics"), (r"string in double", "strings"),
    (r"snapshot", "snapshots"), (r"fixed-size", "fixed-arrays"), (r"closure", "closures"),
    (r"`trait`", "traits"), (r"`const`", "consts"), (r"bytes31", "strings"), (r"Felt252Dict", "dictionaries"),
    (r"core::ec::", "curves"), (r"traits::Sqrt", "integers"), (r"u512", "u512"),
    (r"u256_inv_mod", "u256"), (r"get_available_gas", "gas"), (r"testing::set", "testing"), (r"StorageAddress", "syscalls"),
    (r"pedersen|poseidon|HashState|core::keccak", "hashes"),
]


def row(*source, **step):
    """A row of the record."""
    base = {"advice": {}, "counter": True, "gates": {"metered": None, "runs": None, "typed": None}, "priced": True,
            "rule": {}, "signature": [], "typing": {}}
    return {"reader": "unsupported" if source else None, "ref-and-values": [], "source": {x: ["why"] for x in source},
            "with-gas": base | step, "without-gas": "same"}


class Ranking(unittest.TestCase):
    def test_greedy(self):
        rows = frontier.rank({"p": {"a"}, "q": {"a"}, "r": {"a", "b"}, "s": {"c"}, "t": set()})
        self.assertEqual([r["piece"] for r in rows], ["a", "b", "c"])
        self.assertEqual([r["alone"] for r in rows], [2, 0, 1])
        self.assertEqual([r["needed"] for r in rows], [3, 1, 1])
        self.assertEqual([r["total"] for r in rows], [3, 4, 5])
        self.assertEqual([r["new"] for r in rows], [["p", "q"], ["r"], ["s"]])

    def test_together(self):
        # No piece finishes anything alone. The pair that finishes two programs comes first.
        rows = frontier.rank({"p": {"a", "b"}, "q": {"a", "b"}, "r": {"c", "d"}, "s": {"b", "c", "e"}})
        self.assertEqual([r["piece"] for r in rows], ["b", "a", "c", "d", "e"])
        self.assertEqual([r["total"] for r in rows], [0, 2, 2, 3, 4])

    def test_order_of_the_input(self):
        table = {"p": {"a", "b"}, "q": {"b", "c"}, "r": {"c", "a"}, "s": {"d"}}
        self.assertEqual(frontier.rank(table), frontier.rank(dict(reversed(table.items()))))

    def test_everything_ends(self):
        for goal in frontier.GOALS:
            table = frontier.table(RECORD, CLAIMS, goal)
            rows = frontier.rank(table)
            self.assertEqual(rows[-1]["total"], len(table))
            self.assertEqual({r["piece"] for r in rows}, set().union(*table.values()))
            done = set()
            for r in rows:
                before = {n for n, x in table.items() if x <= done}
                done.add(r["piece"])
                after = {n for n, x in table.items() if x <= done}
                self.assertEqual((sorted(after - before), len(after)), (r["new"], r["total"]))
                self.assertEqual(r["alone"], sum(1 for x in table.values() if x == {r["piece"]}))


class Needs(unittest.TestCase):
    def test_gas(self):
        needs = lambda x, goal="with-gas": set(frontier.needs(x, goal))  # noqa: E731
        self.assertEqual(needs(row()), set())
        self.assertEqual(needs(row(counter=False)), set())
        self.assertEqual(needs(row(counter=False, gates={"metered": "unsupported charged program", "runs": None, "typed": None})), set())
        gate = {"runs": "why", "typed": None}
        self.assertEqual(needs(row(gates=gate | {"metered": "unsupported charged program"})), {"charged"})
        self.assertEqual(needs(row(gates=gate | {"metered": "detached metadata or nonconstant charges"})), {"token-costs"})
        self.assertEqual(needs(row(), "without-gas"), set())
        self.assertEqual(needs(row(priced=False), "without-gas"), {"loop-prices"})
        advice = row(advice={"advice": ["alloc_local"]})
        self.assertEqual([needs(advice, goal) for goal in frontier.GOALS], [set(), set(), {"advice"}])

    def test_steps(self):
        found = frontier.needs(row("u256", rule={"u256": ["u256_safe_divmod"]}, typing={"layouts": ["enum_init"]},
                                   signature=["array-arguments"]), "with-gas")
        self.assertEqual({k: sorted(v) for k, v in found.items()},
                         {"u256": ["rule", "source"], "layouts": ["typing"], "array-arguments": ["typing"]})
        refused = row(gates={"metered": None, "runs": "why", "typed": "why"})
        self.assertEqual(set(frontier.needs(refused, "with-gas")), {"layouts"})

    def test_operations(self):
        for op, args, pieces in (
            ("u8_bitwise", [], {"bitwise"}), ("unbox", ["felt252"], {"boxes"}), ("hades_permutation", [], {"hashes"}),
            ("store_temp", ["Array<u8>"], {"arrays"}), ("drop", ["Snapshot<Array<u8>>"], {"arrays"}),
            ("dup", ["Snapshot<Struct<user type, u8>>"], {"snapshots"}), ("enum_init", ["Enum<user type, u8>"], {"layouts"}),
            ("store_temp", ["Struct<user type, Felt252Dict<u8>, Array<u8>>"], {"arrays", "dictionaries"}),
            ("array_snapshot_pop_front", ["u8"], {"arrays"}), ("array_snapshot_multi_pop_front", ["u8"], {"fixed-arrays"}),
            ("sha256_process_block_syscall", [], {"hashes"}), ("deploy_syscall", [], {"syscalls"}),
            ("secp256k1_new_syscall", [], {"curves"}),
        ):
            self.assertEqual(frontier.op_pieces(op, args, "boxes"), pieces, op)
        with self.assertRaisesRegex(ValueError, "no piece for the Sierra operation new_thing"):
            frontier.op_pieces("new_thing", [], "arrays")


class Record(unittest.TestCase):
    def test_inventory(self):
        self.assertEqual(RECORD["format"], frontier.FORMAT)
        self.assertEqual(set(RECORD["programs"]), {p.parent.name for p in frontier.CORPUS.glob("*/program.cairo")})
        self.assertEqual(set(RECORD["examples"]), {p.parents[1].name for p in frontier.EXAMPLES.glob("*/src/lib.cairo")})
        pins = json.loads((frontier.REPO / "docs/spec/class-binding-fixtures.json").read_text())[RECORD["cairo"]]
        self.assertEqual(set(RECORD["contracts"]), {name.split("__")[0] for name in pins})

    def test_rules(self):
        frontier.checked(RECORD, CLAIMS)
        self.assertEqual(frontier.RECORD.read_text(), frontier.encoded(RECORD))

    def test_no_counter(self):
        """If a program has no gas counter and the checker accepts both halves, it has the claim. The two gas modes
        can give different Sierra, also for a program without a counter, so each mode has its own answer."""
        done, seen = frontier.general_claims(CLAIMS), {"with-gas": 0, "without-gas": 0}
        for name, found in RECORD["programs"].items():
            for goal in seen:
                step = found["with-gas"] if found[goal] == "same" else found[goal]
                if not step.get("counter", True) and step.get("follows", "why") is None and step.get("gates", {}).get("typed", "why") is None:
                    seen[goal] += 1
                    self.assertIn(name, done[goal], goal)
        self.assertTrue(all(seen.values()), seen)

    def test_page(self):
        text = frontier.PAGE.read_text(encoding="utf-8")
        self.assertEqual(text, frontier.filled(text, frontier.pages(RECORD, CLAIMS)),
                         "the tables differ from the record. Run tools/source_frontier.py --write")

    def test_first_refusal(self):
        for name, found in RECORD["programs"].items():
            if found["reader"]:
                pieces = [piece for text, piece in FIRST if re.search(text, found["reader"])]
                if "`ref`" in found["reader"]:
                    pieces = ["serde"]
                if "attributes" in found["source"]:
                    pieces.append("attributes")
                self.assertTrue(pieces, f"{name}: {found['reader']}")
                self.assertTrue(set(pieces) & set(found["source"]), f"{name}: {found['reader']}")

    def test_missing_reason(self):
        """A record with a reason taken away is wrong."""
        for name, change, message in (
            ("keccak_u256", lambda x: x["source"].clear(), "the reader and the walk differ"),
            ("storage_roundtrip", lambda x: x.update(source={}, reader=None), "no claim and no reason"),
            ("loop_sum", lambda x: x["with-gas"].update(typing={"arrays": ["drop"]}), "the typing gate accepts"),
            ("u32_math", lambda x: x["with-gas"].update(advice={"advice": ["drop"]}), "the advice is complete"),
            ("bitwise_ops", lambda x: x["with-gas"].update(rule={}), "the step to Sierra says"),
            ("loop_sum", lambda x: x["with-gas"].update(rule={"arrays": ["drop"]}), "the step to Sierra says"),
            ("loop_sum", lambda x: x.update(source={"for": ["why"]}, reader="why"), "a claim for a file that the reader refuses"),
            ("div_rem", lambda x: x["with-gas"].update(rule={"nothing": ["drop"]}, follows="why"), "still needs"),
        ):
            wrong = deepcopy(RECORD)
            change(wrong["programs"][name])
            with self.assertRaisesRegex(ValueError, message, msg=name):
                frontier.checked(wrong, CLAIMS)

    def test_claims(self):
        """A stored file is no claim here, and a claim without a run does not count as one with a run."""
        claims = {"with-gas": {"a": {"claims": [], "source": ["exact, stored file"]},
                               "b": {"claims": ["source-to-casm"], "source": ["exact", "exact, stored file"]}},
                  "without-gas": {"c": {"claims": ["source-to-casm"], "source": ["exact-words, no run shown"]},
                                  "d": {"claims": ["source-to-casm"], "source": ["exact-words"]}, "e": {"claims": []}}}
        self.assertEqual(frontier.general_claims(claims),
                         {"with-gas": {"b"}, "without-gas": {"c", "d"}, "without-gas-run": {"d"}})


class Text(unittest.TestCase):
    def test_expanded(self):
        self.assertEqual(cairo.expanded("fn f() { array![1, m![2]]; 'a![' }"), "fn f() { macro__array(1, macro__m(2)); 'a![' }")
        self.assertEqual(cairo.expanded("// array![\nlet x = !y;"), "// array![\nlet x = !y;")

    def test_chunks(self):
        self.assertEqual(cairo.chunks("use a::{b, c};\n#[x(1)]\nfn f(x: [u8; 2]) {\n    { }\n}\nconst A: u8 = 1;\n"),
                         ["use a::{b, c};", "#[x(1)]\nfn f(x: [u8; 2]) {\n    { }\n}", "const A: u8 = 1;"])

    def test_mixed_functions(self):
        text = ("fn a(ref x: u8, ref y: u8) {}\nfn b(x: (u8, u8), y: Option<u8>) {}\nfn c<T, +Drop<T>>(ref x: u8, y: T) {}\n"
                "trait T {\n    fn d(ref self: S, x: Map::<u8, u8>);\n    fn e();\n}\n// fn f(ref x: u8, y: u8) {}\n")
        self.assertEqual(cairo.mixed_functions(text), ["c", "d"])

    def test_tree(self):
        top = cairo.tree("(SyntaxFile (Arg 'a b' (ExprPath x)) \"c d\")")
        self.assertEqual((top.kids[0].kids[0], top.kids[0].kids[1].kids, top.kids[1]), ("'a b'", ["x"], '"c d"'))


class Reader(unittest.TestCase):
    """The walk and the reader in Lean agree."""

    def setUp(self):
        if TOOLS is None:
            self.skipTest("needs HC_CHECK and HC_PARSE_DUMP")

    def found(self, text):
        with tempfile.TemporaryDirectory() as folder:
            return TOOLS.source(text, Path(folder))

    def test_witnesses(self):
        seen = set()
        for pieces, text in WITNESSES.items():
            with self.subTest(pieces):
                answer = self.found(text)
                self.assertEqual(sorted(answer["source"]), sorted(pieces.split()))
                self.assertIsNotNone(answer["reader"])
                seen |= set(pieces.split())
        # The reader takes a function with value and `ref` parameters. The step to Sierra refuses it.
        self.assertEqual(seen | {"ref-and-values"}, set(cairo.PIECES))

    def test_taken(self):
        for name, text in TAKEN.items():
            with self.subTest(name):
                self.assertEqual(self.found(text), {"reader": None, "ref-and-values": [], "source": {}})

    def test_mixed_parameters(self):
        text = "fn g(ref x: u8, y: u8) {\n    x += y;\n}\nfn f(x: u8) -> u8 {\n    let mut y = x;\n    g(ref y, 1);\n    y\n}\n"
        self.assertEqual(self.found(text), {"reader": None, "ref-and-values": ["g"], "source": {}})

    def test_unknown_name(self):
        with self.assertRaisesRegex(ValueError, "no piece for function new_thing"):
            self.found("fn f(x: u8) -> u8 {\n    new_thing(x)\n}\n")

    def test_missed_reason(self):
        """If the walk misses a reason, the comparison with the reader stops the run."""
        before = cairo.File.on_ExprFor
        cairo.File.on_ExprFor = lambda self, e: ("()",)
        try:
            with self.assertRaisesRegex(ValueError, "the reader says"):
                self.found(WITNESSES["for"])
            with self.assertRaisesRegex(ValueError, "the reader refuses a part without a known reason"):
                self.found(WITNESSES["for"] + "fn g(x: [u8; 2]) -> u8 {\n    1\n}\n")
        finally:
            cairo.File.on_ExprFor = before


if __name__ == "__main__":
    if len(sys.argv) > 1:
        checker, dump = (str(Path(x).resolve()) for x in sys.argv[1:3])
        TOOLS = frontier.Tools(SimpleNamespace(checker=checker, dump=dump))
    unittest.main(argv=sys.argv[:1])
