"""Bind a nominal linear cursor to its first use and the checked artifacts."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_cursor_coverage as cursor  # noqa: E402


def call(i, args, outs):
    branch = dict(target="Fallthrough", results=[dict(id=x) for x in outs])
    return dict(Invocation=dict(libfunc_id=dict(id=i), args=[dict(id=x) for x in args], branches=[branch]))


class CursorCoverage(unittest.TestCase):
    def setUp(self):
        self.version = "2.22.0"
        self.ty = dict(id=dict(id=2), long_id=dict(generic_id="System", generic_args=[]),
                       declared_type_info=dict(cursor.FLAGS))
        self.stmts = [call(0, [4], [5]), call(1, [], []), dict(Return=[dict(id=3), dict(id=5)])]
        self.program = dict(type_declarations=[self.ty], statements=self.stmts, libfunc_declarations=[
            dict(id=dict(id=0), long_id=dict(generic_id="store_temp", generic_args=[dict(Type=dict(id=2))])),
            dict(id=dict(id=1), long_id=dict(generic_id="branch_align", generic_args=[]))])
        self.raw = json.dumps(self.program)
        self.proof = dict(mode="metered", kernel=True, scope="complete", sierra_sha256=sha256(self.raw.encode()).hexdigest(),
                          casm_sha256="1"*64, certificate_sha256="2"*64, meta_sha256="3"*64, costs_sha256="4"*64)
        self.report = dict(rows=[[0, "store_temp", cursor.RULE], [1, "branch_align", None], None],
                           backend=self.proof, upstream="cairo-lang-" + self.version)
        self.row = dict(case="program", native_sierra=self.raw, operations={"native": self.report,
                                                                           "reference": deepcopy(self.report)})

    def test_path(self):
        self.assertEqual(cursor.contexts(self.raw, self.report), [(0, 0, 2, "System", 4, 5, (2, 1, "return"))])
        self.stmts[1] = call(1, [5, 3], [8])
        self.assertEqual(cursor.contexts(json.dumps(self.program), self.report)[0][-1], (1, 0, 1))

    def test_invalid_path(self):
        for replacement in (call(1, [5, 5], []), call(1, [], [5]), dict(Return=[])):
            with self.subTest(replacement=replacement), self.assertRaises(ValueError):
                cursor.consumer([self.stmts[0], replacement, self.stmts[-1]], 1, 5)
        for target in (0, 1, 99):
            with self.subTest(target=target), self.assertRaises(ValueError):
                self.stmts[1]["Invocation"]["branches"][0]["target"] = {"Statement": target}
                cursor.consumer(self.stmts, 1, 5)
        self.stmts[1]["Invocation"]["branches"].append({})
        with self.assertRaises(ValueError):
            cursor.consumer(self.stmts, 1, 5)

    def test_nominal_permissions_and_row(self):
        for key in cursor.FLAGS:
            program = deepcopy(self.program)
            flags = program["type_declarations"][0]["declared_type_info"]
            flags[key] = not flags[key]
            with self.subTest(key=key), self.assertRaises(ValueError):
                cursor.contexts(json.dumps(program), self.report)
        for name in (None, "hc-math/store/v1", "hc-math/packet-store/v1", "hc-math/local-store/v1"):
            self.report["rows"][0][2] = name
            with self.assertRaises(ValueError):
                cursor.contexts(self.raw, self.report)

    def test_pins_cover_both_routes_and_all_bytes(self):
        with patch.object(Path, "read_bytes", return_value=self.raw.encode()):
            pins = {(self.version, r): cursor.scope(self.version, r, [self.row], Path("."))
                    for r in ("reference", "native")}
            with patch.dict(cursor.PINS, pins):
                cursor.verify(self.version, [self.row], Path("."), paired=True)
                for route in ("reference", "native"):
                    for key in self.proof:
                        row = deepcopy(self.row)
                        row["operations"][route]["backend"][key] = "0"*64
                        with self.subTest(route=route, key=key), self.assertRaises(ValueError):
                            cursor.verify(self.version, [row], Path("."), paired=True)
                with self.assertRaises(ValueError):
                    cursor.verify(self.version, [self.row, self.row], Path("."), paired=True)


if __name__ == "__main__":
    unittest.main()
