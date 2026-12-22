"""Negative controls for the common semantic contract and native replay."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import semantic_coverage as semantic  # noqa: E402


class JointProof(unittest.TestCase):
    def setUp(self):
        self.name = "u512_divmod"
        version = self.version = "2.22.0"
        native = json.dumps(dict(funcs=[{}, {}], statements=[{}, {}, {}]))
        sierra = sha256(native.encode()).hexdigest()
        lir = dict(format="hc-check/lir-sierra/v1", fragment="linear-blocks-v1", upstream="cairo-lang-" + version,
                   metered=True, functions=2, blocks=3, statements=3, lir_sha256="a"*64, sierra_sha256=sierra,
                   certificate_sha256="b"*64, theorem="HairyCairoChecker.LirSierra.backward",
                   composition="HairyCairoChecker.LirSierra.check_sound_typed")
        setup = dict(format="hc-check/sierra-casm/v1", mode="metered", scope="complete", kernel=True,
                     proof_scopes={}, costs_sha256="c"*64, casm_sha256="d"*64, meta_sha256="e"*64,
                     certificate_sha256="f"*64)
        source = dict(setup, sierra_sha256="1"*64)
        target = dict(setup, sierra_sha256=sierra, proof_scopes={"allocation": 1})
        sites = [[1, "allocation"]]
        claims = dict(format="hc-check/semantic/v1", upstream="cairo-lang-" + version, production=False,
                      casm="conditional-on-Automatic.Run", machine_existence=False, source_preservation=False,
                      scope="all-functions", theorem="HairyCairoChecker.V1.Semantic.Accepted.sound")
        self.row = dict(
            case=self.name, functions=1, statements=2, status="typed", native_sierra=native, native_lir=lir,
            operations=dict(reference=dict(backend=source, rows=[None]*2, obligations=[]),
                            native=dict(backend=target, rows=[None]*3, obligations=sites)),
            semantics=dict(
                reference=dict(claims, backend=deepcopy(source), functions=1, statements=2,
                               returns="unique-raw", route="sierra", exactness="deterministic",
                               exactness_theorem="HairyCairoChecker.V1.Semantic.Accepted.deterministic_returns"),
                native=dict(claims, backend=deepcopy(target), functions=2, statements=3,
                            returns="exact-family", route="lir-sierra", exactness="exact-up-to-allocation",
                            exactness_theorem="HairyCairoChecker.V1.Semantic.Accepted.returns_up_to_allocation",
                            lir_sha256="a"*64,
                            lir_certificate_sha256="b"*64,
                            composition="HairyCairoChecker.V1.Semantic.Accepted.placed")))
        artifact = sha256(semantic.encoded([version, [(self.name, lir, target)]])).hexdigest()
        obligations = sha256(semantic.encoded([version, [(self.name, sierra, sites)]])).hexdigest()
        for table, pin in [(semantic.NATIVE_ARTIFACTS, artifact), (semantic.NATIVE_SCOPE, (2, 3)),
                           (semantic.NATIVE_OBLIGATIONS, obligations)]:
            p = patch.dict(table, {version: pin})
            p.start()
            self.addCleanup(p.stop)

    def verify(self, *rows):
        return semantic.verify(self.version, rows, {self.name: (1, 2)}, {}, True)

    def test_route_and_determinism_are_independent(self):
        summary = self.verify(self.row)
        self.assertEqual(summary["reference"]["deterministic"], 1)
        self.assertEqual(summary["native"]["families"], 1)
        self.assertEqual(summary["native"]["proved_functions"], 2)
        with self.assertRaises(ValueError):
            self.verify(self.row, self.row)
        for side in ["reference", "native"]:
            for key, value in self.row["semantics"][side].items():
                with self.subTest(side=side, key=key), self.assertRaises(ValueError):
                    q = deepcopy(self.row)
                    q["semantics"][side][key] = int(value) if type(value) is bool else "wrong"
                    self.verify(q)
            for choice in ["lost", "different", "extra", "refusal"]:
                q = deepcopy(self.row)
                results = q["semantics"]
                if choice == "lost":
                    del results[side]
                elif choice == "different":
                    results[side] = results["reference" if side == "native" else "native"]
                elif choice == "extra":
                    results[side]["unconditional"] = True
                else:
                    results[side] = {"refusal": "OBL-SEMANTIC: OBL-AUTO-TYPE: x / OBL-AUTO-OUTCOME: y"}
                with self.assertRaises(ValueError):
                    self.verify(q)

    def test_exactness_is_read_from_the_receipt_and_never_promoted(self):
        family, raw = (self.row["semantics"][route] for route in ("native", "reference"))
        self.assertEqual(semantic.exactness(family), "exact-up-to-allocation")
        self.assertEqual(semantic.exactness(raw), "deterministic")
        fields = ("returns", "exactness", "exactness_theorem")
        # Every partial relabelling is inconsistent; the full one names the wrong policy.
        for changed in [fields[:1], fields[1:2], fields[2:], fields[1:], fields[:2], fields]:
            q = deepcopy(self.row)
            claim = q["semantics"]["native"]
            claim.update({key: raw[key] for key in changed})
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                self.verify(q)
            if changed != fields:
                with self.assertRaises(ValueError):
                    semantic.exactness(claim)
        for key in fields:
            for value in (None, "", "exact", True, ["deterministic"], {}):
                with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                    semantic.exactness(dict(family, **{key: value}))
            with self.assertRaises(ValueError):
                semantic.exactness({k: v for k, v in family.items() if k != key})
        for other in (None, {}, [], {"refusal": "x"}, dict(family, refusal="x")):
            with self.assertRaises(ValueError):
                semantic.exactness(other)

    def test_structural_policy_is_exact_family_with_a_pinned_scope(self):
        name = "loop_sum"
        for route in ("reference", "native"):
            for case in semantic.STRUCTURAL:
                self.assertEqual(semantic.policy(case, route, {}, {}), "exact-family")
                # A recursive program is never reported as deterministic.
                self.assertEqual(semantic.exactness({"returns": semantic.policy(case, route, {}, {}),
                    **dict(zip(("exactness", "exactness_theorem"), semantic.EXACTNESS["exact-family"]))}),
                    "exact-up-to-allocation")
            self.assertIsNone(semantic.policy("other", route, {}, {}))
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            semantic.verify(self.version, [], {name: (1, 2)}, {}, True)
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            semantic.verify(self.version, [], {}, {name: (1, 2)}, True)

    def test_rebinding_every_receipt_cannot_move_a_pinned_artifact_or_site(self):
        for table in ["native_lir", "backend"]:
            original = (self.row["native_lir"] if table == "native_lir"
                        else self.row["operations"]["native"]["backend"])
            for key, value in original.items():
                with self.subTest(table=table, key=key), self.assertRaises(ValueError):
                    q = deepcopy(self.row)
                    lir = q["native_lir"]
                    backend = q["operations"]["native"]["backend"]
                    target = lir if table == "native_lir" else backend
                    target[key] = int(value) if type(value) is bool else "9"*64
                    q["semantics"]["native"] = semantic.contract(self.version, "exact-family", backend, 2, 3, lir)
                    self.verify(q)
        for change in ("program", "position", "omitted"):
            with self.subTest(change=change), self.assertRaises(ValueError):
                q = deepcopy(self.row)
                if change == "program":
                    q["native_sierra"] += " "
                else:
                    q["operations"]["native"]["obligations"] = [] if change == "omitted" else [[2, "allocation"]]
                self.verify(q)

    def test_refusals_are_explicit_and_nonpositive(self):
        row = deepcopy(self.row)
        del row["native_lir"], row["operations"]["native"], row["native_sierra"]
        row.update(case="other", status="conditional", reason="OBL-AUTO-TYPE: domain")
        row["semantics"] = {"reference": {"refusal": "OBL-SEMANTIC: OBL-AUTO-TYPE: domain / OBL-AUTO-OUTCOME: abi"}}
        def verify():
            return semantic.verify(self.version, [row], {}, {}, False)
        self.assertEqual(verify()["reference"]["unproved"], 1)
        self.assertEqual(verify()["reference"]["proved_statements"], 0)
        for denied in ({}, None, self.row["semantics"]["reference"], {"refusal": "checker failed"},
                       {"refusal": "OBL-SEMANTIC: OBL-AUTO-TYPE: wrong / OBL-AUTO-OUTCOME: abi"}):
            row["semantics"]["reference"] = denied
            with self.assertRaises(ValueError):
                verify()


if __name__ == "__main__":
    unittest.main()
