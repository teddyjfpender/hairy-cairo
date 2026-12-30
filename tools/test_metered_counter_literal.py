"""Fast guards for the literal driver. These do not replace the Lean proof."""
import json
import os
from pathlib import Path
import re
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import upstream_crate  # noqa: E402
import metered_counter_literal as literal  # noqa: E402
import metered_counter_image as image  # noqa: E402
import lean_execution  # noqa: E402


class LiteralInputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        crate = upstream_crate("cairo-lang-starknet")
        cls.original_source = crate / "cairo_level_tests/contracts/new_syntax_test_contract.cairo"
        cls.source = cls.original_source.read_bytes()
        cls.classes = crate / "test_data"

    def test_serialized_pair_and_every_dispatch_row(self):
        pins = image.decode(image.PAIRS.read_bytes())[image.VERSION][image.NAME]
        cls, casm = image.pair(self.classes, image.NAME, pins)
        source, compiled = image.decode(cls.read_bytes()), image.decode(casm.read_bytes())
        self.assertEqual(image.literal(compiled), image.IMAGE.read_text())
        for doc in (source, compiled):
            self.assertEqual(set(doc["entry_points_by_type"]), set(image.KINDS))
        for kind in image.KINDS:
            before = [e["selector"] for e in source["entry_points_by_type"][kind]]
            after = [e["selector"] for e in compiled["entry_points_by_type"][kind]]
            self.assertEqual(before, after)

    def test_modified_artifacts_refused_before_compilation(self):
        # Keep the original two-space serialization, including its final newline.
        # Each input differs in just one field, even for the last bytecode word.
        cls = self.classes / (image.NAME + ".contract_class.json")
        casm = self.classes / (image.NAME + ".compiled_contract_class.json")
        row = ("entry_points_by_type", "EXTERNAL", 0)
        cases = [(cls, ("sierra_program", -1)), (cls, (*row, "selector")),
                 (casm, ("bytecode", -1)), (casm, (*row, "selector")),
                 (casm, (*row, "offset")), (casm, (*row, "builtins", 0))]

        def encode(doc):
            return (json.dumps(doc, ensure_ascii=False, indent=2) + "\n").encode()

        for artifact, path in cases:
            with self.subTest(artifact=artifact.name, field=path), tempfile.TemporaryDirectory() as folder:
                raw = artifact.read_bytes()
                doc = image.decode(raw)
                self.assertEqual(encode(doc), raw)
                parent = doc
                for key in path[:-1]:
                    parent = parent[key]
                value = parent[path[-1]]
                if type(value) is int:
                    replacement = value + 1
                elif value == "range_check":
                    replacement = "bitwise"
                else:
                    replacement = hex(int(value, 0) ^ 1)
                parent[path[-1]] = replacement
                changed = Path(folder) / artifact.name
                changed.write_bytes(encode(doc))
                args = SimpleNamespace(source=self.original_source, original=changed if artifact == cls else cls,
                                       compiled_class=changed if artifact == casm else casm)
                with self.assertRaisesRegex(ValueError, "wrong counter class pair"):
                    literal.base.inputs(args, Path(folder))

    def test_exact_bytes(self):
        text = literal.literal(self.source).decode()
        data = text.split("⟨[", 1)[1].split("].toArray⟩", 1)[0]
        self.assertEqual(bytes(map(int, data.split(","))), self.source)

    def test_native_reader_builds_its_selector_before_importing_the_source(self):
        bridge = literal.base.bridge
        selector = "HairyCairoChecker/SierraCasm/Keccak"
        modules = bridge.slices()
        for name in (*bridge.PROOFS, bridge.READER):
            modules[name] = (bridge.TOOLS / (name + ".lean")).read_bytes()
        native = bridge.native_sources(modules)
        self.assertEqual(list(native), [selector, "MeteredCounterSource", "MeteredCounterActions", bridge.READER])
        self.assertEqual(native[selector], (bridge.ROOT / "checker" / (selector + ".lean")).read_bytes())
        self.assertIs(native[selector], modules[selector])
        del modules[selector]
        with self.assertRaises(KeyError):
            bridge.native_sources(modules)

    def test_vm_build_respects_job_limit(self):
        for jobs, expected in (("", 3), ("1", 1), ("2", 2), ("16", 3)):
            with patch.dict(os.environ, HC_CHECK_JOBS=jobs):
                self.assertEqual(lean_execution.build_jobs(), expected)
        for bad in ("-1", "0", "many"):
            with patch.dict(os.environ, HC_CHECK_JOBS=bad), self.assertRaises(ValueError):
                lean_execution.build_jobs()

    def test_mutations(self):
        for changed in (self.source[:-1], self.source + b" ",
                        self.source.replace(b"current + amount", b"current - amount"),
                        self.source.replace(b"decrease_allowed", b"changed_selector")):
            with self.assertRaisesRegex(ValueError, "source bytes"):
                literal.literal(changed)

    def test_reader_and_class_audits_are_distinct(self):
        native = literal.inputs(self.source, False)
        vm = literal.inputs(self.source, True)
        self.assertEqual(set(vm) - set(native), {"MeteredCounterLiteralClass"})
        self.assertTrue(all(vm[name] == data for name, data in native.items()))
        expected = {"names", "lexed", "parsed", "printed", "actions", "named_eq", "read_named", "read_exact", "accepted", "reader"}
        for modules, wanted in ((native, expected), (vm, expected | {"dispatch", "linked", "original", "closed"})):
            audited = set()
            for name, data in modules.items():
                if name == literal.RUNNER:
                    continue
                actual = re.findall(r"^#print axioms (\w+)$", data.decode(), re.MULTILINE)
                self.assertCountEqual(actual, literal.FILES[name].split())
                self.assertFalse(set(actual) & audited)
                audited.update(actual)
            self.assertEqual(audited, wanted)

    def test_kernel_audit_requires_the_named_reader(self):
        reader = literal.PREFIX + "reader"
        for output in ("", f"'{reader}' depends on axioms: [sorryAx]",
                       f"'{reader}' depends on axioms: [Lean.ofReduceBool]",
                       f"'{literal.PREFIX}accepted' does not depend on any axioms"):
            with self.assertRaises(ValueError):
                literal.audit(output, [reader])

    def test_policy_source_audit(self):
        import test_metered_policy as policy
        source = (policy.counter.IMAGE.parent / (policy.LINK + ".lean")).read_text()
        self.assertCountEqual(re.findall(r"^#print axioms (\w+)$", source, re.MULTILINE), policy.LINK_NAMES)
        names = [policy.reader.bridge.NAMESPACE + "Live." + x for x in policy.LINK_NAMES]
        rows = [f"'{name}' depends on axioms: [propext]" for name in names]
        for bad in (rows[:-1], rows + rows[:1], rows[:-1] + [rows[-1].replace("propext", "sorryAx")]):
            with self.assertRaises(ValueError):
                policy.audit("\n".join(bad), names)

    def test_different_image(self):
        report = dict(ok=True, format=literal.base.FORMAT, theorem=literal.THEOREM,
                      sha256=dict(source=literal.SOURCE_SHA256, checked_class=literal.digest(b"image")))
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            (work / "CheckedClass.lean").write_bytes(b"different")
            with self.assertRaisesRegex(ValueError, "different typed class"):
                literal.extend(None, None, work, self.source, report)

    def test_name_report_shape(self):
        rows = [f"{name} {n}" for n, name in enumerate(sorted(literal.WORDS))]
        self.assertEqual(set(literal.labels("\n".join(rows))), literal.WORDS)
        for bad in (rows[:-1], rows + rows[:1], [*rows, "unused 1"],
                    ["CounterDecreased -1", *rows[1:]], [f"CounterDecreased {2**250}", *rows[1:]]):
            with self.assertRaises(ValueError):
                literal.labels("\n".join(bad))


if __name__ == "__main__":
    unittest.main()
