"""Fast guards for the literal driver. These do not replace the Lean proof."""
from pathlib import Path
import re
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import upstream_crate  # noqa: E402
import metered_counter_literal as literal  # noqa: E402


class LiteralInputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        crate = upstream_crate("cairo-lang-starknet")
        cls.source = (crate / "cairo_level_tests/contracts/new_syntax_test_contract.cairo").read_bytes()

    def test_exact_bytes(self):
        text = literal.literal(self.source).decode()
        data = text.split("⟨[", 1)[1].split("].toArray⟩", 1)[0]
        self.assertEqual(bytes(map(int, data.split(","))), self.source)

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
