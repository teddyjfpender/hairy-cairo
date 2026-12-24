"""Controls for the scope inventory of check_lean_policy.py (LN-5).

Run python3 -I tools/test_lean_policy.py. Needs no oracle, compiler or checker.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_lean_policy as policy  # noqa: E402


class ScopeInventory(unittest.TestCase):
    def setUp(self):
        self.source = policy.OBLIGATIONS.read_text(encoding="utf-8")

    def changed(self, old, new):
        self.assertEqual(self.source.count(old), 1, old)
        return self.source.replace(old, new)

    def test_every_external_scope_has_a_probe(self):
        self.assertEqual(policy.declared_scopes(self.source) | {"local"},
                         set(policy.PINNED) | {policy.BOXED} | set(policy.examples()))

    def test_new_scope_needs_a_probe(self):
        source = self.changed("  | deferred\n", "  | deferred\n  | external_new\n").replace(
            '  | .deferred => "deferred"\n', '  | .deferred => "deferred"\n  | .external_new => "external_new"\n')
        self.assertIn("external_new", policy.declared_scopes(source))

    def test_label_drift_is_refused(self):
        row = '  | .external_air => "external_air"\n'
        for source in (self.changed(row, ""), self.changed(row, '  | .external_air => "air"\n'),
                       self.changed("  | deferred\n", "  | deferred\n  | external_new\n")):
            with self.assertRaisesRegex(ValueError, "do not match"):
                policy.declared_scopes(source)

    def test_moved_definition_is_refused(self):
        for name in ("inductive ProofScope where", "def ProofScope.label "):
            with self.assertRaisesRegex(ValueError, "moved"):
                policy.declared_scopes(self.changed(name, "-- "))


if __name__ == "__main__":
    unittest.main()
