"""Controls for the user-supplied Payment driver. The paired VM test is separate."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import payment_evidence as payment  # noqa: E402
from allowance_scenario import scenario  # noqa: E402
from check_class_binding import Rejected, decode  # noqa: E402


class PaymentTest(unittest.TestCase):
    def test_default_history(self):
        self.assertEqual(payment.history(payment.DEFAULT), scenario(payment.request))

    def test_custom_history(self):
        args = dict(payment.DEFAULT, grant=2**128-1,
                    transfers=[dict(caller=0, amount=0), dict(caller=2**251-1, amount=2**128-1)])
        calls = payment.history(args)
        self.assertEqual(len(calls), 5)
        self.assertEqual(calls[3]["calldata"], [str(2**128-1)])
        self.assertEqual(calls[3]["caller"], 2**251-1)
        self.assertEqual(calls[4]["name"], "balances")

    def test_no_implicit_conversion_or_unbounded_history(self):
        bad = [dict(spender=-1), dict(spender=2**251), dict(grant=2**128), dict(extra=1),
               dict(balance=True), dict(transfers=[]), dict(transfers=[{}] * 33),
               dict(transfers=[{"caller": 1, "amount": x} for x in (0, -1)])]
        for value in (True, "16", 2**128, 0.5):
            bad.append(dict(transfers=[dict(caller=33, amount=value)]))
        for entry in bad:
            with self.subTest(entry=entry), self.assertRaises(Rejected):
                payment.history(dict(payment.DEFAULT, **entry))
        with self.assertRaises(Rejected):
            decode(b'{"spender":33,"spender":0}')

    def test_rebuilds_compare_semantic_fields(self):
        original = dict(runner_sha256="1"*64, oracle_sha256="2"*64, calls=[dict(steps=1)], claims=[])
        rebuilt = dict(original, runner_sha256="3"*64)
        payment.replay_matches(rebuilt, original)
        for bad in (dict(rebuilt, claims=["arbitrary"]), dict(rebuilt, oracle_sha256=""),
                    dict(rebuilt, calls=[dict(steps=True)])):
            with self.assertRaises(Rejected):
                payment.replay_matches(bad, original)

    def test_wrong_abi(self):
        types = [payment.ADDRESS, payment.U128, payment.U128]
        valid = [dict(type="constructor", name="constructor", inputs=[dict(type=x) for x in types]),
                 dict(type="function", name="transfer_from", inputs=[dict(type=payment.U128)]),
                 dict(type="function", name="balances", inputs=[],
                      outputs=[dict(type="(" + ", ".join([payment.U128]*3) + ")")])]
        payment.check_abi(valid)
        changed = deepcopy(valid)
        changed[1]["inputs"][0]["type"] = "core::felt252"
        for bad in (changed, valid[1:], valid + valid[:1]):
            with self.assertRaises(Rejected):
                payment.check_abi(bad)

    def test_unsupported_subject_never_inherits_another_proof(self):
        reference = decode(payment.RECORD.read_bytes())["variants"]["reference"]
        subject = payment.proof_subject(reference)
        for changed in subject:
            other = dict(subject, **{changed: "0"*64})
            rows = payment.prove_pairs(None, None, None, None, [None], [other])
            self.assertEqual(rows, [dict(other, status="unsupported_artifact", theorems=[])])

    def test_proof_pair_count(self):
        with self.assertRaises(ValueError):
            payment.prove_pairs(None, None, None, None, [], [{}])


if __name__ == "__main__":
    unittest.main()
