"""Each changed executable definition must break its named Lean proof."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_math_mutations import ROOT, ERROR, compile_lean, obligation_at  # noqa: E402

HOST = Path("spec/HairyCairoSpec/Host")
TRIALS = {
    HOST / "Token.lean": [
        ("transfer_eq", "s.balance t a - n)) k", "s.balance t a - n + 1)) k"),
        ("transfer_eq", "let z := s.balance t b + n", "let z := s.balance t b + n + 1"),
        ("lower_correct", "if x = unlimited then", "if x = 0 then"),
        ("lower_correct", ".spend t a c n.val", ".spend t c a n.val"),
    ],
    HOST / "Batch.lean": [
        ("batch_rollback", "⟨prior, some f, gas - fee⟩", "⟨s, some f, gas - fee⟩"),
        ("batch_correct", "(cost, lower a)", "(cost + 1, lower a)"),
        ("settlement_paid", "book.debt - n.val", "book.debt + n.val"),
    ],
    HOST / "Cells.lean": [
        ("read_write", "(p + 1) (n / 2^128)", "(p + 1) (n % 2^128)"),
        ("frame", "u = t ∧ q = p", "u ≠ t ∧ q = p"),
        ("run_correct", "(.balance a) (old - n)", "(.balance a) (old + n)"),
        ("run_correct", "allow l s t a c (old - n)", "allow l s t c a (old - n)"),
        ("raw_rollback", "⟨prior, some f, g - fee⟩", "⟨s, some f, g - fee⟩"),
        ("wallet_correct", "compile (account w.address calls)", "compile (account 0 calls)"),
    ],
    HOST / "Footprint.lean": [
        ("separate", "f a.1 a.2 + 1 < f b.1 b.2", "f a.1 a.2 < f b.1 b.2"),
        ("bounded", "f a.1 a.2 + 1 < limit", "f a.1 a.2 < limit"),
        ("covers", "[(t, .allowance a c)]", "[(t, .allowance c a)]"),
        ("valid", "s.mem a.1 (f a.1 a.2 + 1) < 2^128", "s.mem a.1 (f a.1 a.2 + 1) ≤ 2^128"),
        ("sound", "some (execute (layout f ks) s (compile p) s g)",
         "some (execute (layout f ks) s (compile p) s (g + 1))"),
    ],
    HOST / "Supply.lean": [
        ("funded_prefix", "u = t ∧ x = owner", "u = t ∧ x ≠ owner"),
        ("decode_limbs", "let n := lo + hi * 2^128", "let n := hi + lo * 2^128"),
        ("canonical_limbs", "[n % 2^128, n / 2^128]", "[n / 2^128, n % 2^128]"),
    ],
    HOST / "Settlement.lean": [
        ("Wallet.authorized", "decide votes.Nodup", "decide w.signers.Nodup"),
        ("Wallet.replace_sound", "caller == w.address", "caller != w.address"),
    ],
    Path("checker/HairyCairoChecker/Math/Literal.lean"): [
        ("exact_result", "[[MathField.constant n]]", "[[MathField.constant (n + 1)]]"),
        ("checked_rows", "some (0,2^248)", "some (0,2^249)"),
    ],
}


def main():
    for path, tests in TRIALS.items():
        text = (ROOT / path).read_text()
        baseline = compile_lean(path, text)
        if baseline.returncode != 0:
            raise ValueError(f"clean module failed {path} {baseline.stdout[:400]}")
        for goal, before, after in tests:
            if text.count(before) != 1:
                raise ValueError(f"missing mutation anchor {before}")
            altered = text.replace(before, after)
            result = compile_lean(path, altered)
            failures = ERROR.findall(result.stdout)
            invalid = ("unexpected token", "unknown identifier", "unknown constant", "timeout",
                       "maximum recursion depth", "maximum number of heartbeats", "invalid import")
            if (result.returncode != 1 or any(x in result.stdout.lower() for x in invalid)
                    or goal not in [obligation_at(altered, int(line)) for line, _ in failures]):
                raise ValueError(f"wrong failure for {goal} {result.stdout[:450]}")
    print(f"Rejected {sum(map(len, TRIALS.values()))} token, wallet, settlement and literal mutations")


if __name__ == "__main__":
    main()
