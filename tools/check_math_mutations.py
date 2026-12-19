#!/usr/bin/env python3
"""Run the unsigned specification mutation controls without modifying the checkout.

Build HairyCairoChecker.Math.Unsigned before running. An unrelated Lean failure
(e.g. a stale import, a syntax error, or a timeout) cannot kill a mutant.
"""

from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MATH = Path("spec/HairyCairoSpec/Math/Unsigned.lean")
BRIDGE = Path("spec/HairyCairoSpec/Refine/MathUnsigned.lean")
CHECK = Path("checker/HairyCairoChecker/Math/Unsigned.lean")
LOCAL = Path("spec/HairyCairoSpec/Refine/LocalWitness.lean")
PROOFS = LOCAL.parent / "Libfuncs"

# Each row names the obligation whose proof must fail, and the single edit.
MUTATIONS = [
    (MATH, "carry", "decide (m ≤ a + b)", "decide (m < a + b)"),
    (MATH, "add_spec", "(a + b) % m", "(a + b) % (m + 1)"),
    (MATH, "borrow", "decide (a < b)", "decide (a ≤ b)"),
    (MATH, "sub_spec", "(a + m - b) % m", "(a - b) % m"),
    (MATH, "Sum.unique", "r.value < m ∧ a + b", "r.value ≤ m ∧ a + b"),
    (MATH, "divmod_iff", "if b = 0 then none", "if b = 0 then some (0, a)"),
    (MATH, "product_split", "decide (m ≤ a * b)", "decide (m < a * b)"),
    (MATH, "product_split", "(a * b) % m", "(a * b) % (m + 1)"),
    (MATH, "sqrt_iff", "x < (r + 1) *", "x ≤ (r + 1) *"),
    (MATH, "narrow_iff", "if x < m then some x", "if x ≤ m then some x"),
    (MATH, "equalNat_iff", "decide (a ≤ b ∧ b ≤ a)", "decide (a ≤ b ∨ b ≤ a)"),
    (BRIDGE, "add_result", "r.overflow.toNat", "(!r.overflow).toNat"),
    (BRIDGE, "add_result", "[[p + 1],", "[[p + 2],"),
    (BRIDGE, "eq_exact", "if equalNat x.val y.val then 1 else 0", "if equalNat x.val y.val then 0 else 1"),
    (BRIDGE, "mul_exact", "⟨0, [[Felt.ofNat' (x.val * y.val)]]", "⟨0, [[Felt.ofNat' ((x.val * y.val) % 256)]]"),
    (BRIDGE, "split_product_exact", "rangedDivmod (n * n) (n + 1)", "rangedDivmod (n * n) n"),
    (BRIDGE, "split_product_exact", "constantDivmod (n * n) n", "constantDivmod (n * n) (n + 1)"),
    (BRIDGE, "div_exact", "[Felt.ofNat' q], [Felt.ofNat' r]", "[Felt.ofNat' r], [Felt.ofNat' q]"),
    (BRIDGE, "sqrt_exact", "[Felt.ofNat' x.val.sqrt]", "[Felt.ofNat' (x.val.sqrt + 1)]"),
    (BRIDGE, "fromField_exact", "none => ⟨1, [[p + Felt.ofNat' failure]]", "none => ⟨1, [[p + Felt.ofNat' 2]]"),
    (BRIDGE, "downcast_exact", "(fromField n p x 1 1)", "(fromField n p x 1 2)"),
    (CHECK, "resolve_sound", "d.args.isEmpty &&", "true &&"),
    (CHECK, "check_iff", "if rules = version then", "if rules ≠ version then"),
    (CHECK, "resolve_of_mem", '"u128s_from_felt252"', '"u128_from_felt252"'),
    (CHECK, "subtract_step", "if i = 12 then x - y", "if i = 12 then x + y"),
    (LOCAL, "construct", "v ∈ checks, v.val < 2 ^ 128", "v ∈ checks, v.val ≤ 2 ^ 128"),
    (PROOFS / "Uint.lean", "carryConstruct", "construct [x, y, 1, d, 0]", "construct [x, y, 0, d, 0]"),
    (PROOFS / "Uint.lean", "biasRange", "bias (L : Nat) := Felt.ofInt (2^128 - (L : Int))",
     "bias (L : Nat) := Felt.ofInt (2^128 - (L : Int) + 1)"),
    (PROOFS / "Divmod.lean", "divmod_advice", "let d := Felt.ofNat' (y.val - (r.val + 1))",
     "let d := Felt.ofNat' (y.val - r.val)"),
    (PROOFS / "Divmod128.lean", "splitBound", "splitBias : Felt := Felt.ofInt (2^128 - 2^64)",
     "splitBias : Felt := Felt.ofInt (2^128 - 2^64 + 1)"),
    (PROOFS / "Sqrt.lean", "sqrt_constructed", "let n := x.val.sqrt", "let n := x.val.sqrt + 1"),
    (PROOFS / "FromFelt.lean", "uint128sFromFelt_constructed", "construct [x, 0, 1] [x]",
     "construct [x, 0, 0] [x]"),
    (PROOFS / "Interval.lean", "narrowWords_eq", "(base.set 3 len)", "(base.set 3 (len + 1))"),
]

DECL = re.compile(r"^(?:private )?(?:theorem|def|structure|inductive) (\S+)", re.M)
ERROR = re.compile(r"^<stdin>:(\d+):\d+: error(?:\([^)]+\))?: (.*)$", re.M)


def compile_lean(path, text):
    return subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
        cwd=ROOT / path.parts[0], input=text, text=True, timeout=90,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )


def obligation_at(text, line):
    declarations = DECL.findall("\n".join(text.splitlines()[:line]))
    return declarations[-1] if declarations else None


def dependencies(text):
    result = subprocess.run(
        ["lake", "env", "lean", "--deps", "--stdin"], cwd=ROOT / "spec",
        input=text, text=True, stdout=subprocess.PIPE, timeout=30, check=True,
    )
    return result.stdout.splitlines()


def main():
    files = {path: (ROOT / path).read_text() for path in dict.fromkeys(m[0] for m in MUTATIONS)}
    # Lean parses the imports. The empty module has only the default prelude.
    prelude = dependencies("")
    if not prelude or dependencies(files[MATH]) != prelude:
        raise ValueError("unsigned math gained a dependency, review its independence")
    if dependencies("import HairyCairoSpec.Sierra.Libfuncs.Uint\n" + files[MATH]) == prelude:
        raise ValueError("dependency check missed an injected primitive relation")
    for path, text in files.items():
        baseline = compile_lean(path, text)
        if baseline.returncode:
            raise ValueError(f"baseline failure in {path}\n{baseline.stdout[:1400]}")

    for path, obligation, before, after in MUTATIONS:
        source = files[path]
        if source.count(before) != 1:
            raise ValueError(f"expected one anchor for {path} {obligation} {before!r}")
        changed = source.replace(before, after)
        run = compile_lean(path, changed)
        if run.returncode == 0:
            raise ValueError(f"surviving mutation in {path} {before!r} → {after!r}")
        errors = ERROR.findall(run.stdout)
        fatal = ("unexpected token", "unknown identifier", "unknown constant", "timeout",
                 "maximum recursion depth", "maximum number of heartbeats", "invalid import")
        if run.returncode != 1 or not errors or any(
            marker in message.lower() for _, message in errors for marker in fatal
        ):
            raise ValueError(f"invalid mutation trial for {obligation}\n{run.stdout[:1400]}")
        failed = [obligation_at(changed, int(line)) for line, _ in errors]
        if obligation not in failed:
            raise ValueError(f"expected failure of {path} {obligation}, got {failed}\n{run.stdout[:1400]}")
        print(f"  rejected {after!r} in {path.stem}.{obligation}")
    print(f"hc-math/uint/v1 rejected {len(MUTATIONS)} mutations at their named proof obligations.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        detail = " ".join(str(error).split())
        raise SystemExit(f"[OBL-LF-REFINE] tools/check_math_mutations.py: {detail}") from None
