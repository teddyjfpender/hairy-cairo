"""Review counterexamples for `hc-check sierra-casm` (M1 adversarial review, branch review/m1).

Each case directory holds a genuine triple (program.sierra.json and program.casm.json from
cairo-lang 2.22.0 via `hc-oracle`, cert.json from `hc-oracle cert` or a checker fixture) and this
script derives `forged.casm.json` + `forged.cert.json`: CASM that does NOT implement the Sierra
(or is otherwise outside what the certificate claims), with a certificate that says it does.

Every forged pair here was ACCEPTED by hc-check at main 272443a; each is now a regression test
(`make test-lean`): the genuine pair must be accepted, and the forged pair rejected by the
obligation in `EXPECT`.

    python3 -I conformance/forgeries/review/forge.py            # write forged.* for every case
    python3 -I conformance/forgeries/review/forge.py --check checker/.lake/build/bin/hc-check

`--check` exits 1 if any genuine pair is rejected, or any forged pair is accepted or rejected for
another reason than the expected obligation.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FP = "fp"
AP = "ap"
NOTE = "review counterexample (not upstream)"


def cell(reg: str, off: int) -> dict:
    return {"deref": {"off": off, "reg": reg}}


def load(case: str) -> tuple[dict, dict]:
    d = HERE / case
    return json.loads((d / "cert.json").read_text()), json.loads((d / "program.casm.json").read_text())


def save(case: str, cert: dict, casm: dict) -> None:
    d = HERE / case
    casm["producer"] = NOTE
    (d / "forged.cert.json").write_text(json.dumps(cert, indent=1, sort_keys=True) + "\n")
    (d / "forged.casm.json").write_text(json.dumps(casm, indent=1) + "\n")


def retext(casm: dict, pc: int, text: str) -> None:
    for ins in casm["instructions"]:
        if ins["pc"] == pc:
            ins["text"] = text


def rebase_ref(x, reg: str, old: int, new: int):
    """Rewrites every cell `[reg + old]` (deref or binop operand) to `[reg + new]`."""
    if isinstance(x, list):
        return [rebase_ref(v, reg, old, new) for v in x]
    if isinstance(x, dict):
        if x == {"off": old, "reg": reg}:
            return {"off": new, "reg": reg}
        return {k: rebase_ref(v, reg, old, new) for k, v in x.items()}
    return x


def entry_unknown_size() -> None:
    """OBL-GLUE-ENTRY. `twice(a: felt252, p: EcPoint)`: real layout a=[fp-5], p=[fp-4,fp-3].
    EcPoint has no claimable size, so the checker accepts a=[fp-3], p=[] (still contiguous).
    The CASM then adds p.y to itself instead of a. Complete scope."""
    cert, casm = load("entry-unknown-size")
    cert["functions"][0]["params"] = [[cell(FP, -3)], []]
    for i in range(4):
        cert["statements"][i] = rebase_ref(cert["statements"][i], FP, -5, -3)
    # pc 0: `[ap + 0] = [fp + -5] + [fp + -5], ap++` -> op0 and op1 offsets -5 -> -3 (+2 each).
    casm["bytecode"][0] = str(int(casm["bytecode"][0]) + 2 * 2**16 + 2 * 2**32)
    retext(casm, 0, "[ap + 0] = [fp + -3] + [fp + -3], ap++")
    save("entry-unknown-size", cert, casm)


def call_results_split() -> None:
    """OBL-GLUE-STACK at function_call. `bump(ref a, ref p: EcPoint) -> felt252` returns
    (felt252, EcPoint, felt252) = [ap-4], [ap-3, ap-2], [ap-1]. The checker accepts the split
    [ap-2], [], [ap-1], so the caller's `a + r` reads p.y. Partial scope (ec ops are uncertified),
    but every edited statement is certified."""
    cert, casm = load("call-results-split")
    s = cert["statements"]
    assert s[18]["impl"] == "function_call"
    s[18]["branches"][0]["refs_out"] = [[cell(AP, -2)], [], [cell(AP, -1)]]
    for i in (20, 21, 22):
        s[i] = rebase_ref(s[i], AP, -4, -2)
    # pc 31: `[ap + 0] = [ap + -6] + [ap + -3], ap++` -> op0 offset -6 -> -4.
    casm["bytecode"][31] = str(int(casm["bytecode"][31]) + 2 * 2**16)
    retext(casm, 31, "[ap + 0] = [ap + -4] + [ap + -3], ap++")
    save("call-results-split", cert, casm)


def call_ap_change_complete() -> None:
    """OBL-GLUE-AP (the known 37) turned into a miscompile under a COMPLETE certificate.
    `x = foo(3); y = bar(4); x + y`: x is [ap-5] after bar. Claim bar moves ap by 4 (really 3),
    so x "is" [ap-6] (foo's saved return pc), and the CASM adds that instead."""
    cert, casm = load("call-ap-change-complete")
    s = cert["statements"]
    assert s[13]["impl"] == "function_call" and s[13]["branches"][0]["ap_change"] == 3
    s[13]["branches"][0]["ap_change"] = 4
    s[14] = rebase_ref(s[14], AP, -5, -6)
    # pc 12: `[ap + 0] = [ap + -5] + [ap + -1], ap++` -> op0 offset -5 -> -6.
    casm["bytecode"][12] = str(int(casm["bytecode"][12]) - 2**16)
    retext(casm, 12, "[ap + 0] = [ap + -6] + [ap + -1], ap++")
    save("call-ap-change-complete", cert, casm)


def hint_kind() -> None:
    """OBL-GLUE-HINT checks hint *positions* only. Replace u128_overflowing_add's TestLessThan at
    pc 1 with a Starknet SystemCall and add another SystemCall at pc 0 (cited): accepted."""
    cert, casm = load("hint-kind")
    syscall = "Starknet(SystemCall { system: Deref(CellRef { register: FP, offset: -5 }) })"
    for ins in casm["instructions"]:
        if ins["pc"] in (0, 1):
            ins["hints"] = [syscall]
    lemma = "HairyCairoSpec.Refine.u128OverflowingAddImpl_sound"
    cert["statements"][1]["hints"].insert(0, {"constrained_by": {"lemma": lemma}, "pc": 0})
    save("hint-kind", cert, casm)


def code_prefix() -> None:
    """A `complete` certificate need not start at pc 0: prepend `[ap + 0] = 57005, ap++; ret`
    and shift every pc. Upstream's layout (and any runner using it) puts `main` at pc 0."""
    cert, casm = load("code-prefix")
    imm_ap_pp, ret = "5189976364521848832", "2345108766317314046"  # words from corpus felt_arith
    prefix = [imm_ap_pp, "57005", ret]
    k = len(prefix)
    casm["bytecode"] = prefix + casm["bytecode"]
    for ins in casm["instructions"]:
        ins["pc"] += k
    casm["instructions"] = [
        {"pc": 0, "size": 2, "text": "[ap + 0] = 57005, ap++", "hints": []},
        {"pc": 2, "size": 1, "text": "ret", "hints": []},
    ] + casm["instructions"]
    cert["code_size"] += k
    for f in cert["functions"]:
        if f.get("entry_pc") is not None:
            f["entry_pc"] += k
    for st in cert["statements"]:
        st["pc"] += k
        for h in st["hints"]:
            h["pc"] += k
    save("code-prefix", cert, casm)


CASES = {
    "entry-unknown-size": entry_unknown_size,
    "call-results-split": call_results_split,
    "call-ap-change-complete": call_ap_change_complete,
    "hint-kind": hint_kind,
    "code-prefix": code_prefix,
}


# The obligation whose check must reject each forged pair (the first words of hc-check's reason).
EXPECT = {
    "entry-unknown-size": "OBL-GLUE-ENTRY",
    "call-results-split": "OBL-GLUE-STACK",
    "call-ap-change-complete": "OBL-GLUE-AP",
    "hint-kind": "OBL-GLUE-HINT",
    "code-prefix": "OBL-GLUE-INSTANCE",
}


def check(hc_check: str) -> int:
    failures = 0
    for case in CASES:
        d = HERE / case
        for kind, casm, cert in (("genuine", "program.casm.json", "cert.json"),
                                 ("forged", "forged.casm.json", "forged.cert.json")):
            r = subprocess.run([hc_check, "sierra-casm", str(d / "program.sierra.json"),
                                str(d / casm), str(d / cert)], capture_output=True, text=True)
            reason = r.stderr.partition("rejected: ")[2].strip()
            if kind == "genuine":
                ok = r.returncode == 0
                verdict = "accepted" if ok else f"REJECTED ({reason})"
            else:
                ok = r.returncode == 1 and reason.startswith(EXPECT[case] + ":")
                verdict = (f"rejected ({reason[:100]})" if r.returncode == 1
                           else f"ACCEPTED ({r.stdout.strip()})")
                if r.returncode == 1 and not ok:
                    verdict += f" -- expected {EXPECT[case]}"
            failures += not ok
            print(f"{'ok ' if ok else 'BAD'} {case:24} {kind:8} {verdict}")
    print(f"review forgeries: {len(CASES)} cases, {failures} failure(s)")
    return 1 if failures else 0


def main(argv: list[str]) -> int:
    for f in CASES.values():
        f()
    if len(argv) == 2 and argv[0] == "--check":
        return check(argv[1])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
