"""Review 2 counterexamples (adversarial review of main 8e1dd38), kept as regression tests.

Each section reproduced a finding at 8e1dd38 (34 counterexamples standing, README.md). After
the fixes every section checks the fixed behaviour and counts what still stands; the runner
exits 1 if anything does. `make conform` runs sections A-E; section F needs the O1 runner:

    make rs hs lean
    python3 -I conformance/forgeries/review2/run.py --only ABCDE
    O1_RUN=<o1-run> python3 -I conformance/forgeries/review2/run.py      # every section
    python3 -I conformance/forgeries/review2/run.py --write              # regenerate recipes/ first

A  (findings 1, 3) claimed forgeries of a gas amount or a local's slot (recipes/): rejected by
   `hc-conform forgeries` (no metadata: the gas libfuncs are not certifiable) and by `hc-check
   --meta <upstream gas metadata>` for the expected reason; the same claims on the genuine
   programs are accepted with the metadata (positive control).
B  (finding 4) replay unclaimed VM-error cases with both the historical claims and the
   current oracle registry. Pin the exact sets of known gaps. A current registry claim
   or complete certificate must never allow a changed statement through.
C  (finding 5) a `complete` certificate with calls and no `entry_pc` is rejected (OBL-GLUE-ENTRY);
   the same certificate with its entry table is accepted.
D  (finding 6) a Rust compiler that declines every program fails `hc-conform differential
   --expect conformance/expected-support.json`.
E  (finding 7) `hc-opt --lower-with hc-oracle` over the corpus: every output it reports is
   lowered by upstream; every other program is refused with nothing written.
F  (findings 8, 9; needs O1_RUN) the o1 certificates' gas relations against measurement at small
   n: `gas-monotone` (peel) must hold at upstream's smallest sufficient budget; entry stores must
   not claim a bound (`gas-excess`), since they need more gas than upstream there.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
CORPUS = REPO / "conformance" / "corpus"
RECIPES = HERE / "recipes"
FORMAT = "hc-forgery/sierra-casm/v1"


def hs_bin(target: str) -> str:
    env = dict(os.environ)
    if Path("/Library/Developer/CommandLineTools/usr/bin/ld").exists():
        env["DEVELOPER_DIR"] = "/Library/Developer/CommandLineTools"
    out = subprocess.run(["cabal", "list-bin", "--offline", target], cwd=REPO / "hs",
                         capture_output=True, text=True, env=env, check=True)
    return out.stdout.strip()


def claim_registry():
    spec = importlib.util.spec_from_file_location("claim_registry", REPO / "checker/test/claim_registry.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def canonical(cert: dict) -> str:
    return json.dumps(cert, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"


def digests(sierra: str, casm: dict, cert: dict) -> dict:
    return {"sierra": sha(sierra), "casm": sha(json.dumps(casm, indent=2, ensure_ascii=False) + "\n"),
            "cert": sha(canonical(cert))}


def oracle_cert(tools, case: str, scratch: Path, claims: str = "baseline") -> dict:
    out = scratch / f"{case}.{claims}.oracle.json"
    subprocess.run([tools.hc_oracle, "cert", "--claims", claims, str(CORPUS / case / "program.sierra.json"),
                    "-o", str(out)], check=True)
    return json.loads(out.read_text())


# --------------------------------------------------------------------------------------------
# A: claimed forgeries as hc-conform recipes


class Forge:
    """A genuine triple (pinned Sierra and CASM, oracle certificate) and the edits that forge it."""

    def __init__(self, tools, case: str, scratch: Path):
        self.case = case
        self.sierra = (CORPUS / case / "program.sierra.json").read_text()
        self.casm = json.loads((CORPUS / case / "program.casm.json").read_text())
        self.base_cert = oracle_cert(tools, case, scratch)
        self.cert = copy.deepcopy(self.base_cert)
        self.base = digests(self.sierra, self.casm, self.cert)
        self.edits: list[dict] = []
        claimed, _ = claim_registry().claim(copy.deepcopy(self.base_cert), json.loads(self.sierra), self.casm)
        for i, (old, new) in enumerate(zip(self.base_cert["statements"], claimed["statements"])):
            if old != new:
                self.set_stmt(i, new)

    def set_stmt(self, i: int, new: dict) -> None:
        old = self.cert["statements"][i]
        self.edits.append({"op": "set-cert", "pointer": f"/statements/{i}", "from": copy.deepcopy(old),
                           "to": copy.deepcopy(new)})
        self.cert["statements"][i] = copy.deepcopy(new)

    def stmt(self, i: int) -> dict:
        return copy.deepcopy(self.cert["statements"][i])

    def set_word(self, pc: int, to: int) -> None:
        frm = self.casm["bytecode"][pc]
        self.edits.append({"op": "set-word", "pc": pc, "from": frm, "to": str(to)})
        self.casm["bytecode"][pc] = str(to)
        for p in reversed(self.casm["instructions"]):
            if p["pc"] <= pc < p["pc"] + p["size"]:
                if not p["text"].startswith("(forged)"):
                    p["text"] = f"(forged) was: {p['text']}"
                break

    def set_hint(self, pc: int, index: int, to: str) -> None:
        ins = next(p for p in self.casm["instructions"] if p["pc"] == pc)
        self.edits.append({"op": "set-hint", "pc": pc, "index": index, "from": ins["hints"][index], "to": to})
        ins["hints"][index] = to

    def recipe(self, cls: str, reject: str, operator: str, description: str) -> dict:
        return {"format": FORMAT, "class": cls, "reject": reject, "operator": operator, "case": self.case,
                "claimed": True, "description": description, "edits": self.edits, "base_sha256": self.base,
                "forged_sha256": digests(self.sierra, self.casm, self.cert)}


def withdraw_gas(tools, scratch, k: int, operator: str, note: str) -> dict:
    # loop_sum statement 40 (withdraw_gas, constant cost 1840) at pc 49: the hint and the two words
    # that carry k (`[ap] = [gas] + (2**128 - k)` at pc 51, `[gas] = [ap] + k` at pc 56), all three
    # changed consistently, so the registry's builder for the forged k reproduces the bytes.
    f = Forge(tools, "loop_sum", scratch)
    assert f.cert["statements"][40]["impl"] == "withdraw_gas"
    hint = next(p for p in f.casm["instructions"] if p["pc"] == 49)["hints"][0]
    f.set_hint(49, 0, hint.replace("value: 1840 }", f"value: {k} }}"))
    f.set_word(52, 2 ** 128 - k)
    f.set_word(57, k)
    return f.recipe("F-GAS", "OBL-LF-COST", operator,
                    f"statement 40 (withdraw_gas, claimed): the charge 1840 (upstream's gas solver) "
                    f"becomes {k} in the hint and both immediates; {note}")


def redeposit_mint(tools, scratch) -> dict:
    # loop_sum statement 81 (redeposit_gas, claimed, no code): its amount 2540 lives only in the
    # certificate's output reference `[ap - 2] + 2540` and in the store_temp at pc 111 that
    # materialises it. Both say 2540 + 10**9.
    f = Forge(tools, "loop_sum", scratch)
    k = 2540 + 10 ** 9
    st = f.stmt(81)
    assert st["impl"] == "redeposit_gas"
    st["branches"][0]["refs_out"][0][0]["binop"]["b"]["imm"] = str(k)
    f.set_stmt(81, st)
    f.set_word(112, k)
    return f.recipe("F-GAS", "OBL-GLUE-GAS", "forge-redeposit-amount",
                    f"statement 81 (redeposit_gas, claimed): refunds {k} instead of 2540 (gas minted); "
                    "the certificate's output reference and the store_temp immediate at pc 112 agree")


def rebase_fp(x, old: int, new: int):
    if isinstance(x, list):
        return [rebase_fp(v, old, new) for v in x]
    if isinstance(x, dict):
        if x == {"off": old, "reg": "fp"}:
            return {"off": new, "reg": "fp"}
        return {k: rebase_fp(v, old, new) for k, v in x.items()}
    return x


def local_slot(tools, scratch, slot: int) -> dict:
    # generics_traits main: alloc_local (statement 0) at [fp + 0], finalize_locals (statement 1)
    # reserves 1 cell (`ap += 1`). The certificate moves the local to [fp + slot], outside the
    # reserved frame, and every word and hint that reads or writes the local follows it:
    # pc 35 dst, pc 40 hint, pc 42 and pc 48 op0. finalize_locals still reserves 1 cell.
    f = Forge(tools, "generics_traits", scratch)
    assert [f.cert["statements"][i]["impl"] for i in (0, 1, 28)] == ["alloc_local", "finalize_locals", "store_local"]
    for i, st in enumerate(f.cert["statements"]):
        new = rebase_fp(st, 0, slot)
        if new != st:
            f.set_stmt(i, new)
    b = f.casm["bytecode"]
    f.set_word(35, int(b[35]) + slot)
    f.set_word(42, int(b[42]) + slot * 2 ** 16)
    f.set_word(48, int(b[48]) + slot * 2 ** 16)
    hint = next(p for p in f.casm["instructions"] if p["pc"] == 40)["hints"][0]
    f.set_hint(40, 0, hint.replace("register: FP, offset: 0 }", f"register: FP, offset: {slot} }}"))
    return f.recipe("F-FRAME", "OBL-GLUE-FRAME", "local-outside-frame",
                    f"statements 0/28 (alloc_local/store_local, claimed): the local moves from [fp + 0] to "
                    f"[fp + {slot}] while finalize_locals still reserves 1 cell, so it aliases a stack cell")


def write_recipes(tools, scratch: Path) -> None:
    recipes = {
        "f-gas/loop_sum.withdraw-gas-undercharge.json":
            withdraw_gas(tools, scratch, 1, "forge-withdraw-amount", "each loop iteration is charged 1"),
        "f-gas/loop_sum.withdraw-gas-overcharge.json":
            withdraw_gas(tools, scratch, 2 ** 100, "forge-withdraw-amount", "the first withdrawal fails (out of gas)"),
        "f-gas/loop_sum.redeposit-gas-mint.json": redeposit_mint(tools, scratch),
        "f-frame/generics_traits.local-slot-1.json": local_slot(tools, scratch, 1),
    }
    for name, r in recipes.items():
        path = RECIPES / name
        path.parent.mkdir(parents=True, exist_ok=True)
        old = json.loads(path.read_text()) if path.exists() else {}
        if "execution" in old:
            r["execution"] = old["execution"]
        path.write_text(json.dumps(r, indent=2) + "\n")
    # Record D-EXEC verdicts: replay once and copy what hc-conform reports as stale.
    out = conform_recipes(tools, scratch)
    for m in re.finditer(r"STALE (\S+): execution is Execution \{ verdict: \"(\w[\w-]*)\", how: \"([\w-]+)\" \}", out):
        path = Path(m.group(1))
        r = json.loads(path.read_text())
        r["execution"] = {"verdict": m.group(2), "how": m.group(3)}
        path.write_text(json.dumps(r, indent=2) + "\n")


def conform_recipes(tools, scratch: Path) -> str:
    p = subprocess.run([tools.hc_conform, "forgeries", "--checker", tools.hc_check, "--scratch", str(scratch / "A"),
                        "--recipes", str(RECIPES), "--corpus", str(CORPUS)], capture_output=True, text=True)
    return p.stdout + p.stderr


def gas_meta(tools, case: str, scratch: Path) -> Path:
    out = scratch / f"{case}.gas-meta.json"
    if not out.exists():
        subprocess.run([tools.hc_oracle, "gas-meta", str(CORPUS / case / "program.sierra.json"), "-o", str(out)],
                       check=True)
    return out


def replay(tools, recipe: dict, scratch: Path, name: str, claim: bool = False, *, registry_cert=None):
    """Applies a recipe's edits to the corpus triple (with the oracle certificate, registry-claimed
    if `claim`); returns the hc-check verdict with upstream's gas metadata, or None if an edit kind
    cannot be replayed here."""
    case = recipe["case"]
    sierra = json.loads((CORPUS / case / "program.sierra.json").read_text())
    casm = json.loads((CORPUS / case / "program.casm.json").read_text())
    cert = registry_cert if registry_cert is not None else oracle_cert(tools, case, scratch)
    if claim:
        cert, _ = claim_registry().claim(cert, sierra, casm)
    for e in recipe["edits"]:
        if e["op"] == "set-word":
            casm["bytecode"][e["pc"]] = e["to"]
        elif e["op"] == "set-hint":
            next(p for p in casm["instructions"] if p["pc"] == e["pc"])["hints"][e["index"]] = e["to"]
        elif e["op"] == "set-cert":
            ptr_set(cert, e["pointer"], e["from"], e["to"])
        else:
            return None
    d = scratch / "replay" / name
    d.mkdir(parents=True, exist_ok=True)
    (d / "cert.json").write_text(canonical(cert))
    (d / "casm.json").write_text(json.dumps(casm))
    p = subprocess.run([tools.hc_check, "sierra-casm", str(CORPUS / case / "program.sierra.json"),
                        str(d / "casm.json"), str(d / "cert.json"), "--meta", str(gas_meta(tools, case, scratch))],
                       capture_output=True, text=True)
    return p.returncode, (p.stdout + p.stderr).strip()


# What each recipe must be rejected for, with upstream's metadata.
A_EXPECT = {
    "loop_sum.withdraw-gas-undercharge": "statement 40",
    "loop_sum.withdraw-gas-overcharge": "statement 40",
    "loop_sum.redeposit-gas-mint": "statement 81",
    "generics_traits.local-slot-1": "OBL-GLUE-FRAME",
}


def section_a(tools, scratch: Path) -> int:
    out = conform_recipes(tools, scratch)
    accepted = re.findall(r"ACCEPTED FORGERY \(([^,]+), expected ([^)]+)\): (\S+)", out)
    stale = re.findall(r"STALE .*", out)
    standing = len(accepted) + len(stale)
    print("A  claimed forgeries: hc-conform forgeries (no metadata), then hc-check --meta (upstream's):")
    for path in sorted(RECIPES.rglob("*.json")):
        r = json.loads(path.read_text())
        hit = any(Path(a[2]).resolve() == path.resolve() for a in accepted)
        ex = r.get("execution", {})
        code, why = replay(tools, r, scratch, path.stem)
        want = A_EXPECT[path.stem]
        ok = code == 1 and want in why
        standing += not ok
        print(f"   {'ACCEPTED' if hit else 'rejected'} / {'ok ' if ok else 'BAD'} with --meta: "
              f"{path.relative_to(HERE)} (D-EXEC: {ex.get('verdict')}/{ex.get('how')})")
        print(f"      {why.split('rejected: ')[-1][:150]}")
    for s in stale:
        print("   " + s)
    # Positive control: the registry claims on the genuine programs stay certifiable with metadata.
    for case in sorted({json.loads(p.read_text())["case"] for p in RECIPES.rglob("*.json")}):
        code, why = replay(tools, {"case": case, "edits": []}, scratch, f"{case}.genuine", claim=True)
        standing += code != 0
        print(f"   {'ok ' if code == 0 else 'BAD'} genuine {case}, registry-claimed, --meta: {why.split(': ', 1)[-1][:120]}")
    return standing


# --------------------------------------------------------------------------------------------
# B: the unclaimed-accepted recipes against registry-claimed certificates


def ptr_set(doc, pointer: str, frm, to) -> None:
    parts = [p.replace("~1", "/").replace("~0", "~") for p in pointer.split("/")[1:]]
    for p in parts[:-1]:
        doc = doc[int(p)] if isinstance(doc, list) else doc[p]
    last = int(parts[-1]) if isinstance(doc, list) else parts[-1]
    assert doc[last] == frm, pointer
    doc[last] = to


# Known gaps with the historical Python claim table. Review 2 pinned 16,
# `panic_path.swap-hint-kind` (`array_new`) and both `u16_math` ones (`u16_safe_divmod`) are
# rejected since those libfuncs were certified.
B_DOCUMENTED = {
    "bitwise_u256.perturb-gas-constant", "pedersen_hash.perturb-gas-constant", "bitwise_u256.swap-hint-kind",
    "conversions.swap-hint-kind", "ec_ops.drop-hint-assert", "hash_mix.swap-hint-kind",
    "i128_math.drop-hint-assert", "i128_math.swap-hint-kind", "i8_math.swap-hint-kind",
    "poseidon_hash.swap-hint-kind", "sha256_words.swap-hint-kind", "shifts_pow2.drop-hint-assert",
    "shifts_pow2.swap-hint-kind",
    # The Starknet-pattern corpus programs (r4/prod) add 8 of the same kinds, all in forms the
    # registry does not certify: `withdraw_gas` reading the builtin cost table (5 constants and one
    # hint), `u128s_from_felt252` and `felt252_dict_squash`.
    "account_multisig.perturb-gas-constant", "erc20_allowance.perturb-gas-constant",
    "merkle_claim.perturb-gas-constant", "u256_checked_math.perturb-gas-constant",
    "tx_nonce_hash.perturb-gas-constant", "tx_nonce_hash.swap-hint-kind",
    "tx_nonce_hash.drop-hint-assert", "serde_roundtrip.swap-hint-kind",
    # Breadth added these partial, uncertified sites. Every one must remain outside
    # current registry claims for an acceptance to be counted as a known gap.
    "bounded_guarantees.swap-hint-kind", "i128_ops.drop-hint-assert", "i128_ops.swap-hint-kind",
    "sint_ops.swap-hint-kind", "sn_addresses.drop-hint-assert", "sn_addresses.retarget-jump",
    "sn_addresses.swap-hint-kind", "sn_calls.swap-hint-kind", "sn_cheatcode.swap-hint-kind",
    "sn_events.swap-hint-kind", "sn_exec_info.swap-hint-kind", "sn_storage.drop-hint-assert",
    "sn_storage.swap-hint-kind", "uint_narrow.drop-hint-assert", "uint_narrow.swap-hint-kind",
}
# The current producer claims both downcasts missed by the historical Python table.
B_CURRENT = B_DOCUMENTED - {"conversions.swap-hint-kind", "sha256_words.swap-hint-kind"}
FALSE_CLAIM = "becomes claimed, and must then be rejected, once the producers"


def section_b(tools, scratch: Path) -> int:
    rows = []
    current = set()
    standing = 0
    for path in sorted((REPO / "conformance/forgeries/sierra-casm").rglob("*.json")):
        r = json.loads(path.read_text())
        if r["claimed"] or r.get("execution", {}).get("how") != "vm-error":
            continue
        verdict = replay(tools, r, scratch, path.stem, claim=True)
        rows.append((path.stem, "not replayed (edit kind)" if verdict is None
                     else "ACCEPTED" if verdict[0] == 0 else "rejected"))
        if verdict is None:
            continue
        cert = oracle_cert(tools, r["case"], scratch, "registry")
        code, why = replay(tools, r, scratch, path.stem + ".registry", registry_cert=cert)
        if code not in (0, 1) or verdict[0] not in (0, 1):
            raise RuntimeError(f"checker error on {path.stem}: {why}")
        if code == 0:
            current.add(path.stem)
            match = re.match(r"statement (\d+) ", r["description"])
            if (cert["scope"] != "partial" or not match
                    or cert["statements"][int(match[1])]["impl"] != "uncertified"):
                print(f"   BAD: {path.stem} accepted outside an uncertified statement of a partial certificate")
                standing += 1
    print("B  unclaimed VM-error cases with the historical Python claim table:")
    for name, verdict in rows:
        print(f"   {verdict:24} {name}")
    still = {n for n, v in rows if v == "ACCEPTED"}
    if still != B_DOCUMENTED:
        standing += len(still ^ B_DOCUMENTED)
        print(f"   BAD: differs from the documented set: {sorted(still ^ B_DOCUMENTED)}")
    if current != B_CURRENT:
        standing += len(current ^ B_CURRENT)
        print(f"   BAD: current registry differs from the documented set: {sorted(current ^ B_CURRENT)}")
    m1 = (REPO / "docs/milestones/M1-status.md").read_text()
    if FALSE_CLAIM in m1:
        standing += 1
        print("   BAD: M1-status.md still says each becomes claimed and rejected once producers claim")
    print(f"   {len(still)} of {len(rows)} still accepted, as documented: {still == B_DOCUMENTED}")
    print(f"   Current registry: {len(current)} accepted, as documented: {current == B_CURRENT}")
    return standing


# --------------------------------------------------------------------------------------------
# C: the entry table and CheckSound


def section_c(tools, scratch: Path) -> int:
    case = REPO / "conformance/forgeries/review/call-ap-change-complete"
    cert = json.loads((case / "cert.json").read_text())
    sierra = json.loads((case / "program.sierra.json").read_text())
    calls = claim_registry().generic_of_statements(sierra).count("function_call")
    stripped = copy.deepcopy(cert)
    for f in stripped["functions"]:
        f.pop("entry_pc", None)
    (scratch / "C").mkdir(exist_ok=True)
    (scratch / "C" / "cert.json").write_text(canonical(stripped))

    def check(path):
        p = subprocess.run([tools.hc_check, "sierra-casm", str(case / "program.sierra.json"),
                            str(case / "program.casm.json"), str(path)], capture_output=True, text=True)
        return p.returncode, (p.stdout + p.stderr).strip()

    with_table, without = check(case / "cert.json"), check(scratch / "C" / "cert.json")
    print("C  entry table of review/call-ap-change-complete "
          f"(scope={cert['scope']}, {calls} function_call statements):")
    print(f"   with entry_pc {[f.get('entry_pc') for f in cert['functions']]}: exit {with_table[0]}")
    print(f"   without entry_pc: exit {without[0]}: {without[1].split('rejected: ')[-1][:120]}")
    ok = with_table[0] == 0 and without[0] == 1 and "OBL-GLUE-ENTRY" in without[1]
    return int(not ok)


# --------------------------------------------------------------------------------------------
# D: the differential gate has no coverage floor


def section_d(tools, scratch: Path) -> int:
    stub = scratch / "rust-declines-everything.sh"
    stub.write_text("#!/bin/bash\necho 'unsupported libfunc felt252_const (simulated regression)' >&2\nexit 3\n")
    stub.chmod(0o755)
    p = subprocess.run([tools.hc_conform, "differential", "--corpus", str(CORPUS), "--rust", str(stub),
                        "--haskell", tools.hc_hs, "--checker", tools.hc_check, "--scratch", str(scratch / "D"),
                        "--expect", str(REPO / "conformance/expected-support.json")],
                       capture_output=True, text=True)
    rust = [line.strip() for line in p.stdout.splitlines()
            if line.strip().startswith(("casm (rust", "certificate (rust", "coverage floor"))]
    floor = p.stderr.count("FAIL coverage (rust)")
    print("D  differential --expect with a Rust compiler that declines every program:")
    for line in rust:
        print("   " + line)
    print(f"   hc-conform differential exit {p.returncode}, {floor} coverage-floor failures for rust")
    return int(p.returncode == 0 or floor == 0)


# --------------------------------------------------------------------------------------------
# E: hc-opt output that upstream's Sierra->CASM rejects


def section_e(tools, scratch: Path) -> int:
    bad, refused, rewritten = [], [], 0
    for case in sorted(p.name for p in CORPUS.iterdir() if (p / "program.sierra.json").exists()):
        out, cert = scratch / "E" / f"{case}.sierra.json", scratch / "E" / f"{case}.cert.json"
        out.parent.mkdir(parents=True, exist_ok=True)
        p = subprocess.run([tools.hc_opt, str(CORPUS / case / "program.sierra.json"), "-o", str(out), "--cert", str(cert),
                            "--loop", "stores", "--range", "on", "--allow-metered", "--lower-with", tools.hc_oracle],
                           capture_output=True, text=True)
        if p.returncode == 3:
            if "upstream's Sierra->CASM rejects" in p.stderr:
                refused.append(case)
            if cert.exists() or ("upstream" in p.stderr and out.exists()):
                bad.append((case, "refused but wrote output"))
            continue
        if p.returncode:
            bad.append((case, f"hc-opt exit {p.returncode}: {p.stderr.strip()[:100]}"))
            continue
        if json.loads(cert.read_text())["obligations"]:
            rewritten += 1
        q = subprocess.run([tools.hc_oracle, "casm", str(out), "-o", str(scratch / "E" / f"{case}.casm.json")],
                           capture_output=True, text=True)
        if q.returncode:
            bad.append((case, "reported, but upstream rejects: " + (q.stderr.strip().splitlines() or [""])[0][:90]))
    print(f"E  hc-opt --loop stores --range on --allow-metered --lower-with hc-oracle over the corpus: "
          f"{rewritten} rewritten and lowered, {len(refused)} refused because upstream rejects the rewrite "
          f"({', '.join(refused)}), {len(bad)} bad:")
    for case, why in bad:
        print(f"   {case}: {why}")
    return len(bad)


# --------------------------------------------------------------------------------------------
# F: gas exhaustion (needs the O1 runner)


def section_f(tools, scratch: Path) -> int:
    o1_run = os.environ.get("O1_RUN")
    if not o1_run:
        print("F  skipped (set O1_RUN to bench/o1/runner's o1-run)")
        return 0
    corelib = os.environ.get("UPSTREAM_CORELIB", str(Path.home() / ".cache/hairy-cairo/cairo-2.19.6/corelib/src"))
    d = scratch / "F"
    d.mkdir(parents=True, exist_ok=True)

    def run(path, n, gas):
        p = subprocess.run([o1_run, "run", str(path), "--arg", str(n), "--available-gas", str(gas)],
                           capture_output=True, text=True)
        if p.returncode:
            return ("error", [], None)
        r = json.loads(p.stdout.strip().splitlines()[-1])
        return (r["status"], r["values"], int(r["gas_consumed"]))

    def min_budget(path, n):
        """The smallest budget with which the run returns what it returns with ample gas."""
        want = run(path, n, 10 ** 9)[:2]
        lo, hi = 0, 10 ** 7
        while lo < hi:
            mid = (lo + hi) // 2
            if run(path, n, mid)[:2] == want:
                hi = mid
            else:
                lo = mid + 1
        return lo

    found = 0
    print("F  metered o1 arms against upstream at small n (smallest sufficient budget, gas consumed):")
    for name in ("felt_loop", "fib", "recurrence", "u128_checked", "div12289", "pedersen_chain", "poseidon_chain"):
        src = d / f"{name}.gas.sierra.json"
        subprocess.run([o1_run, "sierra", str(REPO / "bench/o1/workloads" / f"{name}.cairo"), "--corelib", corelib,
                        "--gas", "-o", str(src)], check=True, capture_output=True)
        arms = {}
        for label, loop in (("o1", "stores"), ("o1_peel", "peel")):
            opt, cert = d / f"{name}.gas.{label}.sierra.json", d / f"{name}.{label}.cert.json"
            subprocess.run([tools.hc_opt, str(src), "-o", str(opt), "--cert", str(cert), "--range", "on",
                            "--loop", loop, "--allow-metered", "--lower-with", tools.hc_oracle],
                           check=True, capture_output=True)
            arms[label] = (opt, json.loads(cert.read_text())["gas_relation"])
        for n in (0, 1, 2, 3):
            budget = min_budget(src, n)
            up = run(src, n, budget)
            line = f"   {name} n={n}: upstream needs {budget}, consumes {up[2]}"
            for label, (opt, rel) in arms.items():
                at = run(opt, n, budget)
                ample = run(opt, n, 10 ** 9)
                fits = at[:2] == up[:2]
                excess = ample[2] - up[2]
                k = rel.get("excess_store_temps_per_loop_entry")
                if rel["relation"] == "gas-monotone":
                    bad = not fits or excess > 0
                elif rel["relation"] == "gas-bounded-excess":
                    bad = k is None or excess > 100 * k
                elif rel["relation"] == "gas-excess":
                    bad = "bound" not in rel or not rel["bound"].startswith("none")
                else:
                    bad = True
                found += bad
                line += (f"; {label} ({rel['relation']}) excess {excess:+d}, "
                         f"{'fits' if fits else 'OUT OF GAS'} at upstream's budget{'  <-- claim false' if bad else ''}")
            print(line)
    return found


class Tools:
    def __init__(self):
        rs = REPO / "rs/target/release"
        self.hc_check = str(REPO / "checker/.lake/build/bin/hc-check")
        self.hc_oracle = str(rs / "hc-oracle")
        self.hc_conform = str(rs / "hc-conform")
        self.hc_hs = hs_bin("hc-hs")
        self.hc_opt = hs_bin("hc-opt:exe:hc-opt")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true", help="regenerate recipes/ (and their D-EXEC verdicts)")
    ap.add_argument("--only", default="ABCDEF")
    args = ap.parse_args()
    tools = Tools()
    with tempfile.TemporaryDirectory(prefix="review2-") as tmp:
        scratch = Path(tmp)
        if args.write:
            write_recipes(tools, scratch)
        standing = 0
        for s, fn in zip("ABCDEF", (section_a, section_b, section_c, section_d, section_e, section_f)):
            if s in args.only:
                standing += fn(tools, scratch)
                print()
    print(f"review2: {standing} counterexample(s) standing")
    return 1 if standing else 0


if __name__ == "__main__":
    sys.exit(main())
