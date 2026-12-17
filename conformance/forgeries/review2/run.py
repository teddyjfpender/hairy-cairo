"""Review 2 counterexamples (adversarial review of main 8e1dd38, branch review/m1x).

Every section below is a *failing* check at 8e1dd38: it prints what it found and the runner
exits 1 while any counterexample still stands. It is not wired into `make check` (that gate must
stay green); run it by hand:

    make rs hs lean
    python3 -I conformance/forgeries/review2/run.py              # every section
    python3 -I conformance/forgeries/review2/run.py --write      # regenerate recipes/ first
    O1_RUN=<o1-run> python3 -I conformance/forgeries/review2/run.py   # also section F

Sections (README.md has the findings they support):

A  claimed forgeries (recipes/, replayed by `hc-conform forgeries`, with D-EXEC): the oracle
   certificate is made to claim every statement the merged registry certifies (the
   `checker/test/claim_registry.py` claims), then one parameter that `ImplCtx` takes from the
   artifact is forged: the withdraw_gas amount, the redeposit_gas amount, the alloc_local slot.
B  the 64 unclaimed-accepted sierra-casm recipes replayed against registry-claimed certificates:
   which of the 18 execution-confirmed miscompiles become claimed and rejected.
C  the entry table: a `complete` certificate of a program with calls and no `entry_pc` is
   accepted, so the hypothesis `(f, some e) ∈ p.funcs.zip cert.entries` of `CheckSound` is
   unsatisfiable for it.
D  the differential gate: a Rust compiler that declines every program passes `hc-conform
   differential` (exit 0).
E  hc-opt over the corpus: programs whose optimised Sierra upstream's Sierra->CASM rejects.
F  (needs O1_RUN) gas exhaustion: inputs and gas budgets where the o1 arm panics out of gas and
   upstream's build succeeds.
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


def oracle_cert(tools, case: str, scratch: Path) -> dict:
    out = scratch / f"{case}.oracle.json"
    subprocess.run([tools.hc_oracle, "cert", str(CORPUS / case / "program.sierra.json"), "-o", str(out)], check=True)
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


def section_a(tools, scratch: Path) -> int:
    out = conform_recipes(tools, scratch)
    accepted = re.findall(r"ACCEPTED FORGERY \(([^,]+), expected ([^)]+)\): (\S+)", out)
    stale = re.findall(r"STALE .*", out)
    print("A  claimed forgeries (hc-conform forgeries over review2/recipes):")
    for path in sorted(RECIPES.rglob("*.json")):
        r = json.loads(path.read_text())
        hit = any(Path(a[2]).resolve() == path.resolve() for a in accepted)
        ex = r.get("execution", {})
        print(f"   {'ACCEPTED' if hit else 'rejected'}  {path.relative_to(HERE)}  "
              f"(D-EXEC: {ex.get('verdict')}/{ex.get('how')})")
    for s in stale:
        print("   " + s)
    return len(accepted) + len(stale)


# --------------------------------------------------------------------------------------------
# B: the unclaimed-accepted recipes against registry-claimed certificates


def ptr_set(doc, pointer: str, frm, to) -> None:
    parts = [p.replace("~1", "/").replace("~0", "~") for p in pointer.split("/")[1:]]
    for p in parts[:-1]:
        doc = doc[int(p)] if isinstance(doc, list) else doc[p]
    last = int(parts[-1]) if isinstance(doc, list) else parts[-1]
    assert doc[last] == frm, pointer
    doc[last] = to


def section_b(tools, scratch: Path) -> int:
    cr = claim_registry()
    rows = []
    for path in sorted((REPO / "conformance/forgeries/sierra-casm").rglob("*.json")):
        r = json.loads(path.read_text())
        if r["claimed"] or r.get("execution", {}).get("verdict") != "changed":
            continue
        case = r["case"]
        sierra = json.loads((CORPUS / case / "program.sierra.json").read_text())
        casm = json.loads((CORPUS / case / "program.casm.json").read_text())
        cert, _ = cr.claim(oracle_cert(tools, case, scratch), sierra, casm)
        ok = True
        for e in r["edits"]:
            if e["op"] == "set-word":
                casm["bytecode"][e["pc"]] = e["to"]
            elif e["op"] == "set-hint":
                next(p for p in casm["instructions"] if p["pc"] == e["pc"])["hints"][e["index"]] = e["to"]
            elif e["op"] == "set-cert":
                ptr_set(cert, e["pointer"], e["from"], e["to"])
            else:
                ok = False
        stmt = int(re.search(r"statement (\d+)", r["description"]).group(1))
        if not ok:
            rows.append((path.stem, cert["statements"][stmt]["impl"], "not replayed (edit kind)"))
            continue
        d = scratch / "B" / path.stem
        d.mkdir(parents=True, exist_ok=True)
        (d / "cert.json").write_text(canonical(cert))
        (d / "casm.json").write_text(json.dumps(casm))
        p = subprocess.run([tools.hc_check, "sierra-casm", str(CORPUS / case / "program.sierra.json"),
                            str(d / "casm.json"), str(d / "cert.json")], capture_output=True, text=True)
        rows.append((path.stem, cert["statements"][stmt]["impl"], "ACCEPTED" if p.returncode == 0 else "rejected"))
    print("B  execution-confirmed unclaimed forgeries, replayed on registry-claimed certificates:")
    for name, impl, verdict in rows:
        print(f"   {verdict:24} {name}  (edited statement now: {impl})")
    still = sum(v == "ACCEPTED" for _, _, v in rows)
    print(f"   {still} of {len(rows)} still accepted (M1-status §5 says each becomes claimed and rejected)")
    return still


# --------------------------------------------------------------------------------------------
# C: the entry table and CheckSound


def section_c(tools, scratch: Path) -> int:
    case = REPO / "conformance/forgeries/review/call-ap-change-complete"
    cert = json.loads((case / "cert.json").read_text())
    sierra = json.loads((case / "program.sierra.json").read_text())
    gens = claim_registry().generic_of_statements(sierra)
    p = subprocess.run([tools.hc_check, "sierra-casm", str(case / "program.sierra.json"),
                        str(case / "program.casm.json"), str(case / "cert.json")], capture_output=True, text=True)
    entries = [f.get("entry_pc") for f in cert["functions"]]
    calls = gens.count("function_call")
    vacuous = p.returncode == 0 and cert["scope"] == "complete" and calls > 0 and all(e is None for e in entries)
    print("C  entry table:")
    print(f"   review/call-ap-change-complete: scope={cert['scope']}, {calls} function_call statements, "
          f"entry_pc={entries}, hc-check exit {p.returncode}: {(p.stdout + p.stderr).strip()[-120:]}")
    if vacuous:
        print("   CheckSound's hypothesis (f, some e) ∈ p.funcs.zip cert.entries is unsatisfiable for this "
              "accepted complete certificate: the stated theorem constrains none of its runs")
    return int(vacuous)


# --------------------------------------------------------------------------------------------
# D: the differential gate has no coverage floor


def section_d(tools, scratch: Path) -> int:
    stub = scratch / "rust-declines-everything.sh"
    stub.write_text("#!/bin/bash\necho 'unsupported libfunc felt252_const (simulated regression)' >&2\nexit 3\n")
    stub.chmod(0o755)
    p = subprocess.run([tools.hc_conform, "differential", "--corpus", str(CORPUS), "--rust", str(stub),
                        "--haskell", tools.hc_hs, "--checker", tools.hc_check, "--scratch", str(scratch / "D")],
                       capture_output=True, text=True)
    rust = [line.strip() for line in p.stdout.splitlines() if line.strip().startswith(("casm (rust", "certificate (rust"))]
    print("D  differential with a Rust compiler that declines all 49 programs:")
    for line in rust:
        print("   " + line)
    print(f"   hc-conform differential exit {p.returncode} (a regression from 8/49 to 0/49 passes the gate)")
    return int(p.returncode == 0)


# --------------------------------------------------------------------------------------------
# E: hc-opt output that upstream's Sierra->CASM rejects


def section_e(tools, scratch: Path) -> int:
    bad = []
    rewritten = 0
    for case in sorted(p.name for p in CORPUS.iterdir() if (p / "program.sierra.json").exists()):
        out, cert = scratch / "E" / f"{case}.sierra.json", scratch / "E" / f"{case}.cert.json"
        out.parent.mkdir(parents=True, exist_ok=True)
        p = subprocess.run([tools.hc_opt, str(CORPUS / case / "program.sierra.json"), "-o", str(out), "--cert", str(cert),
                            "--loop", "stores", "--range", "on", "--allow-metered"], capture_output=True, text=True)
        if p.returncode:
            continue
        if json.loads(cert.read_text())["obligations"]:
            rewritten += 1
        q = subprocess.run([tools.hc_oracle, "casm", str(out), "-o", str(scratch / "E" / f"{case}.casm.json")],
                           capture_output=True, text=True)
        if q.returncode:
            bad.append((case, (q.stderr.strip().splitlines() or [""])[0][:110]))
    print(f"E  hc-opt --loop stores --range on --allow-metered over the corpus: {rewritten} programs rewritten, "
          f"{len(bad)} whose output upstream's Sierra->CASM rejects:")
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
            return ("error", [])
        r = json.loads(p.stdout.strip().splitlines()[-1])
        return (r["status"], r["values"])

    def consumed(path, n):
        p = subprocess.run([o1_run, "run", str(path), "--arg", str(n), "--available-gas", str(10 ** 9)],
                           capture_output=True, text=True, check=True)
        return int(json.loads(p.stdout.strip().splitlines()[-1])["gas_consumed"])

    built = {}
    for name in ("felt_loop", "fib", "recurrence", "u128_checked", "div12289", "pedersen_chain", "poseidon_chain"):
        src = d / f"{name}.gas.sierra.json"
        opt = d / f"{name}.gas.o1.sierra.json"
        cert = d / f"{name}.o1.cert.json"
        subprocess.run([o1_run, "sierra", str(REPO / "bench/o1/workloads" / f"{name}.cairo"), "--corelib", corelib,
                        "--gas", "-o", str(src)], check=True, capture_output=True)
        subprocess.run([tools.hc_opt, str(src), "-o", str(opt), "--cert", str(cert),
                        "--range", "on", "--loop", "stores", "--allow-metered"], check=True, capture_output=True)
        built[name] = (src, opt, json.loads(cert.read_text())["gas_relation"])

    found = 0
    print("F  metered arm, o1 (`--loop stores`, the scoreboard mode) against upstream, small budgets:")
    for name, n, gas in (("fib", 3, 9600), ("div12289", 2, 18500), ("felt_loop", 0, 4600)):
        src, opt, _ = built[name]
        up, o1 = run(src, n, gas), run(opt, n, gas)
        diverge = up != o1
        found += diverge
        print(f"   {name} n={n} available_gas={gas}: upstream {up[0]} {up[1]}, o1 {o1[0]} {o1[1]}"
              f"{'  <-- differs' if diverge else ''}")
    # The certificate's gas relation: o1 charges at most upstream plus k store_temps (100 gas each,
    # one step) per loop entry. Each n below enters the loop once.
    print("   gas-bounded-excess claims (excess = o1 gas_consumed - upstream gas_consumed, ample gas):")
    for name, (src, opt, rel) in built.items():
        k = rel.get("excess_store_temps_per_loop_entry")
        worst = max((consumed(opt, n) - consumed(src, n), n) for n in (0, 1, 2))
        bad = k is not None and worst[0] > 100 * k
        found += bad
        print(f"   {name}: claimed {rel['relation']} k={k} (<= {100 * k if k is not None else '-'}), "
              f"measured worst excess {worst[0]} at n={worst[1]}{'  <-- claim false' if bad else ''}")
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
