"""Prove derived-fragment probes through the installed checker and run every refusal control.

Each probe in conformance/probes/derived is compiled on Cairo 2.22.0 by the
reference oracle and, when --hs and --rust are given, by the native route.
`hc-check source-check-metered` must select the generic `Kind.derived` policy,
prove every declaration for all field inputs and certify every direct call.
The receipt is reconstructed independently of the checker's output.

Controls, on each route:
  * a changed literal or a flipped comparison is a different program (OBL-SRC-TRANSLATION);
  * an extra declaration has no Sierra function at its position (OBL-SRC-TRANSLATION);
  * a `use` line is outside the reader (OBL-SRC-SCOPE);
  * a whitespace edit is accepted by the checker, but its receipt binds the
    changed digest, so a gate expecting the original bytes rejects it. This
    replaces the closed-kind "source plus newline" control for derived units;
  * another release, changed metadata or costs, changed CASM boundaries,
    a gas-reading artifact and an uncertified statement are refused;
  * the closed felt_arith file still selects its closed proof, and
    felt_arith plus a newline is still OBL-SRC-SCOPE (closed-kind precedence).

Integer-core units (conformance/probes/derived-int and the corpus files
i128_ops and sint_ops) run the same controls with their own edits: a changed literal, a
flipped comparison, a method outside the table, a width mismatch, another
consistent width, an unsigned width and a missing trait import. Their range
obligations are counted here from the Sierra text, independently of the checker.
tools/check_int_semantics.lean compares the integer-core meaning with the
compiled Sierra of these units and of conformance/probes/int-core.

This is a test driver. It registers nothing and does not change corpus rows.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROBES = ROOT / "conformance/probes/derived"
INT_PROBES = ROOT / "conformance/probes/derived-int"
SEMANTIC_PROBES = ROOT / "conformance/probes/int-core"
CORE, INT_CORE = "derived-core/v1", "derived-int/v1"
TRANSLATION, SCOPE = "OBL-SRC-TRANSLATION:", "OBL-SRC-SCOPE:"
EXTRA = ("fn extra(z: felt252) -> felt252 { z }\n", TRANSLATION)
# Edits of each unit: (kind, old text, new text, diagnostic). Every old text must occur.
FELT_EDITS = (("literal", "+ 17", "+ 18", TRANSLATION), ("comparison", "if t == 0", "if t != 0", TRANSLATION))
INT_EDITS = {
    "int_compose.cairo": (
        ("literal", "5150", "5151", TRANSLATION),
        ("literal in the caller", "small(-128, 127)", "small(-127, 127)", TRANSLATION),
        ("comparison", "if x < y", "if y < x", TRANSLATION),
        ("comparison operator", "if a == b", "if a != b", TRANSLATION),
        ("method outside the table", "a.overflowing_add(b)", "a.wrapping_add(b)", SCOPE),
        ("exchanged methods", "a.overflowing_add(b)", "a.overflowing_sub(b)", TRANSLATION),
        ("width mismatch", "y: i8", "y: i16", SCOPE),
        ("width mismatch of the product", "w: i64", "w: i128", SCOPE),
        ("another consistent width", "x: i8, y: i8", "x: i16, y: i16", TRANSLATION),
        ("unsigned width", "Option<i128>", "Option<u128>", TRANSLATION),
        ("literal outside its type", ", 255)", ", 256)", SCOPE),
        ("missing import", "use core::num::traits::{WideMul, ", "use core::num::traits::{", SCOPE)),
    "int_sums.cairo": (
        ("literal", "total += -7", "total += -8", TRANSLATION),
        ("literal in the caller", "last(-32768)", "last(-32767)", TRANSLATION),
        ("another width", "Option<i64>", "Option<i32>", TRANSLATION),
        ("another repeated width", "second: Option<i32>", "second: Option<i16>", TRANSLATION),
        ("initial sum", "let mut r: felt252 = 0;", "let mut r: felt252 = 1;", TRANSLATION),
        ("exchanged updates", "if let Some(v) = a", "if let Some(v) = c", TRANSLATION),
        ("immutable sum", "let mut r", "let r", SCOPE),
        ("branches update different locals", "else { total += 31; }", "else { last += 31; }", SCOPE),
        ("one-sided update", " else { sum += 6; }", "", SCOPE)),
    "int_paths.cairo": (
        ("literal", "{ 11 } else", "{ 12 } else", TRANSLATION),
        ("negative literal", "{ -2 }", "{ 2 }", TRANSLATION),
        ("literal operand", "let step: i128 = 5", "let step: i128 = 6", TRANSLATION),
        ("comparison", "if a < b { 1 }", "if b < a { 1 }", TRANSLATION),
        ("comparison operator", "if t <= a", "if t < a", TRANSLATION),
        ("exchanged branches", "if over { step } else { s }", "if over { s } else { step }", TRANSLATION),
        ("inner branch", "if under { 5 } else { t.into() }", "if over { 5 } else { t.into() }", TRANSLATION),
        ("exchanged operands", "a.overflowing_sub(b)", "b.overflowing_sub(a)", TRANSLATION),
        ("another operand", "k.into() + a.into()", "k.into() + k.into()", TRANSLATION),
        ("another width", "second: Option<i64>", "second: Option<i32>", TRANSLATION),
        ("another parameter", "= y.try_into()", "= x.try_into()", TRANSLATION),
        ("missing range check", "if a <= b { 11 } else { 0 }", "11", TRANSLATION),
        ("unsigned width", "fn less(a: i32, b: i32)", "fn less(a: u32, b: u32)", TRANSLATION),
        ("width mismatch", "p: i16", "p: i32", SCOPE)),
    "sint_ops": (
        ("literal", "r += 1000", "r += 1001", TRANSLATION),
        ("literal in the caller", "conv(127)", "conv(128)", TRANSLATION),
        ("comparison", "if a < b", "if b < a", TRANSLATION),
        ("comparison operator", "if a == b", "if a != b", TRANSLATION),
        ("method outside the table", "a.overflowing_add(b)", "a.wrapping_add(b)", SCOPE),
        ("width mismatch", "b: i16", "b: i32", SCOPE),
        ("another width", "Option<i64>", "Option<i128>", TRANSLATION),
        ("unsigned width", "Option<i8>", "Option<u8>", TRANSLATION),
        ("exchanged updates", "if let Some(v) = a", "if let Some(v) = b", TRANSLATION),
        ("immutable sum", "let mut r", "let r", SCOPE),
        ("missing import", "OverflowingSub, WideMul}", "OverflowingSub}", SCOPE)),
    "i128_ops": (
        ("literal", "None => 77", "None => 78", TRANSLATION),
        ("literal in the caller", "cmp(5, 5)", "cmp(5, 6)", TRANSLATION),
        ("comparison", "if a < b", "if b < a", TRANSLATION),
        ("comparison operator", "if a <= b", "if a < b", TRANSLATION),
        ("method outside the table", "a.overflowing_add(b)", "a.wrapping_add(b)", SCOPE),
        ("width mismatch", "b: i128", "b: i64", SCOPE),
        ("another width", "Option<i128>", "Option<i64>", TRANSLATION)),
}
CURRENT = ROOT / "build/targets/2.22.0/corpus"
VERSION = "2.22.0"


def ensure(test, message):
    if not test:
        raise ValueError(message)


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def run(*command, env=None):
    proc = subprocess.run([str(c) for c in command], capture_output=True, text=True, timeout=300, env=env)
    ensure(proc.returncode in (0, 1, 2) and "panicked at" not in proc.stderr,
           f"failed {command}: exit {proc.returncode}\n{proc.stderr[:700]}")
    return proc


def build(*command, env=None):
    proc = run(*command, env=env)
    ensure(proc.returncode == 0, f"failed {command}: {proc.stderr[:700]}")
    return proc.stdout


def reference(oracle, source, work):
    work.mkdir()
    files = {"sierra": work / "s.json", "casm": work / "c.json", "certificate": work / "t.json",
             "meta": work / "m.json", "costs": work / "k.json"}
    build(oracle, "compile", source, "-o", files["sierra"])
    build(oracle, "casm", files["sierra"], "-o", files["casm"])
    for kind, key, extra in (("cert", "certificate", ["--claims", "registry"]), ("gas-meta", "meta", []),
                             ("gas-costs", "costs", [])):
        build(oracle, kind, files["sierra"], *extra, "-o", files[key])
    return files


def artifacts(oracle, sierra, casm, work):
    """Oracle certificate, metadata and costs for pinned corpus Sierra."""
    work.mkdir()
    files = {"sierra": sierra, "casm": casm, "certificate": work / "t.json", "meta": work / "m.json",
             "costs": work / "k.json"}
    for kind, key, extra in (("cert", "certificate", ["--claims", "registry"]), ("gas-meta", "meta", []),
                             ("gas-costs", "costs", [])):
        build(oracle, kind, sierra, *extra, "-o", files[key])
    return files


def native(oracle, hs, rust, checker, source, work):
    work.mkdir()
    env = {k: v for k, v in os.environ.items() if k not in {"HC_CORELIB", "HC_SCARB_METADATA"}}
    env.update(HC_HS=str(Path(hs).resolve()), HC_CHECK=str(Path(checker).resolve()),
               HC_ORACLE=str(work / "absent"))
    files = {"sierra": work / "s.json", "casm": work / "c.json", "certificate": work / "t.json",
             "meta": work / "m.json", "costs": work / "k.json", "lir": work / "lir.json",
             "lir_certificate": work / "lir-cert.json"}
    raw = [rust, "compile-cairo", source, "--frontend", "native", "--target-cairo", VERSION]
    price = work / "price.json"
    build(*raw, "-o", price, env=env)
    build(oracle, "gas-costs", price, "-o", files["costs"])
    build(*raw, "-o", files["sierra"], "--casm", files["casm"], "--cert-v1", files["certificate"],
          "--gas-meta", files["meta"], "--costs", files["costs"], "--receipt", work / "receipt.json",
          "--require-complete", "--require-typed", "--reject-external", "--require-lir",
          "--lir", files["lir"], "--lir-cert", files["lir_certificate"],
          "--lir-receipt", work / "lir-receipt.json", env=env)
    ensure(price.read_bytes() == files["sierra"].read_bytes(), "detached native pricing input")
    return files


def command(checker, files, source, profile=VERSION, placed=None):
    placed = "lir" in files if placed is None else placed
    lir = ["--lir", files["lir"], files["lir_certificate"]] if placed else []
    return [checker, "source-check-metered", profile, source, files["sierra"], files["casm"],
            files["certificate"], *lir, "--meta", files["meta"], "--costs", files["costs"], "--json"]


def direct_calls(program):
    """Independent [call statement, callee entry] pairs from the Sierra JSON."""
    declared = {d["id"]["id"]: d["long_id"] for d in program["libfunc_declarations"]}
    entries = {f["id"]["id"]: f["entry_point"] for f in program["funcs"]}
    pairs = []
    for index, st in enumerate(program["statements"]):
        inv = st.get("Invocation")
        if inv is None:
            continue
        d = declared[inv["libfunc_id"]["id"]]
        if d["generic_id"] == "function_call":
            pairs.append([index, entries[d["generic_args"][0]["UserFunc"]["id"]]])
    return pairs


def range_sites(program):
    """Statements whose libfunc the signed laws justify, counted from the Sierra JSON."""
    declared = {d["id"]["id"]: d["long_id"]["generic_id"] for d in program["libfunc_declarations"]}
    names = {f"i{n}_{op}" for n in (8, 16, 32, 64, 128)
             for op in ("diff", "overflowing_add_impl", "overflowing_sub_impl", "try_from_felt252")}
    return sum(declared[st["Invocation"]["libfunc_id"]["id"]] in names
               for st in program["statements"] if "Invocation" in st)


def expected(files, source, model=CORE):
    native_route = "lir" in files
    program = json.loads(Path(files["sierra"]).read_bytes())
    backend = {"format": "hc-check/sierra-casm/v1", "mode": "metered", "scope": "complete", "kernel": True,
               "proof_scopes": {"range_check": range_sites(program)} if model == INT_CORE else {}}
    for key in ("sierra", "casm", "certificate", "meta", "costs"):
        backend[key + "_sha256"] = digest(files[key])
    receipt = {"format": "hc-check/source-metered/v2", "scope": "exact-source-all-entries",
               "program": "derived", "source_model": model, "source_sha256": digest(source),
               "upstream": "cairo-lang-" + VERSION, "functions": len(program["funcs"]),
               "statements": len(program["statements"]), "route": "lir-sierra" if native_route else "sierra",
               "sierra": "total-unique-on-admissible-inputs", "universal_scope": "Automatic.Run",
               "execution": "all-source-inputs-through-ret", "metering": "empty-gas-ledger",
               "theorem": "HairyCairoChecker.Source.Invocations.sound", "backend": backend,
               "direct_calls": direct_calls(program), "every_invocation": True,
               "compatibility": "not-assessed", "producer_provenance": "not-attested", "production": False}
    if native_route:
        receipt.update(lir_sha256=digest(files["lir"]), lir_certificate_sha256=digest(files["lir_certificate"]),
                       composition="HairyCairoChecker.Source.Metered.lowered")
    return receipt


def accepted(checker, files, source):
    proc = run(*command(checker, files, source))
    ensure(proc.returncode == 0, f"{source}: derived proof failed: {proc.stderr[:500]}")
    return json.loads(proc.stdout)


def same(a, b):
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def probe(checker, oracle, felt_arith, gas_balance, files, source, work, model=CORE, edits=FELT_EDITS):
    """Accept the probe on one route and run every refusal control there."""
    receipt = accepted(checker, files, source)
    ensure(same(receipt, expected(files, source, model)), f"{source}: derived receipt mismatch {receipt}")
    ensure(receipt["direct_calls"], f"{source}: probe must exercise nested calls")
    refused = 0

    def refuse(args, diagnostic):
        nonlocal refused
        proc = run(*args)
        ensure(proc.returncode == 1 and not proc.stdout and proc.stderr.startswith("rejected: " + diagnostic),
               f"expected {diagnostic}, got {proc.returncode} {proc.stderr[:300]}")
        refused += 1

    text = source.read_text()
    changed = work / "changed.cairo"

    def variant(new, diagnostic):
        ensure(new != text, "control did not change the source")
        changed.write_text(new)
        refuse(command(checker, files, changed), diagnostic)

    for _, old, new, diagnostic in edits:
        variant(text.replace(old, new, 1), diagnostic)
    variant("use core::felt252;\n" + text, SCOPE)
    # A `use` line must come first, so the extra declaration goes last there.
    variant(text + EXTRA[0] if model == INT_CORE else EXTRA[0] + text, EXTRA[1])
    # Whitespace keeps the meaning. The checker accepts it, but the receipt
    # binds the changed bytes, so the original digest no longer matches.
    changed.write_text(text + "\n")
    spaced = accepted(checker, files, changed)
    ensure(spaced["source_sha256"] == digest(changed) != digest(source)
           and not same(spaced, expected(files, source, model)) and same(spaced, expected(files, changed, model)),
           "whitespace control: digest binding")
    refused += 1
    refuse(command(checker, files, source, profile="2.21.0"), "OBL-SRC-PROFILE:")
    tampered = work / "tampered.json"
    for key in ("meta", "costs"):
        data = json.loads(Path(files[key]).read_bytes())
        data["sierra_sha256"] = "0" * 64
        tampered.write_text(json.dumps(data))
        refuse(command(checker, {**files, key: tampered}, source), "OBL-SRC-META:")
    code = json.loads(Path(files["casm"]).read_bytes())
    code["instructions"][0]["size"] += 1
    tampered.write_text(json.dumps(code))
    refuse(command(checker, dict(files, casm=tampered), source), "OBL-AUTO-CASM: instruction boundaries differ")
    cert = json.loads(Path(files["certificate"]).read_bytes())
    calls = [i for i, s in enumerate(cert["statements"]) if s["impl"] != "function_call"]
    cert["statements"][calls[0]]["impl"] = "uncertified"
    tampered.write_text(json.dumps(cert))
    refuse(command(checker, dict(files, certificate=tampered), source), "OBL-SRC-TRANSLATION:")
    if "lir" in files:
        refuse(command(checker, files, source, placed=False), "OBL-SRC-PROFILE:")
        tampered.write_bytes(Path(files["lir"]).read_bytes() + b"\n")
        refuse(command(checker, dict(files, lir=tampered), source), "LIR: artifact digest mismatch")
    else:
        # A gas-reading artifact never matches the empty derived ledger.
        refuse(command(checker, gas_balance, source), "OBL-SRC-META:")
        # Closed-kind precedence: the exact closed file keeps its closed proof.
        closed = CURRENT / "felt_arith/program.cairo"
        kept = accepted(checker, felt_arith, closed)
        ensure(kept["program"] == "felt_arith" and "source_model" not in kept, "closed kind shadowed")
        changed.write_bytes(closed.read_bytes() + b"\n")
        refuse(command(checker, felt_arith, changed), "OBL-SRC-SCOPE:")
    return {"receipt_sha256": sha256(json.dumps(receipt, sort_keys=True).encode()).hexdigest(),
            "functions": receipt["functions"], "direct_calls": len(receipt["direct_calls"]),
            "replays": 1 + 1 + (0 if "lir" in files else 1), "refused": refused}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--hs", type=Path, help="native front end; with --rust, also prove the native route")
    parser.add_argument("--rust", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    ensure((args.hs is None) == (args.rust is None), "--hs and --rust go together")
    ensure(CURRENT.is_dir(), f"materialize the 2.22.0 corpus at {CURRENT} first")
    probes = [(path, path.stem, CORE, FELT_EDITS) for path in sorted(PROBES.glob("*.cairo"))]
    ensure(probes, "no derived probes")
    integers = {path.name: path for path in sorted(INT_PROBES.glob("*.cairo"))}
    integers |= {case: CURRENT / case / "program.cairo" for case in ("i128_ops", "sint_ops")}
    ensure(integers.keys() == INT_EDITS.keys(), "integer probes without exact controls")
    probes += [(path, name.removesuffix(".cairo"), INT_CORE, INT_EDITS[name]) for name, path in integers.items()]
    report = {"format": "hc-test/source-derived/v1", "upstream": "cairo-lang-" + VERSION, "production": False,
              "probes": {}}
    with tempfile.TemporaryDirectory(prefix="hc-derived-") as folder:
        scratch = Path(folder)
        felt_arith = artifacts(args.oracle, CURRENT / "felt_arith/program.sierra.json",
                               CURRENT / "felt_arith/program.casm.json", scratch / "felt_arith")
        gas_balance = artifacts(args.oracle, CURRENT / "gas_balance/program.sierra.json",
                                CURRENT / "gas_balance/program.casm.json", scratch / "gas_balance")
        semantics = []
        for source, name, model, edits in probes:
            work = scratch / name
            work.mkdir()
            routes = {"reference": reference(args.oracle, source, work / "reference")}
            if args.hs is not None:
                routes["native"] = native(args.oracle, args.hs, args.rust, args.checker, source, work / "native")
            rows = {}
            for route, files in routes.items():
                rows[route] = probe(args.checker, args.oracle, felt_arith, gas_balance, files, source,
                                    work / route, model, edits)
            if model == INT_CORE:
                semantics += [x for files in routes.values() for x in (source, files["sierra"])]
            report["probes"][name + ".cairo"] = {"source_sha256": digest(source), "routes": rows}
            print(f"{VERSION}: proved derived probe {name} on {', '.join(rows)}: "
                  + "; ".join(f"{r} {v['functions']} functions, {v['direct_calls']} calls, "
                              f"{v['refused']} refusals" for r, v in rows.items()), flush=True)
        for source in sorted(SEMANTIC_PROBES.glob("*.cairo")):
            compiled = scratch / (source.stem + "-reference.json")
            build(args.oracle, "compile", source, "-o", compiled)
            semantics += [source, compiled]
            if args.hs is not None:
                semantics += [source, native(args.oracle, args.hs, args.rust, args.checker, source,
                                             scratch / (source.stem + "-native"))["sierra"]]
        proc = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true", "--run",
                               str(ROOT / "tools/check_int_semantics.lean"), *map(str, semantics)],
                              cwd=ROOT / "checker", capture_output=True, text=True, timeout=600)
        ensure(proc.returncode == 0 and proc.stdout.startswith("integer core: "),
               f"integer-core semantics: {proc.stdout[-300:]} {proc.stderr[:500]}")
        report["integer_core"] = proc.stdout.strip()
        print(proc.stdout.strip(), flush=True)
    text = json.dumps(report, indent=1, sort_keys=True)
    if args.report:
        args.report.write_text(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
