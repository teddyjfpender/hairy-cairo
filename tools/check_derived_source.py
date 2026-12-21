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


def expected(files, source):
    native_route = "lir" in files
    program = json.loads(Path(files["sierra"]).read_bytes())
    backend = {"format": "hc-check/sierra-casm/v1", "mode": "metered", "scope": "complete", "kernel": True,
               "proof_scopes": {}}
    for key in ("sierra", "casm", "certificate", "meta", "costs"):
        backend[key + "_sha256"] = digest(files[key])
    receipt = {"format": "hc-check/source-metered/v2", "scope": "exact-source-all-entries",
               "program": "derived", "source_model": "derived-core/v1", "source_sha256": digest(source),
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


def probe(checker, oracle, felt_arith, gas_balance, files, source, work):
    """Accept the probe on one route and run every refusal control there."""
    receipt = accepted(checker, files, source)
    ensure(same(receipt, expected(files, source)), f"{source}: derived receipt mismatch {receipt}")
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

    variant(text.replace("+ 17", "+ 18", 1), "OBL-SRC-TRANSLATION:")
    variant(text.replace("if t == 0", "if t != 0", 1), "OBL-SRC-TRANSLATION:")
    variant("use core::felt252;\n" + text, "OBL-SRC-SCOPE:")
    variant("fn extra(z: felt252) -> felt252 { z }\n" + text, "OBL-SRC-TRANSLATION:")
    # Whitespace keeps the meaning. The checker accepts it, but the receipt
    # binds the changed bytes, so the original digest no longer matches.
    changed.write_text(text + "\n")
    spaced = accepted(checker, files, changed)
    ensure(spaced["source_sha256"] == digest(changed) != digest(source)
           and not same(spaced, expected(files, source)) and same(spaced, expected(files, changed)),
           "whitespace control: digest binding")
    refused += 1
    refuse(command(checker, files, source, profile="2.19.6"), "OBL-SRC-PROFILE:")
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
    probes = sorted(PROBES.glob("*.cairo"))
    ensure(probes, "no derived probes")
    report = {"format": "hc-test/source-derived/v1", "upstream": "cairo-lang-" + VERSION, "production": False,
              "probes": {}}
    with tempfile.TemporaryDirectory(prefix="hc-derived-") as folder:
        scratch = Path(folder)
        felt_arith = artifacts(args.oracle, CURRENT / "felt_arith/program.sierra.json",
                               CURRENT / "felt_arith/program.casm.json", scratch / "felt_arith")
        gas_balance = artifacts(args.oracle, CURRENT / "gas_balance/program.sierra.json",
                                CURRENT / "gas_balance/program.casm.json", scratch / "gas_balance")
        for source in probes:
            work = scratch / source.stem
            work.mkdir()
            routes = {"reference": reference(args.oracle, source, work / "reference")}
            if args.hs is not None:
                routes["native"] = native(args.oracle, args.hs, args.rust, args.checker, source, work / "native")
            rows = {}
            for route, files in routes.items():
                rows[route] = probe(args.checker, args.oracle, felt_arith, gas_balance, files, source,
                                    work / route)
            report["probes"][source.name] = {"source_sha256": digest(source), "routes": rows}
            print(f"{VERSION}: proved derived probe {source.name} on {', '.join(rows)}: "
                  + "; ".join(f"{r} {v['functions']} functions, {v['direct_calls']} calls, "
                              f"{v['refused']} refusals" for r, v in rows.items()), flush=True)
    text = json.dumps(report, indent=1, sort_keys=True)
    if args.report:
        args.report.write_text(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
