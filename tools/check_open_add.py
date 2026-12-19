#!/usr/bin/env python3
"""Source preservation and finite witness checks for unmetered overflowing addition.

Both compiler profiles expose the overflow branch in a real tuple result.
No expected return, branch selection or PC trace is trusted by the checker.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

PRIME = 2**251 + 17 * 2**192 + 1
RC = 128
WIDTHS = (8, 16, 32, 64, 128)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def files(work):
    return [work / "program.sierra.json", work / "program.casm.json", work / "cert.json"]


def witness(work, bits, x, y, *, wrong_arm=False):
    """Lay out explicit inputs and returns, using only the incoming CASM words."""
    sierra, casm, cert = [f.read_bytes() for f in files(work)]
    p = json.loads(sierra)
    (entry,) = p["funcs"]
    decl = p["libfunc_declarations"]
    invoke = p["statements"][entry["entry_point"]]["Invocation"]
    ids = {d["id"]["id"]: d["long_id"]["generic_id"] for d in decl}
    require(bits in WIDTHS and ids[invoke["libfunc_id"]["id"]] == f"u{bits}_overflowing_add",
            "expected an unsigned overflowing_add entry")
    code = [int(word) for word in json.loads(casm)["bytecode"]]
    require(all(0 <= word < PRIME for word in code), "noncanonical code")
    inputs = [RC, x, y]
    fp = len(code) + len(inputs) + 3
    stop = fp + 6
    require(stop < RC, "program and range-check segment overlap")
    limit = 1 << bits
    require(0 <= x < limit and 0 <= y < limit, "input outside requested domain")
    total = x + y
    carry = int((total >= limit) != wrong_arm)
    if carry:
        # The VM writes the adjusted word even when a forged arm wraps in the field.
        checked = result = (total - limit) % PRIME
        temps = [0, total, result]
    elif bits == 128:
        # The u128 ordinary path leaves one unused cell after the full sum.
        checked = result = total
        temps = [1, total, 0]
    else:
        result = total
        checked = total + 2**128 - limit
        temps = [1, checked, total]
    require((checked >= 2**128) == wrong_arm, "control did not isolate the range bound")
    image = [0, *code, *inputs, stop, stop, *temps, RC + 1, result, carry]
    require(len(image) == stop, "frame layout")
    image += [0] * (RC - stop) + [checked]
    return {
        "format": "hc-execution/open/v1",
        "sierra_sha256": sha256(sierra).hexdigest(),
        "casm_sha256": sha256(casm).hexdigest(),
        "certificate_sha256": sha256(cert).hexdigest(),
        "function_id": entry["id"]["id"],
        "args": [[str(v)] for v in inputs],
        "steps": 7 + carry,  # final RET checked separately
        "memory": list(map(str, image)),
    }


def emit(work, bits):
    limit = 1 << bits
    tests = {
        "zero": witness(work, bits, 0, 0),
        "last": witness(work, bits, limit - 1, 0),
        "carry": witness(work, bits, limit - 1, 1),
        "largest": witness(work, bits, limit - 1, limit - 1),
        "wrong-carry": witness(work, bits, limit - 1, 0, wrong_arm=True),
        "wrong-ordinary": witness(work, bits, limit - 1, 1, wrong_arm=True),
    }
    # The absent cell would read as zero under a naive total-memory default.
    tests["missing-zero"] = dict(tests["carry"], memory=tests["carry"]["memory"][:-1])
    for name, execution in tests.items():
        (work / f"{name}.json").write_text(json.dumps(execution, sort_keys=True,
                                                       separators=(",", ":")) + "\n")
    return tests


def run(*argv, env=None, cwd=None, refuse=None, timeout=90):
    p = subprocess.run(argv, capture_output=True, text=True, timeout=timeout, env=env, cwd=cwd)
    if refuse is None:
        require(p.returncode == 0, f"{argv} failed with {p.stderr or p.stdout}")
    else:
        require(p.returncode == 1 and not p.stdout and refuse in p.stderr, f"{argv} wrong refusal {p.stderr}")
    return p.stdout


def build(args, work, bits, profile, oracle):
    work.mkdir()
    source = work / "input.cairo"
    source.write_text("use core::num::traits::OverflowingAdd;\n"
                      f"fn main(x: u{bits}, y: u{bits}) -> (u{bits}, bool) {{ x.overflowing_add(y) }}\n")
    s, c, cert = files(work)
    env = {k: v for k, v in os.environ.items() if k not in {"HC_CORELIB", "HC_SCARB_METADATA"}}
    if oracle:
        run(oracle, "compile", source, "--no-gas", "-o", s, env=env)
        run(oracle, "casm", s, "--no-gas", "-o", c, env=env)
        run(oracle, "cert", s, "--claims", "registry", "-o", cert, env=env)
    else:
        env.update(HC_HS=str(args.hs), HC_CHECK=str(args.checker), HC_ORACLE=str(work / "absent"))
        run(args.hc, "compile-cairo", source, "--frontend", "native", "--target-cairo", profile,
            "--no-gas", "-o", s, "--casm", c, "--cert-v1", cert, "--require-complete",
            "--require-typed", "--receipt", work / "typed.json", "--require-lir",
            "--lir", work / "lir.json", "--lir-cert", work / "lir-cert.json",
            "--lir-receipt", work / "lir-receipt.json", env=env)
    typed = json.loads(run(args.checker, "sierra-casm-typed", s, c, cert, "--no-gas", "--json"))
    require(typed["upstream"] == "cairo-lang-" + profile and typed["scope"] == "all-functions-typed"
            and typed["functions"] == 1 and typed["production"] is False and typed["backend"]["kernel"]
            and typed["backend"]["scope"] == "complete", f"wrong typed receipt for {work}")
    return typed


def check_source_cli(checker, work, bits, typed, tests):
    """Independently replay the installed all-input checker before testing individual images."""
    profile = typed["upstream"].removeprefix("cairo-lang-")
    native = work.name.startswith("native-")
    source = work / "input.cairo"
    lir = ["--lir", work / "lir.json", work / "lir-cert.json"] if native else []

    def command(raw=source, version=profile, placed=lir):
        return [checker, "source-check-open", version, raw, *files(work), *placed, "--no-gas", "--json"]

    response = json.loads(run(*command()))
    expected = {
        "format": "hc-check/source-open/v1", "scope": "exact-source-all-entries",
        "source_sha256": sha256(source.read_bytes()).hexdigest(), "program": "overflowing_add", "bits": bits,
        "functions": 1, "statements": 15, "function_id": tests["zero"]["function_id"],
        "upstream": typed["upstream"], "sierra": "total-unique-on-admissible-inputs",
        "route": "lir-sierra" if native else "sierra", "execution": "all-source-inputs-through-ret",
        "universal_scope": "Automatic.Run", "theorem": "HairyCairoChecker.Source.AddTranslation.Verified.preserves",
        "producer_provenance": "not-attested", "production": False, "compatibility": "not-assessed",
        "backend": typed["backend"],
    }
    if native:
        expected.update(lir_sha256=sha256(lir[1].read_bytes()).hexdigest(),
                        lir_certificate_sha256=sha256(lir[2].read_bytes()).hexdigest(),
                        composition="HairyCairoChecker.Source.AddTranslation.Verified.lir")
    require(json.dumps(response, sort_keys=True) == json.dumps(expected, sort_keys=True)
            and response["backend"]["proof_scopes"] == {"range_check": 1},
            f"incorrect all-input receipt for {work}")
    bad = work / "changed-source"
    bad.write_bytes(source.read_bytes() + b"\n")
    run(*command(bad), refuse="OBL-SRC-SCOPE: expected an exact unsigned addition source")
    bad.write_text(source.read_text().replace(f"u{bits}", "u16" if bits == 8 else "u8"))
    run(*command(bad), refuse="OBL-SRC-TRANSLATION: entry or ABI")
    other = "2.19.6" if profile == "2.22.0" else "2.22.0"
    reason = "LIR profile" if native else "profile"
    run(*command(version=other), refuse="OBL-SRC-TRANSLATION: " + reason)
    if native:
        run(*command(placed=[]), refuse="OBL-SRC-TRANSLATION: profile")
        bad.write_bytes(lir[1].read_bytes() + b"\n")
        run(*command(placed=["--lir", bad, lir[2]]), refuse="LIR: artifact digest mismatch")
    bad.unlink()


def check_cli(checker, work, bits, typed, tests):
    check_source_cli(checker, work, bits, typed, tests)
    for name, case in tests.items():
        execution = work / f"{name}.json"
        cmd = [checker, "sierra-casm-run", *files(work), execution, "--no-gas", "--json"]
        if name.startswith("wrong-") or name == "missing-zero":
            run(*cmd, refuse="OBL-AUTO-RUN: invalid machine execution or step count")
            continue
        response = json.loads(run(*cmd))
        rc, x, y = [int(word) for (word,) in case["args"]]
        carry, value = divmod(x + y, 1 << bits)
        expected = {
            "format": "hc-check/sierra-casm-run-open/v1",
            "scope": "open-backend", "execution": "open-vm-with-ret",
            "execution_sha256": sha256(execution.read_bytes()).hexdigest(),
            "arguments": case["args"], "function_id": case["function_id"],
            "steps_including_ret": case["steps"] + 1, "upstream": typed["upstream"],
            "backend": typed["backend"], "values": list(map(str, [rc + 1, value, carry])),
        }
        require(response["production"] is False and all(response[k] == v for k, v in expected.items()),
                f"incorrect open replay receipt for {execution}")


def binding_controls(checker, work, valid):
    """Change one claim at a time around an otherwise valid native u8 run."""
    bad = work / "bad.json"
    cmd = [checker, "sierra-casm-run", *files(work), bad, "--no-gas", "--json"]
    count = 0

    def reject(obj, reason):
        nonlocal count
        bad.write_text(json.dumps(obj))
        run(*cmd, refuse=reason)
        count += 1

    for field in ("sierra_sha256", "casm_sha256", "certificate_sha256"):
        reason = "CASM binding" if field == "casm_sha256" else "input binding"
        reject(dict(valid, **{field: "0" * 64}), reason)
    for key in ("sierra_sha256", "certificate_sha256", "args", "function_id"):
        reject({k: v for k, v in valid.items() if k != key}, "unexpected or missing execution field")
    reject(dict(valid, result=["0"]), "unexpected or missing execution field")
    reject(dict(valid, format="hc-execution/closed/v1"), "unexpected or missing execution field")
    reject(dict(valid, function_id=valid["function_id"] + 1), "expected one function")
    reject(dict(valid, steps=valid["steps"] - 1), "invalid machine execution")
    reject(dict(valid, args=[]), "expected open arguments")
    reject(dict(valid, args=[["128"], ["255", "1"]]), "arguments outside semantic domain")
    reject(dict(valid, args=[["128"], ["255"], ["0"]]), "argument mismatch")
    for word in ("0255", str(PRIME + 255)):
        reject(dict(valid, args=[["128"], [word], ["1"]]), "noncanonical memory word")
    image = valid["memory"].copy()
    base = 1 + len(json.loads(files(work)[1].read_bytes())["bytecode"])
    image[base+1] = "256"
    reject(dict(valid, memory=image, args=[["128"], ["256"], ["1"]]), "arguments outside semantic domain")
    for index in (0, base+3, base+4):
        image = valid["memory"].copy()
        image[index] = "1"
        reject(dict(valid, memory=image), "noncanonical relocated image")
    # An open run must never gain the closed source verdict via the other command.
    bad.write_text(json.dumps(valid))
    run(checker, "source-check", "2.22.0", work / "input.cairo", *files(work), bad, "--no-gas",
        "--json", refuse="OBL-SRC-SCOPE: expected a closed execution")
    bad.unlink()
    return count + 1


def declaration_controls(checker, work, valid):
    """Keep an accepted carry trace while rebinding it to each changed Sierra."""
    s, c, cert = files(work)
    document = json.loads(s.read_bytes())
    rows = document["type_declarations"]
    require(sorted(d["long_id"]["generic_id"] for d in rows) ==
            ["Enum", "RangeCheck", "Struct", "Struct", "u8"], "u8 declaration controls changed")
    changed, replay = work / "flags.json", work / "rebound.json"

    def verify(reason=None):
        changed.write_text(json.dumps(document))
        replay.write_text(json.dumps(dict(valid, sierra_sha256=sha256(changed.read_bytes()).hexdigest())))
        for mode, extra in (("typed", []), ("run", [replay])):
            out = run(checker, f"sierra-casm-{mode}", changed, c, cert, *extra,
                      "--no-gas", "--json", refuse=reason)
            if reason:
                require(not out, f"emitted a {mode} receipt on rejection")
            elif mode == "run":
                require(json.loads(out)["values"] == ["129", "0", "1"], "changed inferred carry")

    count = 0
    for row in rows:
        flags = row["declared_type_info"]
        for key in ("storable", "droppable", "duplicatable", "zero_sized"):
            flags[key] = not flags[key]
            verify(f"OBL-AUTO-TYPE: inconsistent or unsupported properties for "
                   f"{row['long_id']['generic_id']} at {row['id']['id']}")
            flags[key] = not flags[key]
            count += 1
    for row in rows:
        row["declared_type_info"] = None
    verify()
    del rows[0]["declared_type_info"]
    verify("OBL-SIERRA-FORMAT: unexpected or missing Sierra type field")
    changed.unlink()
    replay.unlink()
    return count


def prepare(args, root):
    for profile, oracle in (("2.22.0", args.oracle), ("2.19.6", args.legacy_oracle)):
        for producer, compiler in (("native", None), ("upstream", oracle)):
            if producer == "upstream" and not compiler:
                continue
            for bits in WIDTHS:
                work = root / f"{producer}-{profile}-u{bits}"
                typed = build(args, work, bits, profile, compiler)
                yield work, bits, typed, emit(work, bits)


def exhaustive(directories):
    """Require the full input space independently for each u8 artifact."""
    def check(directory):
        script = Path(__file__).resolve().with_name("check_u8_exhaustive.lean")
        result = run(os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                     "--run", script, directory.resolve(), cwd="checker", timeout=900)
        require("passed all 65536 ordered u8 pairs through RET." in result,
                f"missing complete input check at {directory}")
        return result.strip()

    workers = min(len(directories), max(1, int(os.environ.get("HC_CHECK_JOBS") or 4)))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for result in pool.map(check, directories):
            print(result)


def symbolic(args, root, programs):
    """Import the audited VM construction. Check both products on the entire domain."""
    tools = Path(__file__).resolve().parent
    lean = [os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false", "-Dlinter.missingDocs=true", "-DwarningAsError=true"]
    raw = run(*lean, "--run", tools / "check_compiled_add.lean", root.resolve(),
              "both" if args.oracle else "native", "both" if args.legacy_oracle else "native",
              cwd="checker")
    reports = json.loads(raw)
    require(len(reports) == len(programs), "missing symbolic translations")
    expected = {}
    for work, bits, typed, tests in programs:
        names = dict(zip(("sierra", "casm", "certificate"), files(work)))
        names["source"] = work / "input.cairo"
        native = work.name.startswith("native-")
        if native:
            names.update(lir=work / "lir.json", lir_certificate=work / "lir-cert.json")
        row = {k + "_sha256": sha256(path.read_bytes()).hexdigest() for k, path in names.items()}
        row.update(format="hc-test/source-add/v1", production=False, upstream=typed["upstream"],
                   bits=bits, function_id=tests["zero"]["function_id"], images=4,
                   layouts_refused=35 if bits == 128 else 36, translations_refused=9)
        if native:
            row["lir_refused"] = 2
        expected[(native, typed["upstream"], bits)] = row
    for row in reports:
        key = "lir_sha256" in row, row["upstream"], row["bits"]
        require(row == expected.pop(key, None) and row["production"] is False,
                f"incorrect or duplicate source proof report for {key}")
    require(not expected, f"missing source proofs {list(expected)}")
    refused = sum(r["layouts_refused"] + r["translations_refused"] + r.get("lir_refused", 0)
                  for r in reports)
    print(f"Lean verified all operand pairs from the exact source through RET for {len(reports)} "
          f"translations, including 10 placed LIR replays. Rejected {refused} changes.")


def exercise(args, root, compare=None):
    root.mkdir(parents=True)
    rows = list(prepare(args, root))
    traces = json.loads(run(os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true",
                            "--run", Path(__file__).resolve().with_suffix(".lean"),
                            *(work.resolve() for work, *_ in rows), cwd="checker"))
    require(len(traces) == len(rows) == 5 * (2 + bool(args.oracle) + bool(args.legacy_oracle)),
            "arithmetic execution inventory changed")
    for (work, bits, typed, tests), paths in zip(rows, traces):
        check_cli(args.checker, work, bits, typed, tests)
        require(set(paths) == set(tests) and all(len(paths[k]) == t["steps"] + 1 for k, t in tests.items()),
                f"missing raw steps at {work}")
        if compare:
            compare(work, bits, tests, paths)
    first, _, _, tests = rows[0]
    bindings = binding_controls(args.checker, first, tests["carry"])
    flags = declaration_controls(args.checker, first, tests["carry"])
    print(f"Open VM addition passed {4 * len(rows)} executions from {len(rows)} images, "
          f"{3 * len(rows)} range refusals, {bindings} witness binding controls and "
          f"{flags} property flips refused by both typing and replay.")
    symbolic(args, root, rows)
    byte_programs = [work for work, bits, _, _ in rows if bits == 8]
    require(len(byte_programs) * 5 == len(rows), "incomplete u8 artifact set")
    return byte_programs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("hs", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("hc", type=Path)
    parser.add_argument("--oracle", type=Path)
    parser.add_argument("--legacy-oracle", type=Path)
    parser.add_argument("--output", type=Path, help="retain artifacts in a new directory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-open-add-") as tmp:
        exhaustive(exercise(args, args.output or Path(tmp) / "cases"))


if __name__ == "__main__":
    main()
