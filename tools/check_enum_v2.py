"""Offline enum_match_v2 parity plus optional direct Cairo 2.22.0 replay.

Either oracle can assemble the Sierra source. With --checker, check the
registry proofs and attempt forged selector trees. A 2.22.0 oracle also
enables three-way certificate comparison and metered receipts. The digests
cover instructions, hint inputs and outputs, signed words and gas variables
from an isolated 2.22.0 compiler. Pass --replay to rebuild that compiler.
External contracts are read in place and never added to the reference file.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
GOLDEN = HERE.parent / "conformance" / "enum-v2.json"
PRIME = 2**251 + 17 * 2**192 + 1

MANIFEST = """[package]
name = "oracle22"
version = "0.0.0"
publish = false
edition = "2024"

[workspace]

[dependencies]
cairo-lang-casm = { version = "=2.22.0", features = ["serde"] }
cairo-lang-sierra = "=2.22.0"
cairo-lang-sierra-to-casm = "=2.22.0"
cairo-lang-sierra-type-size = "=2.22.0"
serde_json = "1"

[profile.dev]
debug = false
"""


def source(n, boxed=False, snapshot=False):
    """Mix zero, one and two cells. Keep the input on AP to test all branch adjustments."""
    lines = []

    def declare(name, value, *, copy=True, zero=False):
        flags = f"storable: true, drop: true, dup: {str(copy).lower()}, zero_sized: {str(zero).lower()}"
        lines.append(f"type {name} = {value} [{flags}];")

    declare("felt252", "felt252")
    declare("Empty", "Struct<ut@Tuple>", zero=True)
    declare("Words", "Array<felt252>", copy=False)
    if snapshot:
        declare("View", "Snapshot<Words>")
    fields = [("Words", "felt252", "Empty")[i % 3] for i in range(n)]
    variants = ", ".join(["ut@Choice"] + fields)
    declare("Choice", f"Enum<{variants}>", copy=not fields)
    incoming = "Choice"
    if snapshot:
        declare("Snap", "Snapshot<Choice>")
        fields = ["View" if v == "Words" else v for v in fields]
        incoming = "Snap"
    if boxed:
        for field in sorted(set(fields + [incoming])):
            copy = field != "Words" and (field != "Choice" or not fields)
            declare(f"B{field}", f"Box<{field}>", copy=copy)
        incoming = "B" + incoming
    lines += ["", f"libfunc choose = enum_match_v2<{incoming}>;",
              f"libfunc keep = store_temp<{incoming}>;", "libfunc align = branch_align;",
              "libfunc send = store_temp<felt252>;"]
    for field in sorted(set(fields)):
        if boxed:
            lines.append(f"libfunc keep_box_{field} = store_temp<B{field}>;")
            lines.append(f"libfunc unpack_{field} = unbox<{field}>;")
        if field not in ("Empty", "felt252"):
            lines.append(f"libfunc keep_{field} = store_temp<{field}>;")
        lines.append(f"libfunc discard_{field} = drop<{field}>;")
    for i in range(n):
        lines.append(f"libfunc tag{i} = felt252_const<{1000+i}>;")
    arms = " ".join(f"{'arm' + str(i) if i else 'fallthrough'}(a{i})" for i in range(n))
    lines += ["", "start:", "keep(x) -> (tmp);", f"choose(tmp) {{ {arms} }};"]
    for i, field in enumerate(fields):
        if i:
            lines.append(f"arm{i}:")
        if n > 1:
            lines.append("align() -> ();")
        item = f"a{i}"
        if boxed:
            lines.append(f"keep_box_{field}({item}) -> (box{i});")
            lines.append(f"unpack_{field}(box{i}) -> (b{i});")
            item = f"b{i}"
        if field != "Empty":
            op = "send" if field == "felt252" else f"keep_{field}"
            lines.append(f"{op}({item}) -> (c{i});")
            item = f"c{i}"
        lines += [f"discard_{field}({item}) -> ();", f"tag{i}() -> (id{i});",
                  f"send(id{i}) -> (out{i});", f"return(out{i});"]
    return "\n".join(lines + ["", f"main@start(x: {incoming}) -> (felt252);", ""])


def run(*args, refuse=False, timeout=180):
    p = subprocess.run(args, timeout=timeout, capture_output=True)
    if p.returncode not in ((1, 2, 3) if refuse else (0,)) or b"panicked at" in p.stderr:
        raise ValueError(f"exit {p.returncode} from {args}: {p.stderr.decode(errors='replace')[:500]}")
    return p.stdout


def read(path):
    return json.loads(path.read_bytes())


def build(work):
    project = work / "reference"
    (project / "src").mkdir(parents=True)
    (project / "Cargo.toml").write_text(MANIFEST)
    (project / "src" / "main.rs").write_bytes((HERE / "oracle22.rs").read_bytes())
    target = project / "target"
    run("cargo", "build", "--quiet", "--manifest-path", project / "Cargo.toml",
        "--target-dir", target, timeout=900)
    return target / "debug" / "oracle22"


def payload(casm, meta):
    return {"instructions": casm["instructions"], "bytecode": casm["bytecode"],
            "gas": meta["gas"], "token_usages": meta.get("token_usages", [])}


def compare(args, work, src, entries=None, stock=None):
    oracle = None
    if args.adapter:
        out = work / "reference.json"
        run(args.adapter, src, out, *([entries] if entries else []))
        oracle = read(out)
        expected = payload(oracle, oracle)
    else:
        expected = None
    baseline = "cairo-lang-2.22.0"
    reference_cert = None
    for compiler in (args.hs, args.rust):
        casm, gas, cert = work / "result.json", work / "gas.json", work / "registry.json"
        cmd = [compiler, "compile-sierra", src, "-o", casm, "--gas-meta", gas]
        if entries is None:
            cmd += ["--claims", "registry", "--cert-v1", cert]
        else:
            cmd += ["--target-cairo", "2.22.0", "--entry-costs", entries]
        run(*cmd)
        meta = read(gas)
        if (meta["format"] != "hc-meta/gas/v1"
                or meta["upstream"] != baseline
                or meta["sierra_sha256"] != sha256(src.read_bytes()).hexdigest()):
            raise ValueError(f"metadata identity mismatch for {src} from {compiler}")
        actual = payload(read(casm), meta)
        if expected is None:
            expected = actual
        for key in actual:
            if actual[key] != expected[key]:
                raise ValueError(f"{key} mismatch for {src} from {compiler}")
        if entries is None:
            if reference_cert is not None and cert.read_bytes() != reference_cert:
                raise ValueError(f"registry certificate differs between compilers on {src}")
            reference_cert = cert.read_bytes()
    if entries is None:
        verify_registry(args, work, src, casm, cert, gas)
    if stock is not None:
        packaged = read(stock)
        if packaged["compiler_version"] != "2.22.0" or int(packaged["prime"], 0) != PRIME:
            raise ValueError(f"unexpected compiler or field for {stock}")
        if [int(w, 0) for w in packaged["bytecode"]] != [int(w) % PRIME for w in oracle["bytecode"]]:
            raise ValueError(f"Starknet bytecode mismatch for {stock}")
        if packaged["hints"] != oracle["hints"]:
            raise ValueError(f"structured Starknet hint mismatch for {stock}")
    return expected


def verify_registry(args, work, src, casm, cert, gas):
    data = read(cert)
    if data["scope"] != "complete" or data["upstream"] != "cairo-lang-2.22.0":
        raise ValueError(f"expected a complete Cairo 2.22.0 registry certificate for {src}")
    match, = (s for s in data["statements"] if s["impl"] == "enum_match_v2")
    n = len(match["branches"])
    expected = n - 1 if n > 2 else 0
    if len(match["hints"]) != expected or any(
        h["constrained_by"]["lemma"] != "HairyCairoSpec.Refine.enumV2Impl_sound" for h in match["hints"]
    ):
        raise ValueError(f"missing selector constraints for {src}")
    mode = ["--no-gas", "--json"]
    if args.oracle222:
        oracle, meta, costs = work / "upstream.cert", work / "upstream.meta", work / "upstream.costs"
        run(args.oracle222, "cert", src, "--claims", "registry", "-o", oracle)
        run(args.oracle222, "gas-meta", src, "-o", meta)
        run(args.oracle222, "gas-costs", src, "-o", costs)
        if oracle.read_bytes() != cert.read_bytes() or meta.read_bytes() != gas.read_bytes():
            raise ValueError(f"compiler registry or gas metadata differs from Cairo 2.22.0 on {src}")
        mode = ["--meta", meta, "--costs", costs, "--json"]
    if args.checker:
        receipt = json.loads(run(args.checker, "sierra-casm-complete", src, casm, cert, *mode))
        if (receipt["kernel"] is not True or receipt["scope"] != "complete"
                or receipt["mode"] != ("metered" if args.oracle222 else "unmetered")):
            raise ValueError(f"missing complete receipt for {src}")
        if n in (0, 1, 2, 3, 5, 127):
            forgeries(args.checker, work, src, casm, cert, match)


def forgeries(checker, work, src, casm, cert, match):
    """Each attack must independently fail without a trusted metadata input."""
    bad = work / "mutation.json"
    verify = [checker, "sierra-casm-complete", src]
    run(*verify, casm, cert, "--no-gas")

    def reject_cert(update):
        data = read(cert)
        stmt, = (s for s in data["statements"] if s["impl"] == "enum_match_v2")
        update(data, stmt)
        bad.write_text(json.dumps(data))
        run(*verify, casm, bad, "--no-gas", refuse=True)

    def reject_word(index):
        data = read(casm)
        data["bytecode"][index] = str(int(data["bytecode"][index]) + 1)
        bad.write_text(json.dumps(data))
        run(*verify, bad, cert, "--no-gas", refuse=True)

    reject_cert(lambda c, _: c.update(upstream="cairo-lang-2.19.6"))
    reject_cert(lambda _, s: s.update(impl="enum_match"))
    start, n = match["pc"], len(match["branches"])
    if n == 0:
        reject_word(start + 1)  # the impossible equality
        return
    reject_cert(lambda _, s: s["branches"][0].update(ap_change=42))
    reject_cert(lambda _, s: s["branches"][0].update(refs_out=[[]]))
    if n == 1:
        return
    reject_word(start)  # box load or initial jump
    if n == 2:
        return
    reject_cert(lambda _, s: s["hints"].pop())
    reject_cert(lambda _, s: s["hints"][0]["constrained_by"].update(
        lemma="HairyCairoSpec.Refine.enumMatchNImpl_sound"))
    root = match["hints"][0]["pc"]
    reject_word(root + 1)  # skip the wrong number of words
    # The first physical leaf checks the last Sierra variant. The final
    # assertion checks variant zero and falls through.
    last_test = max(h["pc"] for h in match["hints"])
    end = root + 6 * n - 4
    reject_word(end - 1)
    reject_word(last_test + 3)
    # The first leaf ends with an outgoing relocation. A forged destination
    # must fail even when it still lands on a valid statement.
    data = read(casm)
    leaf = next(i["pc"] for i in data["instructions"] if i["pc"] >= root and not i["hints"])
    data["bytecode"][leaf + 3] = str(end - (leaf + 2))
    bad.write_text(json.dumps(data))
    run(*verify, bad, cert, "--no-gas", refuse=True)
    data = read(casm)
    data["bytecode"][leaf + 1] = "3"  # duplicate the penultimate selector
    bad.write_text(json.dumps(data))
    run(*verify, bad, cert, "--no-gas", refuse=True)
    for pc in {root, last_test}:
        for field in ("lhs", "rhs", "dst"):
            data = read(casm)
            hint = next(i["hints"] for i in data["instructions"] if i["pc"] == pc)
            hint[0], changed = re.subn(
                rf"({field}: .*?(?:value|offset): )(-?[0-9]+)",
                lambda m: m[1] + str(int(m[2]) + 1), hint[0], count=1)
            if not changed:
                raise ValueError(f"missing {field} in comparison hint")
            bad.write_text(json.dumps(data))
            run(*verify, bad, cert, "--no-gas", refuse=True)


def refusals(args, work, src):
    out, cert = work / "existing.json", work / "rejected.json"
    entries, meta = work / "entry-costs.json", work / "rejected-meta.json"
    entries.write_text("{}")
    out.write_text("preserve")
    for compiler in (args.hs, args.rust):
        base = [compiler, "compile-sierra", src, "-o", out, "--cert-v1", cert]
        run(*base, "--claims", "baseline", "--target-cairo", "2.22.0", refuse=True)
        run(*base, "--claims", "registry", "--target-cairo", "2.19.6", refuse=True)
        run(*base, "--claims", "registry", "--target-cairo", "2.19.6",
            "--entry-costs", entries, "--gas-meta", meta, refuse=True)
    run(args.hs, "compile-sierra", src, "-o", out, "--cert", cert, refuse=True)
    run(args.hs, "cert-casm", src, work / "result.json", "-o", cert, refuse=True)
    if cert.exists() or meta.exists() or out.read_text() != "preserve" or entries.read_text() != "{}":
        raise ValueError("rejected enum_match_v2 certificate request wrote an artifact")


def empty_callee(args, work):
    """A call to a zero-variant helper pays for the call frame alone."""
    text, src = work / "empty.sierra", work / "empty.sierra.json"
    program = (source(0)
               .replace("libfunc choose", "libfunc invoke = function_call<user@absurd>;\nlibfunc choose")
               .replace("choose(tmp)", "invoke(tmp) -> (out);\nreturn(out);\nentry:\nchoose(y)")
               + "absurd@entry(y: Choice) -> (felt252);\n")
    text.write_text(program)
    run(args.oracle, "assemble", text, "-o", src)
    compare(args, work, src)
    data = read(work / "registry.json")
    call, = (s for s in data["statements"] if s["impl"] == "function_call")
    branch, = call["branches"]
    if branch["ap_change"] != 2:
        raise ValueError("an empty match cannot allocate cells")
    if args.checker:
        branch["ap_change"] = 3
        bad = work / "bad-frame.json"
        bad.write_text(json.dumps(data))
        run(args.checker, "sierra-casm-complete", src, work / "result.json", bad, "--no-gas", refuse=True)


def profile_checks(oracle, checker, work):
    """Check a real metered receipt, then cross-wire one marker at a time."""
    src = HERE.parent / "conformance" / "corpus" / "loop_sum" / "program.sierra.json"
    casm, cert, meta, costs = paths = [work / f"profile-{i}.json" for i in range(4)]
    run(oracle, "casm", src, "-o", casm)
    run(oracle, "cert", src, "--claims", "registry", "-o", cert)
    run(oracle, "gas-meta", src, "-o", meta)
    run(oracle, "gas-costs", src, "-o", costs)
    check = [checker, "sierra-casm-complete", src, casm, cert, "--meta", meta, "--costs", costs, "--json"]
    run(*check)
    markers = {"cairo-lang-2.19.6": "cairo-lang-2.22.0", "cairo-lang-2.22.0": "cairo-lang-2.19.6"}
    wrong = markers[read(cert)["upstream"]]
    for path in paths:
        original = path.read_bytes()
        data = read(path)
        field = "producer" if path == casm else "upstream"
        for label in (wrong, "cairo-lang-2.22.1", None):
            if label is None:
                del data[field]
            else:
                data[field] = label.replace("lang-", "lang ") if path == casm else label
            path.write_text(json.dumps(data))
            # Local CASM producers may carry no upstream identity at all.
            run(*check, refuse=path != casm or label is not None)
        path.write_bytes(original)
    print(f"Checked {read(cert)['upstream']} receipts against mismatched, missing and unknown versions.")


def synthetic(args, work):
    empty_callee(args, work)
    results = {}
    for n in (0, 1, 2, 3, 4, 5, 7, 8, 33, 127):
        for boxed in (False, True):
            for snapshot in (False, True):
                if not n and snapshot:
                    continue
                key = f"{n:03d}/{'boxed' if boxed else 'direct'}/{'snapshot' if snapshot else 'value'}"
                name = key.replace("/", "-")
                text, src = work / f"{name}.sierra", work / f"{name}.sierra.json"
                text.write_text(source(n, boxed, snapshot))
                run(args.oracle, "assemble", text, "-o", src)
                expected = compare(args, work, src)
                if n == 3:
                    refusals(args, work, src)
                results[key] = sha256(json.dumps(expected, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    if args.propose:
        args.propose.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    golden = read(GOLDEN)
    errors = sorted(k for k in results.keys() | golden.keys() if results.get(k) != golden.get(k))
    if errors:
        raise ValueError(f"enum_match_v2 reference digest mismatch: {errors}")
    print(f"Matched all {len(results)} Cairo 2.22.0 enum_match_v2 configurations and registry certificates.")
    if args.oracle222:
        # Cross the legacy 127-variant table boundary using a live 2.22 oracle.
        text, src = work / "large.sierra", work / "large.sierra.json"
        text.write_text(source(128, boxed=True, snapshot=True))
        run(args.oracle222, "assemble", text, "-o", src)
        compare(args, work, src)
        print("Checked a 128-way boxed snapshot beyond the legacy table limit.")
    if args.checker:
        mode = "metered" if args.oracle222 else "unmetered"
        print(f"Lean accepted all {mode} proofs and rejected the selector-tree forgeries.")


def contracts(args, work):
    files = sorted(args.contracts.glob("*.sierra.json"))
    if not files:
        raise ValueError(f"missing Sierra files in {args.contracts}")
    words = hints = positions = 0
    for src in files:
        stem = src.name.removesuffix(".sierra.json")
        costs = args.contracts / f"{stem}.entries.json"
        stock = args.stock / f"{stem}.compiled_contract_class.json"
        result = compare(args, work, src, costs, stock)
        words += len(result["bytecode"])
        positions += sum(bool(i["hints"]) for i in result["instructions"])
        hints += sum(len(i["hints"]) for i in result["instructions"])
    print(f"{len(files)} external classes matched across {words} field words and "
          f"{hints} hints at {positions} locations, including constrained gas and builtin counts.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hs", "rust"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--oracle222", type=Path, help="Cairo 2.22.0 oracle if --oracle is the legacy version")
    parser.add_argument("--checker", type=Path, help="verify complete receipts and reject mixed compiler profiles")
    direct = parser.add_mutually_exclusive_group()
    direct.add_argument("--replay", action="store_true", help="build the separate 2.22.0 reference with Cargo")
    direct.add_argument("--adapter", type=Path, help="reuse a locally built tools/oracle22.rs")
    parser.add_argument("--propose", type=Path, help="write proposed synthetic digests for review")
    parser.add_argument("--contracts", type=Path, help="directory of Sierra and entry cost pairs")
    parser.add_argument("--stock", type=Path, help="directory of Scarb 2.22.0 compiled contract classes")
    args = parser.parse_args()
    if run(args.oracle, "version").strip() == b"cairo-lang 2.22.0":
        args.oracle222 = args.oracle
    if args.oracle222 and run(args.oracle222, "version").strip() != b"cairo-lang 2.22.0":
        parser.error("--oracle222 must be a 2.22.0 oracle")
    if bool(args.contracts) != bool(args.stock):
        parser.error("--contracts and --stock are required together")
    if args.propose and args.propose.resolve() == GOLDEN.resolve():
        parser.error("write proposed digests to a separate file")
    with tempfile.TemporaryDirectory(prefix="hc-enum-v2-") as directory:
        work = Path(directory)
        if not args.adapter and (args.replay or args.propose or args.contracts):
            args.adapter = build(work)
        if args.checker:
            profile_checks(args.oracle, args.checker, work)
            if args.oracle222 and args.oracle222 != args.oracle:
                profile_checks(args.oracle222, args.checker, work)
        synthetic(args, work)
        if args.contracts:
            contracts(args, work)


if __name__ == "__main__":
    main()
