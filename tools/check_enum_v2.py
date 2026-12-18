"""Offline enum_match_v2 parity plus optional direct Cairo 2.22.0 replay.

The 2.19.6 oracle only assembles the Sierra source. The reference digests
cover instructions, hint inputs and outputs, signed words and gas variables
from an isolated 2.22.0 compiler. Pass --replay to rebuild that compiler.
External contracts are read in place and never added to the reference file.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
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
    declarations = read(src)["libfunc_declarations"]
    uses_v2 = any(d["long_id"]["generic_id"] == "enum_match_v2" for d in declarations)
    baseline = "cairo-lang-2.22.0" if uses_v2 else "cairo-lang-2.19.6"
    for compiler in (args.hs, args.rust):
        casm, gas = work / "result.json", work / "gas.json"
        cmd = [compiler, "compile-sierra", src, "-o", casm, "--gas-meta", gas]
        if entries:
            cmd += ["--entry-costs", entries]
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
    if stock is not None:
        packaged = read(stock)
        if packaged["compiler_version"] != "2.22.0" or int(packaged["prime"], 0) != PRIME:
            raise ValueError(f"unexpected compiler or field for {stock}")
        if [int(w, 0) for w in packaged["bytecode"]] != [int(w) % PRIME for w in oracle["bytecode"]]:
            raise ValueError(f"Starknet bytecode mismatch for {stock}")
        if packaged["hints"] != oracle["hints"]:
            raise ValueError(f"structured Starknet hint mismatch for {stock}")
    return expected


def refusals(args, work, src):
    out, cert = work / "existing.json", work / "rejected.json"
    entries, meta = work / "entry-costs.json", work / "rejected-meta.json"
    entries.write_text("{}")
    out.write_text("preserve")
    for compiler in (args.hs, args.rust):
        for claims in ("baseline", "registry"):
            run(compiler, "compile-sierra", src, "-o", out, "--cert-v1", cert,
                "--claims", claims, refuse=True)
        # A metered constrained request with all v1 prerequisites must
        # still refuse unproved extensions, including an empty cost map.
        run(compiler, "compile-sierra", src, "-o", out, "--cert-v1", cert,
            "--claims", "registry", "--entry-costs", entries, "--gas-meta", meta,
            refuse=True)
    run(args.hs, "compile-sierra", src, "-o", out, "--cert", cert, refuse=True)
    run(args.hs, "cert-casm", src, work / "result.json", "-o", cert, refuse=True)
    if cert.exists() or meta.exists() or out.read_text() != "preserve" or entries.read_text() != "{}":
        raise ValueError("unproved enum_match_v2 certificate request wrote an artifact")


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
    print(f"Matched all {len(results)} Cairo 2.22.0 enum_match_v2 configurations. "
          "Both compilers refused unsupported v1 certificates.")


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
    parser.add_argument("--checker", type=Path, help="verify complete receipts and reject mixed compiler profiles")
    direct = parser.add_mutually_exclusive_group()
    direct.add_argument("--replay", action="store_true", help="build the separate 2.22.0 reference with Cargo")
    direct.add_argument("--adapter", type=Path, help="reuse a locally built tools/oracle22.rs")
    parser.add_argument("--propose", type=Path, help="write proposed synthetic digests for review")
    parser.add_argument("--contracts", type=Path, help="directory of Sierra and entry cost pairs")
    parser.add_argument("--stock", type=Path, help="directory of Scarb 2.22.0 compiled contract classes")
    args = parser.parse_args()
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
        synthetic(args, work)
        if args.contracts:
            contracts(args, work)


if __name__ == "__main__":
    main()
