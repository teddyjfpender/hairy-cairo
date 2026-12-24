"""Check gas-preserving bundles, including both sides of an observed withdrawal boundary."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402
from release_corpus import CORPUS  # noqa: E402

GAS = 1 << 40
EDGES = REPO / f"conformance/profiles/{UPSTREAM_VERSION}/transitions.json"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def call(*cmd, env=None, reject=False):
    proc = subprocess.run(cmd, capture_output=True, env=env, timeout=480)
    if (proc.returncode not in ((1, 2, 3) if reject else (0,)) or b"panicked at" in proc.stderr
            or (reject and b"accepted:" in proc.stdout)):
        raise RuntimeError(f"{cmd!r} exited {proc.returncode}: {proc.stderr.decode(errors='replace')[:800]}")
    return proc.stderr + proc.stdout if reject else proc.stdout


def read(path):
    return json.loads(path.read_bytes())


def environment(tools):
    env = dict(os.environ, HC_CHECK=str(tools.check.resolve()), HC_OPT=str(tools.opt.resolve()))
    return env


def build(tools, source, work, *, entries=None, must_change=False):
    env = environment(tools)
    costs, bundle = work / "trusted.json", work / "bundle"
    extra = ["--entry-costs", entries] if entries is not None else []
    call(tools.oracle, "gas-costs", source, *extra, "-o", costs)
    flags = ["--sierra", "--preserve-gas", "--costs", costs, *extra]
    products = getattr(tools, "compact_products", False)
    arithmetic = getattr(tools, "compact_arithmetic", False)
    require(not (arithmetic and products), "choose one arithmetic lowering")
    if arithmetic:
        flags.append("--compact-arithmetic")
    if products:
        flags.append("--compact-products")
    if must_change:
        flags.append("--require-rewrite")
    report = json.loads(call(tools.hc, "optimize", "--json", source, "-o", bundle, *flags, env=env))
    stage = "arithmetic" if arithmetic else "products"
    short = (arithmetic or products) and stage in report["rewrites"]
    passes = [stage] if short else []
    scopes = {"base": "complete", **({stage: "complete"} if short else {})}
    kind = f"hc-offchain/{stage}/v1" if products or arithmetic else "hc-offchain/metered/v1"
    require(report["format"] == kind and report["gas"] is True
            and report["lowering"] == scopes and report["rewrites"] in (passes, passes + ["compact"]),
            "unexpected metered optimization route")
    require(report["sierra_sha256"] == sha256_file(source) == sha256_file(bundle / "base.sierra.json"),
            "metered Sierra changed")
    evidence = read(bundle / "base.receipt.json")
    require(evidence["mode"] == "metered" and evidence["kernel"] is True
            and evidence["costs_sha256"] == sha256_file(costs)
            and evidence["meta_sha256"] == sha256_file(bundle / "base.meta.json"),
            "gas evidence differs")
    if short:
        extra = read(bundle / f"{stage}.receipt.json")
        require(extra["format"] == f"hc-check/sierra-casm-{stage}/v1" and extra["kernel"] is True
                and extra["mode"] == "metered" and extra["scope"] == "complete"
                and all(extra[k] == evidence[k] for k in ("meta_sha256", "costs_sha256", "sierra_sha256"))
                and extra["casm_sha256"] == sha256_file(bundle / f"{stage}.casm.json")
                and extra["certificate_sha256"] == sha256_file(bundle / f"{stage}.cert.json"),
                "compact arithmetic must verify under the original metering")
    if report["rewrites"]:
        require(len(read(bundle / "base.casm.json")["bytecode"]) > report["output_words"],
                "metered rewrite did not reduce bytecode")
    if not report["rewrites"]:
        require((bundle / "base.casm.json").read_bytes() == (bundle / "output.casm.json").read_bytes(),
                "decline must return the original code")
    if "compact" in report["rewrites"]:
        witness = read(bundle / "compact.cert.json")
        final = read(bundle / "output.ir.json")
        version = 5 if "constant_words" in final else 4
        require(witness["format"] == f"hc-cert/casm-metered-pack/v{version}" and witness["compact"]
                and witness["functions"] == [], "unexpected metered witness")
        require(read(bundle / "base.ir.json").get("constant_words") == final.get("constant_words"),
                "changed constant segment")
    # Replay against a caller-selected table without any proposer or oracle.
    offline = dict(env, HC_OPT="/unavailable/hc-opt", HC_ORACLE="/unavailable/oracle",
                   HC_HS="/unavailable/hs")
    verify = [tools.hc, "verify", "--json", bundle, "--against", source, *flags]
    require(json.loads(call(*verify, env=offline)) == report, "different metered replay")
    return report, bundle, verify


def execute(runner, source, casm, args, budget):
    argv = [value for arg in args for value in ("--arg", str(arg))]
    if casm is not None:
        argv += ["--casm", casm]
    result = subprocess.run([runner, "run", source, *argv, "--available-gas", str(budget)],
                            capture_output=True, timeout=180)
    if result.returncode == 1 and result.stderr.strip() == b"Error: Not enough gas to call function.":
        return {"status": "entry-refusal"}
    require(result.returncode == 0, f"{source}, {budget}: {result.stderr[:500]!r}")
    row = json.loads(result.stdout)
    require(row["gas"] is True and row["status"] in ("panic", "success"), "invalid metered result")
    require(isinstance(row["values"], list) and isinstance(row["builtins"], dict)
            and row["steps"] > 0 and row["memory_holes"] >= 0, "invalid VM resources")
    for key in ("gas_consumed", "gas_counter"):
        if row.get(key) is not None:
            row[key] = int(row[key])
    return {k: row[k] for k in ("status", "values", "gas_counter", "gas_consumed", "builtins",
                                "steps", "memory_holes", "bytecode_len")}


def compare(runner, source, bundle, args, budget, *, products=False, require_improvement=True):
    # The baseline is upstream's ordinary lowering executed directly,
    # without passing through our own assembler.
    old = execute(runner, source, None, args, budget)
    # A byte-identical fallback may use opcodes the structured format
    # cannot represent. Its reference trace is the only measured trace.
    rewritten = bundle / "output.ir.json"
    if rewritten.exists():
        new = execute(runner, source, rewritten, args, budget)
    else:
        require((bundle / "base.casm.json").read_bytes() == (bundle / "output.casm.json").read_bytes(),
                "changed unstructured code")
        new = old
    label = f"{source}, {args}, gas {budget}"
    require(old["status"] == new["status"], f"{label}: different status")
    if old["status"] == "entry-refusal":
        return {"args": args, "budget": budget, **old}
    for k in ("values", "gas_counter", "gas_consumed"):
        require(old[k] == new[k], f"{label}: different {k}")
    extra = {}
    a, b = dict(old["builtins"]), dict(new["builtins"])
    if products:
        first = a.pop("range_check_builtin", 0)
        last = b.pop("range_check_builtin", 0)
        require(first >= last and (first - last) % 3 == 0, f"{label}: inconsistent product checks")
        extra["range_checks"] = [first, last]
    require(a == b, f"{label}: different builtins")
    if require_improvement:
        for k in ("steps", "memory_holes", "bytecode_len"):
            require(old[k] >= new[k], f"{label}: regression in {k}")
    return {"args": args, "budget": budget, **extra,
            **{k: old[k] for k in ("status", "gas_counter", "gas_consumed", "builtins")},
            "values_sha256": sha256(json.dumps(old["values"], separators=(",", ":")).encode()).hexdigest(),
            **{k: [old[k], new[k]] for k in ("steps", "memory_holes", "bytecode_len")}}


def challenge(tools, source, work, bundle, verify):
    env = environment(tools)
    # A forged field must be rejected even with the manifest hashes resealed.
    original = {p.name: p.read_bytes() for p in bundle.iterdir()}
    count = 0

    def reject(file, edit, *, direct=True):
        nonlocal count
        changed = json.loads(original[file])
        edit(changed)
        data = (json.dumps(changed, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n").encode()
        require(json.loads(original[file]) != changed, f"vacuous mutation of {file}")
        manifest = json.loads(original["manifest.json"])
        files = [file]
        if file == "compact.ir.json":
            files.append("output.ir.json")
        for f in files:
            (bundle / f).write_bytes(data)
            manifest["sha256"][f] = sha256(data).hexdigest()
        (bundle / "manifest.json").write_text(json.dumps(manifest, sort_keys=True, separators=(",", ":")) + "\n")
        if direct:
            msg = call(tools.check, "casm-superopt", source, bundle / "base.ir.json",
                       bundle / "compact.ir.json", bundle / "compact.cert.json", reject=True)
            require(b"rejected:" in msg, "missing Lean rejection")
        call(*verify, env=env, reject=True)
        for name in [*files, "manifest.json"]:
            (bundle / name).write_bytes(original[name])
        count += 1

    cert, new, base = "compact.cert.json", "compact.ir.json", "base.ir.json"
    for file in (base, new):
        reject(file, lambda d: d.pop("gas"))
        reject(file, lambda d: d.update(gas=False))
        reject(file, lambda d: d.update(gas="true"))
    reject(base, lambda d: d.update(statements=[]))
    reject(new, lambda d: d.update(statements=read(bundle / base)["statements"]))
    reject(new, lambda d: d["functions"][0].update(params=999))
    reject(new, lambda d: d["instructions"][0].update(hints=[] if d["instructions"][0]["hints"] else [{}]))
    reject(new, lambda d: d["instructions"][0].update(inc_ap=not d["instructions"][0]["inc_ap"]))
    reject(new, lambda d: next(i["body"]["Call"] for i in d["instructions"] if "Call" in i["body"]).update(
        target={"Immediate": "0x0"}))
    reject(cert, lambda d: d.update(format="hc-cert/casm-superopt/v1"))
    reject(cert, lambda d: d.update(functions=[{"function": d["compact"][0], "cut_old": 0, "cut_new": 0}]))
    reject(cert, lambda d: d.update(allow_growth=True))
    reject(cert, lambda d: d.update(compact=[]))
    reject(cert, lambda d: d["compact"].append(d["compact"][0]))
    reject("base.meta.json", lambda d: d["gas"][0].update(amount=99999999), direct=False)
    reject("base.receipt.json", lambda d: d.update(mode="unmetered"), direct=False)
    # The trusted table is external to the bundle, even after relocation.
    costs = work / "trusted.json"
    saved = costs.read_bytes()
    for key, value in (("sierra_sha256", "0" * 64), ("upstream", "cairo-lang-unknown")):
        table = json.loads(saved)
        table[key] = value
        costs.write_text(json.dumps(table))
        call(*verify, env=env, reject=True)
        count += 1
    costs.write_bytes(saved)
    call(*verify, env=env)
    for flags in ([], ["--preserve-gas"], ["--no-gas", "--preserve-gas", "--costs", costs],
                  ["--no-gas", "--costs", costs], ["--preserve-gas", "--costs", costs, "--rules", "none",
                                                 "--require-rewrite"]):
        target = work / "none"
        call(tools.hc, "optimize", "--json", source, "--sierra", "-o", target, *flags, env=env, reject=True)
        require(not target.exists(), "published output after refusal")
        count += 1
    # A rule that does not keep gas charges never runs on metered code, neither through the engine
    # nor by itself.
    for rule in ("fold", "product", "loop", "o2", "power", "unroll", "superopt"):
        target = work / "none"
        call(tools.hc, "optimize", "--json", source, "--sierra", "-o", target, "--preserve-gas", "--costs", costs,
             "--rules", rule, "--require-rewrite", env=env, reject=True)
        require(not target.exists(), "published output after refusal")
        if rule not in ("fold", "product", "loop"):
            call(tools.opt, "make", rule, source, bundle / base, reject=True)
        count += 1
    return count


def check_products(tools, work):
    """Expose the corpus mix function as main, preserving its numeric IDs."""
    work.mkdir()
    source = work / "mix.sierra.json"
    original = (CORPUS / "wide_mul/program.sierra.json").read_text()
    source.write_text(original.replace("::main", "::example").replace("::mix", "::main"))
    options = argparse.Namespace(**vars(tools))
    options.compact_products = True
    report, bundle, verify = build(options, source, work, must_change=True)
    require("products" in report["rewrites"], "did not exercise short products")
    limit = 1 << 128
    inputs = (0, 1, (1 << 64) - 1, 1 << 64, limit - 1)
    for x in inputs:
        for y in inputs:
            args = [0, 0, x, y]
            pair = compare(tools.runner, source, bundle, args, GAS, products=True)
            expected = [str((x * y) % limit), str((x * y) // limit)]
            digest = sha256(json.dumps(expected, separators=(",", ":")).encode()).hexdigest()
            a, b = pair["range_checks"]
            require(pair["status"] == "success" and pair["values_sha256"] == digest
                    and a - b == 3 and pair["steps"][0] > pair["steps"][1],
                    f"incorrect or unsaved product {x} * {y}")
    flags = ["--meta", bundle / "base.meta.json", "--costs", work / "trusted.json", "--json"]
    short = [tools.check, "sierra-casm-products", source]
    normal = [tools.check, "sierra-casm-complete", source]
    for cmd, stage in ((normal, "products"), (short, "base")):
        call(*cmd, bundle / f"{stage}.casm.json", bundle / f"{stage}.cert.json", *flags, reject=True)
    proof = bundle / "products.cert.json"
    for hint in ("DivMod", "WideMul128"):
        changed = read(bundle / "products.casm.json")
        row = next(i for i in changed["instructions"] if any(hint in h for h in i["hints"]))
        row["hints"] = []
        bad = work / "edited.json"
        bad.write_text(json.dumps(changed, sort_keys=True, separators=(",", ":")) + "\n")
        call(*short, bad, proof, *flags, reject=True)
    env = environment(tools)
    call(*(item for item in verify if item != "--compact-products"), env=env, reject=True)
    receipt = bundle / "products.receipt.json"
    original_bytes = receipt.read_bytes()
    receipt.write_bytes((bundle / "base.receipt.json").read_bytes())
    call(*verify, env=env, reject=True)
    receipt.write_bytes(original_bytes)
    call(*verify, env=env)
    return len(inputs) ** 2, 6


def check_constants(tools, work):
    """Replay a moved constant tail. Both IRs must agree with the original Sierra."""
    work.mkdir()
    source = CORPUS / "nullable_box/program.sierra.json"
    report, bundle, _ = build(tools, source, work, must_change=True)
    require(report["rewrites"] == ["compact"], "constant segment was not optimized")
    result = compare(tools.runner, source, bundle, [], GAS)
    require(result["status"] == "success", "constant case failed")
    old, new, cert = [bundle / name for name in
                      ("base.ir.json", "compact.ir.json", "compact.cert.json")]
    args = [tools.check, "casm-superopt", source]
    require(read(cert)["format"] == "hc-cert/casm-metered-pack/v5", "missing constant witness")
    call(*args, old, new, cert)
    changed = [work / "old.json", work / "new.json", work / "cert.json"]
    for mode in ("both", "old", "new", "length", "ret", "omit", "downgrade"):
        docs = [read(path) for path in (old, new, cert)]
        if mode == "downgrade":
            docs[2]["format"] = "hc-cert/casm-metered-pack/v4"
        else:
            for i in ({"old": [0], "new": [1]}.get(mode, [0, 1])):
                data = docs[i]["constant_words"]
                require(len(data) >= 2, "missing segment and return")
                if mode == "length":
                    data.append("0")
                elif mode == "ret":
                    data[0] = "0"
                elif mode == "omit":
                    del docs[i]["constant_words"]
                else:
                    data[-1] = str(int(data[-1]) + 1)
        for p, doc in zip(changed, docs, strict=True):
            p.write_text(json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n")
        require(b"rejected:" in call(*args, *changed, reject=True), f"missing rejection for {mode}")
    return 7


def check_divisions(tools, work):
    """The pinned u8 mix reduces a u16 product modulo 256."""
    work.mkdir()
    source = work / "mix.sierra.json"
    original = (CORPUS / "u8_math/program.sierra.json").read_text()
    source.write_text(original.replace("::main", "::example").replace("::mix", "::main"))
    opts = argparse.Namespace(**vars(tools))
    opts.compact_arithmetic = True
    report, bundle, verify = build(opts, source, work, must_change=True)
    require("arithmetic" in report["rewrites"], "no compact arithmetic")
    cases = [(0, 0), (0, 255), (1, 1), (1, 255), (15, 17), (16, 16), (43, 6),
             (128, 2), (254, 255), (255, 255)]
    for a, b in cases:
        pair = compare(tools.runner, source, bundle, [a, b], GAS)
        expected = [str(n) for n in ((a+b) % 256, (a-b) % 256, (a*b) % 256, a//3 + b%7)]
        digest = sha256(json.dumps(expected, separators=(",", ":")).encode()).hexdigest()
        require(pair["status"] == "success" and pair["values_sha256"] == digest
                and pair["steps"][0] > pair["steps"][1], f"failed short division on {a},{b}")
    flags = ["--meta", bundle / "base.meta.json", "--costs", work / "trusted.json", "--json"]
    short = [tools.check, "sierra-casm-arithmetic", source]
    casm, proof = bundle / "arithmetic.casm.json", bundle / "arithmetic.cert.json"
    call(*short, casm, proof, *flags)
    for mode in ("sierra-casm-complete", "sierra-casm-products"):
        call(tools.check, mode, source, casm, proof, *flags, reject=True)
    call(*short, bundle / "base.casm.json", bundle / "base.cert.json", *flags, reject=True)
    wrong = work / "edited.json"
    lemma = "HairyCairoSpec.Refine.constantDivImpl_sound"
    require(lemma in proof.read_text(), "missing constraint for biased residual")
    wrong.write_text(proof.read_text().replace(lemma, "HairyCairoSpec.Refine.rangedDivmodImpl_sound"))
    call(*short, casm, wrong, *flags, reject=True)
    # The arithmetic proof is for the exact divisor, not arbitrary positive divisors.
    changed = read(source)
    divisor = next(d for d in changed["type_declarations"]
                   if d["long_id"]["generic_id"] == "BoundedInt"
                   and d["long_id"]["generic_args"] == [{"Value": [1, [256]]}] * 2)
    divisor["long_id"]["generic_args"][0] = {"Value": [1, [255]]}
    wrong.write_text(json.dumps(changed))
    call(tools.check, "sierra-casm-arithmetic", wrong, casm, proof, *flags, reject=True)
    env = environment(tools)
    for option in ("--compact-products", None):
        cmd = [x for x in verify if x != "--compact-arithmetic"]
        call(*cmd, *([option] if option else []), env=env, reject=True)
    return len(cases), 7


def arguments(parser):
    for name in ("hc", "oracle", "check", "runner", "opt"):
        parser.add_argument(name, type=Path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    arguments(parser)
    tools = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-metered-") as tmp:
        work = Path(tmp)
        source = CORPUS / "amm_swap/program.sierra.json"
        pin = read(EDGES)["corpus/amm_swap"]
        require(pin["sierra_sha256"] == sha256_file(source), "different transition fixture")
        _, bundle, verify = build(tools, source, work, must_change=True)
        changed = compare(tools.runner, source, bundle, [], GAS)
        require(changed["steps"][1] < changed["steps"][0] and changed["gas_consumed"] is not None,
                "expected a measured step improvement and visible gas")
        edge = pin["reference"]
        budgets = sorted({0, int(changed["gas_consumed"]), edge - 1, edge, edge + 1})
        outcomes = {g: compare(tools.runner, source, bundle, [], g)["status"] for g in budgets}
        require(outcomes[0] == "entry-refusal" and outcomes[edge - 1] == "panic" and outcomes[edge] == "success",
                f"lost metered regression coverage {outcomes}")
        attacks = challenge(tools, source, work, bundle, verify)
        cases, controls = check_products(tools, work / "products")
        attacks += controls
        divisions, controls = check_divisions(tools, work / "divisions")
        attacks += controls + check_constants(tools, work / "constants")
        second = work / "entry"
        second.mkdir()
        entries = second / "entries.json"
        entries.write_text('{"0":10000}')
        _, _, check = build(tools, CORPUS / "loop_sum/program.sierra.json", second, entries=entries)
        entries.write_text('{"0":10001}')
        call(*check, env=environment(tools), reject=True)
        print(f"Metered bundles: {changed['steps']} steps, {changed['bytecode_len']} words, "
              f"unchanged gas {changed['gas_consumed']}, {len(budgets) + 1} budgets, "
              f"{cases} boundary products, {divisions} divisions, {attacks + 1} negative checks including changed entry costs")


if __name__ == "__main__":
    main()
