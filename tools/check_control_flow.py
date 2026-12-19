"""Replay Quint control-flow traces on both pinned Sierra v1 programs in Lean."""
from __future__ import annotations

import argparse
from copy import deepcopy
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import ocaml_execution  # noqa: E402

HERE = ROOT / "conformance/control-flow"
QUINT, SEED, SAMPLES, STEPS = "0.35.0", 97, 96, 31
PROFILE, PRIME = "2.22.0", 2**251 + 17 * 2**192 + 1
KINDS = ("native", "upstream")
PINS = {
    "flow.cairo": "a11341efdea060c85e65a15ed0acc7ce699858ad1170eaf9fa11b9003f85ab5f",
    "flow.qnt": "b6b716bfca4ac4290dd906a7c159054f11354f599e39f95668f47190a9b993a6",
    "certificate.json": "578a6f900889bfdf1bc8a5d4e22a2360e04624f275870ff2fcae3108b95f4ee7",
    "native.sierra.json": "41700892f68ada14cb1614504cdb1938229db90d7c16f085892a4e358266d526",
    "native.casm.json": "d8ef8587c7740cf15ca6b33c0a5e49fa635e724d2c488f28f3917dd292543876",
    "upstream.sierra.json": "7285bcf2afd5e1d89fe4d028e763e4116a22e840734724a56ca592cc441a14f6",
    "upstream.casm.json": "35d0240ee20c0f453c357366f8ef884092e6cd7b1e7ec14b6db380ae91cbfd8a",
    "traces.json": "94528cdf1e35efb38ec4f2992df37ee2d60246abc1414ac684cd886c3d772619",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def invoke(*args, env=None):
    return subprocess.check_output(args, env=env, text=True, timeout=90)


def verify_file(path, name):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == PINS[name], f"changed {name}")
    return raw


def load(name):
    return json.loads(verify_file(HERE / name, name))


def sparse(slots):
    require(len(slots) == 10 and all(-1 <= n < PRIME for n in slots), "invalid value slots")
    return [[i, n] for i, n in enumerate(slots) if n >= 0]


def project(states):
    first, last = states[0], states[-1]
    inputs = [first["x"], first["y"]]
    result = last["machine"]["answer"]
    require(len(states) == STEPS+1 and 0 <= result < PRIME and last["arm"] == 0
            and last["machine"] == dict(legal=True, pc=26, answer=result, live=[-1]*10,
                                        saved=[-1]*10, resume=0, dest=0), "incomplete Quint path")
    steps = []
    for s in states[:-1]:
        m = s["machine"]
        require(m["legal"] and m["answer"] == -1 and [s["x"], s["y"]] == inputs,
                "Quint legality, input or answer drift")
        steps.append(dict(pc=m["pc"], arm=s["arm"], live=sparse(m["live"]),
                          saved=sparse(m["saved"]), resume=m["resume"], dest=m["dest"]))
    return dict(inputs=inputs, states=steps, answer=result)


def generate(quint, work):
    require(invoke(quint, "--version").strip() == QUINT, "wrong Quint version")
    model = HERE / "flow.qnt"
    invoke(quint, "typecheck", model)
    invoke(quint, "run", model, "--backend=typescript", f"--seed={SEED}", "--invariant=safe",
           f"--max-samples={SAMPLES}", f"--n-traces={SAMPLES}", f"--max-steps={STEPS}",
           "--out-itf", work / "path{seq}.json", "--verbosity=0")
    distinct = {}
    for i in range(SAMPLES):
        doc = json.loads((work / f"path{i}.json").read_bytes(),
                         object_hook=lambda d: int(d["#bigint"]) if set(d) == {"#bigint"} else d)
        require(doc["#meta"]["status"] == "ok", "failed Quint run")
        path = project(doc["states"])
        key = tuple(path["inputs"])
        require(distinct.setdefault(key, path) == path, "nondeterministic duplicate")
    return [distinct[k] for k in sorted(distinct)]


def coverage(paths):
    grid = product((0, 1, 17, PRIME-1), (0, 1, PRIME-8, PRIME-1))
    require([tuple(p["inputs"]) for p in paths] == list(grid), "input grid")
    arms, statements, joins = set(), set(), set()
    for path in paths:
        rows = path["states"]
        pcs = [r["pc"] for r in rows]
        require(len(rows) == STEPS and pcs.count(11) == pcs.count(14) == 2 and pcs[-1] == 25,
                "missing join or return")
        statements.update(pcs)
        arms.add(tuple(r["arm"] for r in rows if r["pc"] == 0))
        joins.update((pcs[i-1], r["resume"]) for i, r in enumerate(rows) if r["pc"] == 11)
    require(arms == set(product(range(2), repeat=2)) and statements == set(range(26))
            and joins == set(product((5, 10), (19, 23))), "missing branch pair, statement or join")


def check_layout(casm, cert):
    starts = [s["pc"] for s in cert["statements"]]
    require(len(starts) == 26 and starts[0] == 0 and starts == sorted(starts)
            and cert["code_size"] == len(casm["bytecode"]), "unexpected layout")
    ends = starts[1:] + [cert["code_size"]]
    spans = [(a, b-a) for a, b in zip(starts, ends, strict=True) if b > a]
    require(spans == [(i["pc"], i["size"]) for i in casm["instructions"]],
            "projection requires one instruction per nonempty statement")


def typed(args, sierra, casm, certificate):
    report = json.loads(invoke(args.check, "sierra-casm-typed", sierra, casm, certificate, "--no-gas", "--json"))
    backend = report["backend"]
    require(report["format"] == "hc-check/sierra-casm-typed/v1" and report["functions"] == 2
            and report["scope"] == "all-functions-typed" and report["production"] is False
            and report["sierra"] == "total-unique-on-admissible-inputs"
            and report["casm"] == "conditional-on-Automatic.Run"
            and report["upstream"] == "cairo-lang-" + PROFILE and backend["mode"] == "unmetered"
            and backend["kernel"] is True and backend["scope"] == "complete"
            and backend["proof_scopes"] == {}, "unexpected typed receipt")
    for scope, path in (("sierra", sierra), ("casm", casm), ("certificate", certificate)):
        require(backend[scope + "_sha256"] == sha256(path.read_bytes()).hexdigest(), "receipt binding")
    return report


def build(args, work):
    require(invoke(args.runner, "--version").strip() == "o2-run " + PROFILE
            and invoke(args.oracle, "version").strip() == "cairo-lang " + PROFILE, "wrong profile")
    source = HERE / "flow.cairo"
    for kind in KINDS:
        sierra, casm = [work / f"{kind}.{part}.json" for part in ("sierra", "casm")]
        cert = work / f"{kind}.cert.json"
        if kind == "native":
            ir = work / "native.ir"
            invoke(args.hc, "compile-cairo", source, "-o", sierra, "--frontend", "native",
                   "--target-cairo", PROFILE, "--no-gas", "--o2-ir", ir, "--casm", casm,
                   "--cert-v1", cert, "--require-complete", "--require-typed", "--receipt", work / "receipt.json",
                   env=dict(os.environ, HC_HS=str(args.hs.resolve()), HC_CHECK=str(args.check.resolve()),
                            HC_ORACLE="/unavailable/oracle"))
            replay = work / "reassembled.json"
            invoke(args.runner, "artifact", ir, "-o", replay)
            require(json.loads(replay.read_bytes()) == json.loads(casm.read_bytes()), "changed native VM image")
        else:
            invoke(args.oracle, "compile", source, "--no-gas", "-o", sierra)
            invoke(args.oracle, "casm", sierra, "--no-gas", "-o", casm)
            invoke(args.oracle, "cert", sierra, "--claims", "registry", "-o", cert)
        verify_file(sierra, sierra.name)
        verify_file(casm, casm.name)
        verify_file(cert, "certificate.json")
        report = typed(args, sierra, casm, cert)
        if kind == "native":
            require(report == json.loads((work / "receipt.json").read_bytes()), "different replayed receipt")


def observe(args, work, path):
    flags = [flag for n in path["inputs"] for flag in ("--arg", str(n))]
    stock = json.loads(invoke(args.oracle, "run", work / "upstream.sierra.json", "--trace", "--no-gas", *flags))
    local = json.loads(invoke(args.runner, "run", work / "native.sierra.json",
                              "--casm", work / "native.ir", *flags))
    resources = stock["resources"]
    require(stock["status"] == local["status"] == "success" and not local["gas"]
            and len(stock["values"]) == len(local["values"]) == 1, "unexpected VM return")
    require(resources["steps"] == len(stock["pcs"]) and
            all(resources[k] == local[k] for k in ("steps", "builtins", "memory_holes", "bytecode_len")),
            "VM resource difference")
    return dict(inputs=path["inputs"], native=int(local["values"][0]), upstream=int(stock["values"][0]),
                pcs=stock["pcs"], resources=resources)


def invalid_programs(program):
    """Check typing independently of the machine code and of the taken arm."""
    def edit(pc, change, at, reason):
        p = deepcopy(program)
        stmt = p["statements"][pc]
        change(stmt.get("Invocation", stmt))
        require(p != program, "vacuous Sierra mutation")
        return dict(program=p, expected=f"statement {at}: {reason}")

    def arg(position, var):
        return lambda op: op["args"][position].update(id=var)

    def result(position, var):
        return lambda op: op["branches"][0]["results"][position].update(id=var)

    yield edit(3, arg(1, 1), 3, "reused argument")
    yield edit(16, result(1, 1), 16, "branch result variable repeated or already live")
    yield edit(18, result(0, 1), 18, "call binding conflict")
    yield edit(18, arg(0, 7), 18, "incorrect call arguments")
    yield edit(18, lambda op: op["branches"][0].update(results=[]), 18, "call result count")
    yield edit(19, arg(0, 0), 19, "incorrect inputs for store_temp")
    yield edit(25, lambda op: op.update(Return=[]), 25, "live or repeated return binding")
    yield edit(14, lambda op: op["Return"].append({"id": 9}), 14, "live or repeated return binding")
    yield edit(0, lambda op: op["branches"].pop(), 0, "incorrect branch count")
    # Both helper calls take arm zero at inputs (0,0). The remaining edits
    # are in the nonzero arm, including an inconsistent binding at its join.
    yield edit(0, lambda op: op["branches"][1].update(target={"Statement": 26}), 26, "missing statement")
    yield edit(7, arg(0, 0), 7, "incorrect inputs for drop")
    yield edit(10, result(0, 7), 12, "incorrect inputs for felt252_add")


def changed_arithmetic(program):
    # Same arity and type. The zero arm now computes y*1 instead of y+1.
    other = deepcopy(program)
    other["statements"][3]["Invocation"]["libfunc_id"] = program["statements"][9]["Invocation"]["libfunc_id"]
    require(other != program, "vacuous operation change")
    return other


def caller_rows(entry):
    return [dict(pc=entry+offset, size=size, hints=[])
            for offset, size in [(0, 2), (2, 2), (4, 2), (6, 1)]]


def ocaml_run(vm, directory, code, entry, instructions, steps, populated):
    directory.mkdir()
    blob = json.dumps(dict(bytecode=list(map(str, code)), instructions=instructions)).encode()
    program = ocaml_execution.envelope(blob)
    program["identifiers"]["__main__.main"]["pc"] = entry
    (directory / "program.json").write_text(json.dumps(program), encoding="utf-8")
    subprocess.run([vm, "--trace_file", "trace", "--memory_file", "memory",
                    "--layout", "plain", "program.json"],
                   cwd=directory, stdout=subprocess.PIPE, check=True, timeout=20)
    trace, image = directory / "trace", directory / "memory"
    require(trace.stat().st_size == 24*steps, "OCaml trace length")
    require(image.stat().st_size == 40*populated, "OCaml memory size")
    registers = tuple((pc, ap, fp) for ap, fp, pc in struct.iter_unpack("<QQQ", trace.read_bytes()))
    memory = [0] * (populated + 1)
    seen = set()
    for address, raw in struct.iter_unpack("<Q32s", image.read_bytes()):
        n = int.from_bytes(raw, "little")
        require(0 < address < len(memory) and address not in seen and n < PRIME, "OCaml memory cell")
        memory[address] = n
        seen.add(address)
    require(len(seen) == populated, "missing OCaml memory cell")
    return registers, memory


def external_run(vm, run_image, directory, kind, casm, cert, path):
    """Append a closed caller. Every original code offset remains unchanged."""
    entry = len(casm["bytecode"])
    target = cert["functions"][1]["entry_pc"]
    require(entry == 21 and target == 11, "unexpected control-flow entry")
    x, y = path["inputs"]
    push, call = 5189976364521848832, 1226245742482522112
    caller = [push, x, push, y, call, target - (entry+4), ocaml_execution.RET]
    # External VMs accept relocated felt words. Lean compares the original
    # signed CASM with this image using Loaded and Felt.ofInt.
    code = tuple(int(w) % PRIME for w in [*casm["bytecode"], *caller])
    steps = len(path["pcs"]) + 4
    if run_image is None:
        registers, memory = ocaml_run(vm, directory, code, entry, casm["instructions"] + caller_rows(entry),
                                      steps, 47)
    else:
        registers, memory = run_image(code, entry)
    registers, memory = tuple(map(tuple, registers)), tuple(memory)
    require(len(registers) == steps and all(
        len(row) == 3 and all(type(n) is int and 0 < n < 2**64 for n in row)
        for row in registers), "invalid external register trace")
    require(len(memory) == 48 and memory[0] == 0 and memory[1:29] == code
            and all(type(n) is int and 0 <= n < PRIME for n in memory), "invalid external memory")
    return dict(kind=kind, bytecode=code, entry=entry, inputs=(x, y), registers=registers, memory=memory)


def main(compare=None, argv=None, *, run_image=None):
    """Supply run_image(code, entry) -> (registers, memory) or --ocaml.

    compare(**run) receives each checked trace, including the final RET.
    Registers are relocated (pc, ap, fp) tuples. Memory begins at address 0.
    """
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quint", type=Path, help="typecheck the model and reproduce the ITF projections")
    parser.add_argument("--ocaml", type=Path, help="execute both images with an independent OCaml VM")
    for name in ("hc", "hs", "oracle", "check", "runner"):
        parser.add_argument(f"--{name}", type=Path)
    args = parser.parse_args(argv)
    if args.ocaml and run_image is not None:
        parser.error("supply only one of --ocaml and run_image")
    external = bool(args.ocaml) or run_image is not None
    if compare is not None and not external:
        parser.error("a VM comparison callback requires --ocaml or run_image")
    live = args.hc, args.hs, args.oracle, args.check, args.runner
    if any(live) and not all(live):
        parser.error("supply --hc, --hs, --oracle, --check and --runner together")
    for name in ("flow.cairo", "flow.qnt"):
        verify_file(HERE / name, name)
    data = load("traces.json")
    require(data["format"] == "hc-flow/v1" and data["quint"] == QUINT and data["seed"] == SEED
            and data["profile"] == PROFILE and data["model"] == PINS["flow.qnt"]
            and data["source"] == PINS["flow.cairo"], "stale trace recording")
    paths = data["paths"]
    coverage(paths)
    cert = load("certificate.json")
    bundles = []
    for kind in KINDS:
        sierra, casm = load(kind + ".sierra.json"), load(kind + ".casm.json")
        require(sierra["version"] == 1, "expected v1 Sierra")
        check_layout(casm, cert)
        bundles.append(dict(sierra=sierra, casm=casm, controls=list(invalid_programs(sierra)), witnesses=[],
                            alternate=changed_arithmetic(sierra)))
    for key in ("bytecode", "instructions"):
        require(bundles[0]["casm"][key] == bundles[1]["casm"][key], f"CASM {key} drift")
    scratch = None
    if args.ocaml:
        args.ocaml = args.ocaml.resolve(strict=True)
        require(invoke(args.ocaml, "--version").strip() == "cairo-vm-cli 4.0.0 (OxCairo 0.1.0)",
                "unexpected OCaml VM version")
    if external:
        scratch = ROOT / "build"
        scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="hc-flow-", dir=scratch) as temp:
        work = Path(temp)
        if args.quint:
            require(generate(args.quint, work) == paths, "changed ITF paths")
        observed = data["vm"]
        if args.runner:
            build(args, work)
            observed = [observe(args, work, p) for p in paths]
        trials = []
        for path, outcome in zip(paths, observed, strict=True):
            require(path["inputs"] == outcome["inputs"], "different VM input")
            trials.append(dict(path, native=outcome["native"], upstream=outcome["upstream"], pcs=outcome["pcs"]))
        runs = []
        if external:
            for kind, bundle in zip(KINDS, bundles, strict=True):
                for i, trial in enumerate(trials):
                    run = external_run(args.ocaml, run_image, work / f"{kind}-{i}", kind,
                                       bundle["casm"], cert, trial)
                    runs.append(run)
                    rows = [dict(pc=pc, ap=ap, fp=fp) for pc, ap, fp in run["registers"]]
                    bundle["witnesses"].append(dict(registers=rows, memory=run["memory"]))
        payload = work / "cases.json"
        payload.write_text(json.dumps(dict(certificate=cert, bundles=bundles, paths=trials,
                                           external=external), separators=(",", ":")))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                        ROOT / "tools/check_control_flow.lean", payload],
                       cwd=ROOT / "checker", check=True, timeout=90)
        require(observed == data["vm"], "changed VM observations")
        if compare is not None:
            for run in runs:
                compare(**run)
    mode = "live" if args.runner else "recorded"
    count = sum(len(p["pcs"]) for p in observed)
    print(f"{len(paths)} {mode} VM pairs, all four branch pairs, {len(paths)*2} calls and joins, "
          f"{STEPS*len(paths)} Sierra steps per compiler and {count} upstream instruction PCs.")
    if external:
        engine = "OCaml" if args.ocaml else "External VM"
        print(f"{engine} ran {len(runs)} wrapped programs with {sum(len(r['registers']) for r in runs)} "
              f"register rows including {count*2} original program instructions.")
    return len(runs)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(f"[OBL-CONTROL-FLOW] {error}")
