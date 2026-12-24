"""Run the same Starknet fixtures before and after the compiler change.

Pass the directories of the Scarb release builds. Class inputs, entry costs,
and scenario data are independent of the optimizer's certificate.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "contracts"))
from workloads import WORKLOADS, step, text  # noqa: E402
from clob_cases import workloads  # noqa: E402

PINS = [json.loads((HERE.parents[1]/"contracts"/f"{group}-repriced.json").read_bytes())["contracts"]
        for group in ("ekubo", "clob", "ecosystem")]
FIXTURES = {**WORKLOADS, **workloads(step, text)}
CLASSES = {
    "ekubo": "ekubo_Core",
    "prediction-market-clob": "clober_cairo_BookManager",
    "prediction-market-controller": "clober_cairo_Controller",
    "openzeppelin": "openzeppelin_presets_ERC20Upgradeable",
    "openzeppelin-erc721": "openzeppelin_presets_ERC721Upgradeable",
    "openzeppelin-account": "openzeppelin_presets_AccountUpgradeable",
    "golden-token": "golden_token_golden_token",
    "death-mountain-renderer": "ls2_renderer_ERC721Upgradeable",
    "vesu": "vesu_SingletonV2",
    "vesu-v2": "vesu_Pool",
    "openzeppelin-multisig": "openzeppelin_test_common_MultisigWalletMock",
    "number-guess": "number_guess_NumberGuess",
}


def call(*args, env=None):
    start = perf_counter()
    p = subprocess.run(args, capture_output=True, env=env, timeout=900)
    if p.returncode:
        raise RuntimeError(f"{args[:3]}: {p.stderr.decode()[-800:]}")
    return p.stdout, round(1000 * (perf_counter()-start), 2)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def loops(sierra):
    """Enumerate branch backedges and recursive call sites, including fixed bounds.

    Even a statically bounded loop needs a separate frame and gas proof. Scan
    its body for unrolled products, never join terms across a control edge.
    """
    lib = {x["id"]["id"]: x["long_id"] for x in sierra["libfunc_declarations"]}
    funcs = {x["entry_point"]: x["id"]["id"] for x in sierra["funcs"]}
    edges = {f: set() for f in funcs.values()}
    calls, backs = [], []
    for pc, ins in enumerate(sierra["statements"]):
        if pc in funcs:
            current = funcs[pc]
        inv = ins.get("Invocation")
        if inv is None:
            continue
        for b in inv["branches"]:
            if b["target"] != "Fallthrough" and b["target"]["Statement"] <= pc:
                backs.append([current, pc, b["target"]["Statement"]])
        op = lib[inv["libfunc_id"]["id"]]
        if op["generic_id"] in ("function_call", "coupon_call"):
            callee = op["generic_args"][0]["UserFunc"]["id"]
            edges[current].add(callee)
            calls.append([current, pc, callee])

    def reaches(start, end):
        stack, visited = [start], set()
        while stack:
            f = stack.pop()
            if f == end:
                return True
            if f not in visited:
                visited.add(f)
                stack.extend(edges[f] - visited)
        return False

    return dict(backedges=backs, recursive=[c for c in calls if reaches(c[2], c[0])])


def scan(doc):
    """Screen internal AP runs, even within metered functions excluded from rewriting.

    Upper bound for this recognizer. Count terms without requiring distinct
    pairs. Hints, indirect accesses and control transfers end a run.
    """
    entries = {f["entry"]: f["name"] for f in doc["functions"]}
    largest, possible, regions, backedges = 0, [], 0, 0
    where, stack = None, []
    for ins in doc["instructions"]:
        pc = ins["pc"]
        if pc in entries:
            fn = entries[pc]
            stack = []
        body = ins["body"]
        branch = body.get("Jnz", {}).get("jump_offset", body.get("Jump", {}).get("target", {}))
        if branch.get("Immediate", "").startswith("-"):
            backedges += 1
        a = body.get("AssertEq", {})
        if (ins["hints"] or not ins["inc_ap"] or
                a.get("a") != {"register": "AP", "offset": 0}):
            stack = []
            continue
        if not stack:
            regions += 1

        def size(c):
            j = c.get("offset", 0)
            return stack[j] if c.get("register") == "AP" and -len(stack) <= j < 0 else 0

        rhs = a["b"]
        op = rhs.get("BinOp", {})
        left, right = op.get("a", {}), op.get("b", {}).get("Deref", {})
        count = size(rhs.get("Deref", {}))
        if op.get("op") == "Mul" and left.get("register") == right.get("register") == "FP":
            count = 1
        if op.get("op") == "Add" and size(left) and size(right):
            count = min(129, size(left) + size(right))
        stack.append(count)
        if count > largest:
            largest, where = count, [fn, pc]
        if count in (4, 8, 16, 32, 64, 128):
            possible.append([fn, pc, count])
    return dict(functions=len(entries), runs=regions, backedges=backedges, largest_row=largest,
                location=where, possible_rows=possible, field="felt252", layout="FP pairs, fresh AP sums",
                reason="metered, no gas proof")


def execute(args, path, name, tmp):
    src, entry, stock, costs, scenario = [tmp / x for x in
                                         ("input.sierra.json", "input.entries.json", "stock", "costs", "scenario")]
    call(args.oracle, "class-inputs", path, "-o", tmp)
    call(args.oracle, "class-casm", path, "-o", stock)
    call(args.oracle, "gas-costs", src, "--entry-costs", entry, "-o", costs)
    scenario.write_text(json.dumps({"calls": FIXTURES[name][1]}, sort_keys=True))
    run = [args.vm, "contract", src, "--class", path, "--entry-costs", entry, "--stock", stock,
           "--scenario", scenario]
    flags = ["--sierra", "--preserve-gas", "--costs", costs, "--entry-costs", entry]
    result = dict(name=name, sierra=sha(src), scenario=sha(scenario))
    pin = next(group[name] for group in PINS if name in group)
    if sha(src) != pin["sierra_sha256"] or sha(entry) != pin["entries_sha256"]:
        raise ValueError(f"unexpected class inputs for {name}")
    result["entries"] = sha(entry)
    result["loops"] = loops(json.loads(src.read_bytes()))
    traces = []
    for version, compiler, checker in (("before", args.before, args.old_check),
                                       ("after", args.after, args.check)):
        out = tmp / version
        # Enforce the gas boundary. A metered call to the unmetered proposer is a failure.
        env = dict(os.environ, HC_CHECK=str(checker), HC_OPT="/disabled/metered")
        data, build = call(compiler, "optimize", "--json", src, "-o", out, *flags, env=env)
        replay, verify = call(compiler, "verify", "--json", out, "--against", src, *flags, env=env)
        report = json.loads(data)
        if report != json.loads(replay) or report["lowering"]["base"] != "complete":
            raise RuntimeError("incomplete bundle")
        raw, runtime = call(*run, "--casm", out/"output.ir.json")
        trace = json.loads(raw)
        traces.append(trace)
        if len(trace["calls"]) != len(FIXTURES[name][1]):
            raise RuntimeError("truncated scenario")
        result[version] = dict(build_ms=build, verify_ms=verify, paired_vm_ms=runtime,
                               passes=report["rewrites"], casm=sha(out/"output.casm.json"),
                               steps=sum(c["steps"][1] for c in trace["calls"]),
                               words=trace["candidate_words"])
        if version == "after":
            result["scan"] = scan(json.loads((out/"base.ir.json").read_bytes()))
    if traces[0] != traces[1] or result["before"]["casm"] != result["after"]["casm"]:
        raise RuntimeError(f"metered behavior changed: {name}")
    calls = traces[0]["calls"]
    result.update(calls=len(calls), successes=sum(c["status"] == "success" for c in calls),
                  upstream_steps=sum(c["steps"][0] for c in calls), upstream_words=traces[0]["stock_words"],
                  gas=sum(c["gas_consumed"] for c in calls), holes=sum(c["memory_holes"][1] for c in calls),
                  trace_sha256=hashlib.sha256(json.dumps(calls, sort_keys=True).encode()).hexdigest())
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--before", required=True)
    parser.add_argument("--old-check", required=True)
    parser.add_argument("--after", default="hc")
    parser.add_argument("--check", default=os.getenv("HC_CHECK", "hc-check"))
    parser.add_argument("--oracle", default="hc-oracle")
    parser.add_argument("--vm", default="o2-run")
    parser.add_argument("--only", action="append", choices=CLASSES)
    parser.add_argument("classes", type=Path, nargs="+")
    opts = parser.parse_args()
    if opts.only and len(set(opts.only)) != len(opts.only):
        parser.error("repeated class name")
    for name in opts.only or CLASSES:
        paths = [p / (CLASSES[name]+".contract_class.json") for p in opts.classes]
        files = [p for p in paths if p.is_file()]
        if len(files) != 1:
            parser.error(f"expected one {name} class, found {len(files)}. Use --only for a subset.")
        path, = files
        with TemporaryDirectory() as root:
            print(json.dumps(execute(opts, path, name, Path(root)/"inputs")), flush=True)
