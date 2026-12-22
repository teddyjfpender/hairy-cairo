"""Check the class theorem on a small contract with storage, events and execution information.

The contract is compiled from source by the pinned upstream front end, and from Sierra to CASM by hc
with both backends. tools/check_contract_class.lean then runs `Starknet.certify`, which must accept
the class and refuse every changed one. It also replays finished runs of the testing host of
cairo-lang-runner 2.22.0, so that the premises of the theorem are met at frames with gas.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from starknet_host_script import require, strings, text  # noqa: E402

FOLDER = ROOT / "conformance/contract-class"
UNIT = FOLDER / "ledger.cairo"
# Contracts outside the theorem, and what the check must say.
OUTSIDE = (("loop_after_call", r"HOST-TYPE: .*withdraw_gas on a counter that came back from a system call"),
           ("keccak", r"HOST-CLASS: a system call that the host model does not have"))
GAS = 10_000_000
NAMES = ("total", "add", "who")


def put(path, value):
    path.write_text(json.dumps(value))
    return str(path)


def call(*command):
    done = subprocess.run(list(map(str, command)), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    require(done.returncode == 0, f"{Path(command[0]).name} {command[1]} failed: {done.stderr[-600:]}")
    return done.stdout


def compile_class(args, source, work):
    """The files of one class, and its entry points as (selector, function, offset)."""
    work.mkdir()
    artifact, compiled, parts = work / "class.json", work / "compiled.json", work / "parts"
    artifact.write_text(call(args.runner, "class", source))
    call(args.oracle, "class-casm", artifact, "-o", compiled)
    call(args.oracle, "class-inputs", artifact, "-o", parts)
    sierra, entries = parts / "input.sierra.json", parts / "input.entries.json"
    files = dict(sierra=str(sierra), **{k: str(work / f"{k}.json") for k in ("casm", "cert", "costs")})
    call(args.oracle, "gas-costs", "--entry-costs", entries, sierra, "-o", files["costs"])
    call(args.hc, "compile", "--entry-costs", entries, "--claims", "registry", "--require-complete", "--costs", files["costs"],
         "--receipt", work / "receipt.json", "--cert-v1", files["cert"], "--gas-meta", work / "meta.json", "-o", files["casm"], sierra)
    functions = json.loads(artifact.read_text())["entry_points_by_type"]
    offsets = json.loads(compiled.read_text())["entry_points_by_type"]

    def rows(kind):
        where = {int(x["selector"], 16): x["offset"] for x in offsets[kind]}
        return [[str(int(x["selector"], 16)), x["function_idx"], where[int(x["selector"], 16)]] for x in functions[kind]]
    return dict(files, external=rows("EXTERNAL"), constructor=rows("CONSTRUCTOR")), artifact


def words_with(bytecode, value):
    at = [k for k, w in enumerate(bytecode) if int(w) == value]
    require(at, f"no word {value} in the code")
    return at


def forged_code(job, work, step):
    """Changes of the compiled code, each with a name: the system calls, and one word in `step`."""
    clean = json.loads(Path(job["casm"]).read_text())
    code = clean["bytecode"]
    storage = re.search(r"storage_base_address_const<(\d+)>", Path(job["listing"]).read_text())
    require(storage, "no storage address")
    out = []

    def change(name, at, value):
        forged = copy.deepcopy(clean)
        forged["bytecode"][at] = str(value) if isinstance(code[at], str) else value
        out.append((name, dict(job, casm=put(work / f"casm{len(out)}.json", forged))))
    for name in ("StorageRead", "StorageWrite", "EmitEvent", "GetExecutionInfo"):
        for at in words_with(code, int(text(name))):
            change(f"selector of {name} at {at}", at, int(text("GetBlockHash")))
    for at in words_with(code, int(storage[1])):
        change(f"storage address at {at}", at, int(storage[1]) + 1)
    # Move each instruction operand: request cells, the pointer after a record, gas and results.
    starts = [i["pc"] for i in clean["instructions"]]
    for at in starts[::step]:
        for name, bit in (("destination", 0), ("first operand", 16), ("second operand", 32)):
            change(f"{name} of the instruction at {at}", at, int(code[at]) + (1 << bit))
    immediates = [k for k in range(len(code)) if k not in set(starts)]
    for at in immediates[::step]:
        change(f"immediate at {at}", at, int(code[at]) + 1)
    return out


def forged_class(job, work):
    """Changes of the other inputs."""
    first, second, *rest = job["external"]
    swapped = [[first[0], first[1], second[2]], [second[0], second[1], first[2]], *rest]
    out = [("two entry points swapped", dict(job, external=swapped)),
           ("an entry point that is another function", dict(job, external=[[first[0], second[1], first[2]], second, *rest])),
           ("an entry point inside a function", dict(job, external=[[first[0], first[1], first[2] + 2], second, *rest])),
           ("an internal function as entry point", dict(job, external=[[first[0], 4, first[2]], second, *rest]))]
    sierra = json.loads(Path(job["sierra"]).read_text())
    raw = json.dumps(sierra)
    for name, word in (("address", re.search(r"storage_base_address_const<(\d+)>", Path(job["listing"]).read_text())[1]),
                       ("event selector", str(job["event"]))):
        # Constants are lists of 32-bit words, lowest first.
        value, digits = int(word), []
        while value:
            value, d = divmod(value, 2**32)
            digits.append(d)
        old = json.dumps(digits)
        require(old in raw, f"no {name} in the Sierra program")
        new = json.dumps([digits[0] ^ 1, *digits[1:]])
        path = work / f"sierra-{name.replace(' ', '-')}.json"
        path.write_text(raw.replace(old, new))
        out.append((f"Sierra with another {name}", dict(job, sierra=str(path))))
    costs = Path(job["costs"]).read_text()
    entry = re.search(r"10000", costs)
    require(entry, "no entry charge in the costs")
    path = work / "costs-entry.json"
    path.write_text(costs.replace("10000", "9900"))
    out.append(("another entry charge", dict(job, costs=str(path))))
    return out


def runs(args, artifact, job, work):
    """Finished runs of every entry point, also with too little gas and with wrong calldata."""
    selectors = dict(zip(NAMES, json.loads(call(args.runner, "selectors", *NAMES)), strict=True))
    table = {r[0]: r for r in job["external"]}
    table["constructor"] = job["constructor"][0]
    plan = [("constructor", [7], GAS), ("total", [], GAS), ("add", [35], GAS), ("who", [], GAS), ("total", [], GAS),
            ("add", [], GAS), ("total", [1], GAS), ("add", [5], 25_000), ("who", [], 10_500)]
    steps = [dict(address="77", caller="12", entry=selectors.get(n, n), calldata=strings(d), gas=g, memory=True) for n, d, g in plan]
    spec = dict(tx={}, blocks=[], steps=steps, watch=dict(addresses=["77"], keys=[]))
    # An entry point is only a name here. No contract is called, so the class table stays empty.
    path = put(work / "scenario.json", dict(classes=[], episodes=[spec]))
    seen = json.loads(call(args.runner, "run", artifact, path))[0]["steps"]
    out = []
    for (name, data, gas), step, row in zip(plan, steps, seen, strict=True):
        _, function, offset = table[step["entry"]]
        kind = "constructor" if name == "constructor" else "external"
        out.append((f"{name}({', '.join(map(str, data))}) with gas {gas}", dict(
            job, run=dict(row, kind=kind, function=function, offset=offset, caller="12", address="77", calldata=strings(data), gas=str(gas)))))
    return out, seen


def lean(jobs, work, name):
    """The answers of Lean, in the order of the jobs."""
    width = int(os.environ.get("HC_CHECK_JOBS", 2))

    def part(k):
        path = put(work / f"{name}{k}.json", [j for _, j in jobs[k::width]])
        done = subprocess.run(["lake", "env", "lean", "--run", ROOT / "tools/check_contract_class.lean", path], cwd=ROOT / "checker",
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(done.returncode == 0, f"Lean failed: {done.stdout[-800:]}")
        rows = [json.loads(line) for line in done.stdout.splitlines()]
        require(len(rows) == len(jobs[k::width]), "Lean lost a job")
        return rows
    out = [None] * len(jobs)
    with ThreadPoolExecutor(width) as pool:
        for k, rows in enumerate(pool.map(part, range(width))):
            out[k::width] = rows
    return [(n, r) for (n, _), r in zip(jobs, out, strict=True)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    release = ROOT / "rs/target/release"
    parser.add_argument("--hc", type=Path, default=release / "hc")
    parser.add_argument("--oracle", type=Path, default=release / "hc-oracle")
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/host-run")
    parser.add_argument("--hs", type=Path, required=True, help="the independent backend")
    parser.add_argument("--every-word", action="store_true", help="change every word of the code, not a sample")
    args = parser.parse_args()
    os.environ.setdefault("HC_CORELIB", str(Path.home() / ".cache/hairy-cairo/cairo-2.22.0/corelib/src"))
    os.environ.update(HC_HS=str(args.hs.resolve()), HC_CHECK=str(ROOT / "checker/.lake/build/bin/hc-check"),
                      HC_ORACLE=str(args.oracle))
    subprocess.run(["lake", "build", "--wfail", "HairyCairoChecker.Starknet.Witness"], cwd=ROOT / "checker", check=True)
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        job, artifact = compile_class(args, UNIT, work / "ledger")
        job["listing"] = str(work / "ledger.sierra")
        Path(job["listing"]).write_text(call(args.hc, "sierra-text", job["sierra"]))
        job["event"] = json.loads(call(args.runner, "selectors", "Added"))[0]
        (_, clean), = lean([("ledger", job)], work, "clean")
        require(clean["ok"], f"the class is refused: {clean.get('reason')}")
        require(clean["entries"] == 4, "an entry point is missing")
        print(f"certified: {clean['entries']} entry points, {clean['statements']} statements", flush=True)
        jobs = [(n, compile_class(args, FOLDER / f"{n}.cairo", work / n)[0]) for n, _ in OUTSIDE]
        for (name, reason), (_, row) in zip(OUTSIDE, lean(jobs, work, "outside"), strict=True):
            require(not row["ok"] and re.match(reason, row["reason"]), f"{name}: expected {reason!r}, got {row}")
            print(f"outside the theorem: {name}: {row['reason']}", flush=True)
        # Runs before forgeries: they show that the theorem is not about nothing.
        jobs, seen = runs(args, artifact, job, work)
        met = {c[0] for row in seen for c in row["calls"]}
        require(met >= {"StorageRead", "StorageWrite", "EmitEvent", "GetExecutionInfo"}, "a system call is not exercised")
        require({row["ending"] for row in seen} == {"returned", "panicked"}, "an ending is not exercised")
        for name, row in lean(jobs, work, "runs"):
            require(row["ok"], f"run {name}: {row.get('reason')}")
            print(f"run {name}: {row['calls']} calls, changed cells: {row['refused']} refused, {row['other']} seen as other calls", flush=True)
        forged = forged_class(job, work) + forged_code(job, work, 1 if args.every_word else 12)
        reasons = {}
        for name, row in lean(forged, work, "forged"):
            require(not row["ok"], f"accepted: {name}")
            # The kernel compares certificates without a rule id. Every other reason has one.
            rule = re.match(r"(OBL|HOST)(-[A-Z0-9]+)+|statement \d+: certificate", row["reason"])
            require(rule, f"{name}: refused for no rule but {row['reason']!r}")
            rule = "certificate" if rule[0].startswith("statement") else rule[0]
            reasons[rule] = reasons.get(rule, 0) + 1
        print(f"refused {len(forged)} changed classes:", ", ".join(f"{k} {v}" for k, v in sorted(reasons.items())))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(f"[OBL-CONTRACT-CLASS] {error}")
