"""Check the class theorem on two small contracts, and optionally on contracts of a user.

`ledger` has storage, events and execution information. `balances` adds storage maps, hashes, bit
operations and builtin prices. Each is compiled from source by the pinned upstream front end, and from Sierra to CASM by hc
with both backends. tools/check_contract_class.lean then runs `Starknet.certify`, which must accept
the class and refuse every changed one. It also replays finished runs of the testing host of
cairo-lang-runner 2.22.0, so that the premises of the theorem are met at frames with gas. Six calls in one
memory meet the premises of `Certified.sound_in_chain` too, with a calling program of ours.

With `--class` the tool prints what `hc-check finished-calls` says about each entry point of contract class
artifacts instead. A refusal is then a result and not an error. `--scenario` also replays finished runs of a class, and says
for which entry points a run was shown. `--erc20` does this for the pinned OpenZeppelin ERC20 class and
compares with conformance/contract-class/erc20.json: which entry points are accepted, why the others
are refused, and a successful run of each accepted one.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
from hashlib import sha256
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
TOKEN = FOLDER / "erc20.json"
# Contracts outside the theorem, and what the check must say.
OUTSIDE = (("loop_after_call", r"HOST-TYPE: .*withdraw_gas on a counter that has no known bound"),
           ("keccak", r"HOST-CLASS: a system call that the host model does not have"),
           ("wide_mask", r"HOST-TYPE: .*incorrect inputs for struct_construct"))
GAS = 10_000_000
PRIME = 2**251 + 17 * 2**192 + 1
NAMES = ("total", "add", "who")
MOVES = ("balance_of", "transfer", "digest", "mask")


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
    artifact.write_text(call(args.runner, "class", source) if source.suffix == ".cairo" else source.read_text())
    call(args.oracle, "class-casm", artifact, "-o", compiled)
    call(args.oracle, "class-inputs", artifact, "-o", parts)
    sierra, entries = parts / "input.sierra.json", parts / "input.entries.json"
    files = dict(sierra=str(sierra), **{k: str(work / f"{k}.json") for k in ("casm", "cert", "costs")})
    call(args.oracle, "gas-costs", "--entry-costs", entries, sierra, "-o", files["costs"])
    call(args.hc, "compile", "--entry-costs", entries, "--claims", "registry", "--require-complete", "--costs", files["costs"],
         "--receipt", work / "receipt.json", "--cert-v1", files["cert"], "--gas-meta", work / "meta.json", "-o", files["casm"], sierra)
    functions = json.loads(artifact.read_text())["entry_points_by_type"]
    stock = json.loads(compiled.read_text())
    offsets = stock["entry_points_by_type"]
    # The certified code is that of hc. Say whether upstream's compiler gives the same words.
    ours = json.loads(Path(files["casm"]).read_text())["bytecode"]
    same = [int(w) % PRIME for w in ours] == [int(w, 16) for w in stock["bytecode"]]

    def rows(kind):
        where = {int(x["selector"], 16): x["offset"] for x in offsets[kind]}
        return [[str(int(x["selector"], 16)), x["function_idx"], where[int(x["selector"], 16)]] for x in functions[kind]]
    return dict(files, external=rows("EXTERNAL"), constructor=rows("CONSTRUCTOR"), l1_handler=rows("L1_HANDLER"),
                upstream_code=same), artifact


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


def renamed(job, work, name, change):
    """The class with a changed Sierra program."""
    sierra = json.loads(Path(job["sierra"]).read_text())
    change(sierra)
    return dict(job, sierra=put(work / f"sierra-{name}.json", sierra))


def result_type(sierra):
    """The arguments of the declaration of the result type of the entry points."""
    last = sierra["funcs"][0]["signature"]["ret_types"][-1]["id"]
    (found,) = [d["long_id"] for d in sierra["type_declarations"] if d["id"]["id"] == last]
    require(found["generic_id"] == "Enum" and len(found["generic_args"]) == 3, "the result is no enum with two variants")
    return found["generic_args"]


def imitate(sierra):
    """The result becomes a user type with the form of a panic result, and with its debug name."""
    user = result_type(sierra)[0]["UserType"]
    user["id"] = [user["id"][0] ^ 1, *user["id"][1:]]
    user["debug_name"] = "core::panics::PanicResult::<(core::array::Span::<core::felt252>,)>"


def mislabel(value):
    """Give every debug name in a program the same wrong text."""
    if isinstance(value, dict):
        if "debug_name" in value:
            value["debug_name"] = "core::panics::PanicResult::<(core::integer::u8,)>"
        for x in value.values():
            mislabel(x)
    elif isinstance(value, list):
        for x in value:
            mislabel(x)


def forged_class(job, work):
    """Changes of the other inputs, each with the start of the reason that must refuse it."""
    first, second, *rest = job["external"]
    swapped = [[first[0], first[1], second[2]], [second[0], second[1], first[2]], *rest]
    start = "HOST-CLASS: offset "
    signature = "HOST-CLASS: entry point {} does not have the signature of an entry point"
    out = [("two entry points swapped", dict(job, external=swapped), start),
           ("an entry point that is another function", dict(job, external=[[first[0], second[1], first[2]], second, *rest]), start),
           ("an entry point inside a function", dict(job, external=[[first[0], first[1], first[2] + 2], second, *rest]), start),
           ("an internal function as entry point", dict(job, external=[[first[0], 4, first[2]], second, *rest]),
            signature.format(4)),
           ("two entry points with one selector", dict(job, external=[first, [first[0], *second[1:]], *rest]),
            "HOST-CLASS: two entry points with one selector"),
           ("a user type with the form of a panic result", renamed(job, work, "imitation", imitate),
            signature.format(first[1]))]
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
        out.append((f"Sierra with another {name}", dict(job, sierra=str(path)), "statement "))
    costs = Path(job["costs"]).read_text()
    entry = re.search(r"10000", costs)
    require(entry, "no entry charge in the costs")
    path = work / "costs-entry.json"
    path.write_text(costs.replace("10000", "9900"))
    out.append(("another entry charge", dict(job, costs=str(path)), "OBL-GLUE-INSTANCE"))
    return out


def runs(args, artifact, job, work, plan, declared=()):
    """Finished runs of a class, one after another on the same state. `declared` are hashes that it can
    be upgraded to."""
    names = sorted({n for n, _, _ in plan} - {"constructor"})
    selectors = dict(zip(names, json.loads(call(args.runner, "selectors", *names)), strict=True))
    table = {r[0]: r for r in job["external"]}
    if job["constructor"]:
        table["constructor"] = job["constructor"][0]
    steps = [dict(address="77", caller="12", entry=selectors.get(n, n), calldata=strings(d), gas=g, memory=True) for n, d, g in plan]
    spec = dict(tx={}, blocks=[], steps=steps, watch=dict(addresses=["77"], keys=[]))
    # An entry point is only a name here. No contract is called, so the class table is empty but for upgrades.
    known = [dict(hash=str(h), entries=[r[0] for r in job["external"]], constructor=False) for h in declared]
    path = put(work / "scenario.json", dict(classes=known, episodes=[spec]))
    seen = json.loads(call(args.runner, "run", artifact, path))[0]["steps"]
    out = []
    for (name, data, gas), step, row in zip(plan, steps, seen, strict=True):
        selector, function, offset = table[step["entry"]]
        kind = "constructor" if name == "constructor" else "external"
        out.append((f"{name}({', '.join(map(str, data))}) with gas {gas}", dict(
            job, run=dict(row, kind=kind, selector=selector, function=function, offset=offset, caller="12", address="77", calldata=strings(data), gas=str(gas)))))
    return out, seen


def chain_job(args, artifact, job, work, plan):
    """Calls of a class in one run, by the program of bench/host/runner/src/chain.rs."""
    names = sorted({n for n, _, _ in plan} - {"constructor"})
    selectors = dict(zip(names, json.loads(call(args.runner, "selectors", *names)), strict=True))
    table = {r[0]: r for r in job["external"]}
    if job["constructor"]:
        table["constructor"] = job["constructor"][0]
    steps = [dict(entry=selectors.get(n, n), calldata=strings(d), gas=g) for n, d, g in plan]
    spec = dict(tx={}, blocks=[], steps=[dict(address="77", caller="12", chain=steps)], watch=dict(addresses=["77"], keys=[]))
    path = put(work / "chain.json", dict(classes=[], episodes=[spec]))
    (seen,) = json.loads(call(args.runner, "run", artifact, path))[0]["steps"]
    rows = []
    for (name, data, gas), row, step in zip(plan, seen["chain"], steps, strict=True):
        selector, function, offset = table[step["entry"]]
        kind = "constructor" if name == "constructor" else "external"
        rows.append(dict(row, kind=kind, selector=selector, function=function, offset=offset, caller="12", address="77",
                         calldata=strings(data), gas=str(gas)))
    return dict(job, chain=dict(seen, chain=rows)), rows


def native():
    """The shared libraries of the specification and the checker, in load order."""
    out = [p for part in ("spec", "checker") for p in sorted((ROOT / part / ".lake/build/lib").glob("libHairyCairo*"))
           if p.suffix in (".dylib", ".so")]
    require(len(out) == 2, "expected two native libraries")
    return out


def report(args, work):
    """What the check says about each entry point of the given classes, and about runs of them."""
    jobs, artifacts = [], []
    for k, path in enumerate(args.classes):
        try:
            job, artifact = compile_class(args, path, work / f"class{k}")
        except ValueError as error:
            print(json.dumps(dict(name=str(path), ok=False, reason=str(error))), flush=True)
            continue
        jobs.append((str(path), job))
        artifacts.append(artifact)
    rows = survey(jobs)
    for (_, job), (name, row) in zip(jobs, rows, strict=True):
        print(json.dumps(dict(row, name=name, upstream_code=job["upstream_code"])), flush=True)
    if args.scenario:
        show(args, artifacts[0], jobs[0][1], work, rows[0][1], json.loads(args.scenario.read_text()))


def show(args, artifact, job, work, row, scenario):
    """Replay runs of the accepted entry points. Say for each one which endings were shown."""
    plan = [(n, [int(x) for x in data], gas) for n, data, gas in scenario["runs"]]
    refused = {(e["kind"], e["selector"]) for e in row["entries"] if e["reason"]}
    replays, seen = runs(args, artifact, job, work, plan, scenario.get("declared", ()))
    shown = {}
    inside = []
    for (name, _, _), (label, replay), step in zip(plan, replays, seen, strict=True):
        key = (replay["run"]["kind"], replay["run"]["selector"])
        # An entry point outside the theorem still runs, because later runs need its writes.
        if key in refused:
            print(f"run {label}: the entry point is refused, so no claim", flush=True)
        else:
            inside.append((label, replay))
            shown.setdefault(key, (name, []))[1].append(step["ending"])
    endings = iter([s["ending"] for s, (_, r) in zip(seen, replays, strict=True)
                    if (r["run"]["kind"], r["run"]["selector"]) not in refused])
    for label, answer in lean(inside, work, "runs"):
        require(answer["ok"], f"run {label}: {answer.get('reason')}")
        print(f"run {label}: {next(endings)}, {json.dumps(answer)}", flush=True)
    for e in row["entries"]:
        key = (e["kind"], e["selector"])
        if key in refused:
            continue
        name, ends = shown.get(key, (e["selector"], []))
        text_ = f"{ends.count('returned')} returned, {ends.count('panicked')} panicked" if ends else "no run shown, so the claim may be empty"
        print(f"accepted {name}: {text_}", flush=True)
    return shown


def token(args, work):
    """The pinned OpenZeppelin ERC20 class: exactly the expected entry points, each with a run that returns."""
    pin = json.loads(TOKEN.read_text())
    require(sha256(args.erc20.read_bytes()).hexdigest() == pin["artifact"], "this is not the pinned class")
    job, artifact = compile_class(args, args.erc20, work / "erc20")
    require(job["upstream_code"], "the code is not that of upstream")
    (_, row), = survey([("erc20", job)])
    require(row["ok"], f"the class is refused: {row.get('reason')}")
    names = [*pin["accepted"], *pin["refused"]]
    selectors = dict(zip(names, json.loads(call(args.runner, "selectors", *names)), strict=True))
    found = {e["selector"]: re.sub(r"statement \d+", "statement", e["reason"]) for e in row["entries"]}
    want = {selectors[n]: "" for n in pin["accepted"]} | {selectors[n]: why for n, why in pin["refused"].items()}
    require(found == want, f"other entry points are accepted or refused: {found}")
    shown = show(args, artifact, job, work, row, pin)
    for name in pin["accepted"]:
        require("returned" in shown.get(("external", selectors[name]), (name, []))[1], f"no successful run of {name}")
    print(f"certified: {len(pin['accepted'])} of {len(names)} entry points of the pinned ERC20 class, each with a run that returns")


def survey(jobs):
    """What `hc-check finished-calls` says about every entry point of each class, in the order of the jobs."""
    def one(job):
        files = [job[k] for k in ("sierra", "casm", "cert", "costs")]
        with tempfile.TemporaryDirectory() as folder:
            entries = put(Path(folder) / "entries.json", {k: job[k] for k in ("external", "constructor")})
            done = subprocess.run([os.environ["HC_CHECK"], "finished-calls", *files, entries, "--json"],
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        require(done.returncode in (0, 1) and not done.stderr, f"hc-check finished-calls failed: {done.stderr[-800:]}")
        answer = json.loads(done.stdout)
        require((answer["result"] == "accepted") == (done.returncode == 0), "the exit code does not fit the answer")
        if not answer["entries"]:
            return dict(ok=False, reason=answer["reason"])
        rows = [dict(e, reason=e.get("reason", ""), premises=e.get("premises", [])) for e in answer["entries"]]
        return dict(ok=True, whole=answer["scope"] == "every-entry-point", entries=rows)
    with ThreadPoolExecutor(int(os.environ.get("HC_CHECK_JOBS", 2))) as pool:
        return [(n, r) for (n, _), r in zip(jobs, pool.map(one, (j for _, j in jobs)), strict=True)]


def lean(jobs, work, name):
    """The answers of Lean, in the order of the jobs."""
    if not jobs:
        return []
    width = min(len(jobs), int(os.environ.get("HC_CHECK_JOBS", 2)))

    def part(k):
        path = put(work / f"{name}{k}.json", [j for _, j in jobs[k::width]])
        # The native library only makes the interpreter faster.
        done = subprocess.run(["lake", "env", "lean", *(f"--load-dynlib={x}" for x in native()), "--run",
                               ROOT / "tools/check_contract_class.lean", path], cwd=ROOT / "checker",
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


def circuit(args, work):
    """Replay the pinned circuit on the actual Rust test host. Exercise every referenced cell."""
    from _common import UPSTREAM_VERSION, sha256_file, upstream_crate

    name = "circuit_contract__circuit_contract"
    pin = json.loads((ROOT / "docs/spec/class-binding-fixtures.json").read_text())[UPSTREAM_VERSION][name]
    data = upstream_crate("cairo-lang-starknet") / "test_data"
    source = data / (name + ".contract_class.json")
    stock = data / (name + ".compiled_contract_class.json")
    require(pin == {"original_sha256": sha256_file(source), "compiled_sha256": sha256_file(stock)},
            "circuit fixture changed")
    job, artifact = compile_class(args, source, work / "modular")
    expected = json.loads(stock.read_text())
    actual = json.loads((artifact.parent / "compiled.json").read_text())
    require(job["upstream_code"] and not job["l1_handler"] and all(
        expected[key] == actual[key] for key in ("prime", "compiler_version", "bytecode", "bytecode_segment_lengths",
                                                  "entry_points_by_type", "hints")), "circuit code or dispatch differs")
    [(label, request)], [step] = runs(args, artifact, job, work, [("circuit_builtins", [], 10**8)])
    require(step["ending"] == "returned" and not step["data"] and step["left"] == "99974426",
            "unexpected circuit result or gas")
    item = dict(job, circuit=request["run"])
    tests = [(label, item)]
    for name, key, value in [("selector", "selector", "0"), ("gas", "left", "99974425"), ("return", "data", ["1"]),
                             ("kind", "kind", "constructor"), ("function", "function", 1), ("offset", "offset", 1)]:
        tests.append((name, dict(item, circuit=request["run"] | {key: value})))
    # Each of these addresses is zero in the pinned host run. Dropping a zero
    # leaves the total memory unchanged. Only a check of presence can tell.
    absent = {}
    for cause, slots in [
        ("HOST-IMAGE: missing public cell", (70, 308)),
        ("HOST-RUN: a bad builtin segment", (423, 426, 431)),
        ("HOST-IMAGE: missing execution word or PC outside code",
         (462, 469, 470, 471, 476, 477, 478, 482, 483, 484, 486, 493, 498)),
    ]:
        for slot in slots:
            memory = list(request["run"]["memory"])
            require(memory[slot] == "0", f"expected a written zero in circuit cell {slot}")
            memory[slot] = None
            name = f"missing-{slot}"
            absent[name] = cause
            tests.append((name, dict(item, circuit=request["run"] | {"memory": memory})))
    (_, row), *controls = lean(tests, work, "modular-runs")
    require(row["ok"] and row["steps"] == 104, f"circuit execution failed: {row}")
    require(row["add"]["rows"] == 14 and row["mul"]["rows"] == 3 and
            all(row[k]["splits"] == row[k]["rows"] - 1 and row[k]["missing"] == count
                for k, count in (("add", 204), ("mul", 58))), f"circuit was not exercised: {row}")
    for label, bad in controls:
        reason = {**absent, "selector": "different circuit selector", "gas": "circuit result or gas differs",
                  "return": "circuit result or gas differs"}.get(label, "different circuit entry")
        require(not bad["ok"] and bad["reason"] == reason,
                f"circuit {label} control: {bad}")
    print(f"circuit execution: {row['steps']} steps, {row['add']} AddMod and {row['mul']} MulMod, "
          f"{len(controls)} changed calls refused", flush=True)

    linked, frames = chain_job(args, artifact, job, work, [("circuit_builtins", [], 10**8)] * 2)
    require(len(frames) == 2 and all(r["ending"] == "returned" and not r["data"] and r["left"] == step["left"]
                                     for r in frames), "unexpected circuit chain result")
    chain = linked["chain"]
    # Keep the public program and dispatch fixed while changing the second frame.
    first, second = frames
    variants = [("both", chain), ("size", chain | {"own": 13}), ("one", chain | {"chain": [first]}),
                ("entry", chain | {"chain": [first, second | {"offset": 1}]}),
                ("ending", chain | {"chain": [first, second | {"left": "99974425"}]})]
    (_, both), *changes = lean([(label, dict(job, circuitChain=value)) for label, value in variants],
                               work, "modular-chain")
    require(both == {"ok": True, "steps": 208, "checks": 17,
                     "add": {"rows": 28, "splits": 27, "missing": 366},
                     "mul": {"rows": 6, "splits": 5, "missing": 107}}, f"unexpected circuit chain: {both}")
    for label, bad in changes:
        why = {"entry": "wrong circuit call", "ending": "another circuit result"}.get(label, "wrong circuit chain size")
        require(not bad["ok"] and bad["reason"] == why, f"circuit chain {label} control: {bad}")
    print("circuit chain: 208 steps in shared memory, 28 AddMod and 6 MulMod rows, "
          "17 caller words checked, 4 changed chains refused", flush=True)


def hashed(args, work):
    """The class with maps and hashes. Its runs must meet the rules for builtins and prices, and a lie
    about a hash that the code cannot see must be refused by the rule for the segment."""
    job, artifact = compile_class(args, FOLDER / "balances.cairo", work / "balances")
    (_, row), = survey([("balances", job)])
    require(row["ok"], f"balances is refused: {row.get('reason')}")
    bad = [e for e in row["entries"] if e["reason"]]
    require(not bad and row["whole"] and len(row["entries"]) == len(MOVES) + 1, f"balances: {bad}")
    premises = {name for e in row["entries"] for name in e["premises"]}
    require(premises >= {"class_prices", "air.pedersen", "air.poseidon", "air.bitwise"}, f"balances does not test the rules: {row}")
    print(f"certified: balances, {len(row['entries'])} entry points, premises {', '.join(sorted(premises))}", flush=True)
    owner, other = 12, 99
    plan = [("constructor", [1000, 0, owner], GAS), ("transfer", [other, 30, 0], GAS), ("balance_of", [other], GAS),
            ("balance_of", [owner], GAS), ("transfer", [other, 5000, 0], GAS), ("digest", [3, 4], GAS), ("mask", [12, 10], GAS)]
    jobs, seen = runs(args, artifact, job, work, plan)
    require([r["ending"] for r in seen] == ["returned"] * 4 + ["panicked"] + ["returned"] * 2, "another ending")
    require([seen[k]["data"] for k in (1, 2, 3, 6)] == [["1"], ["30", "0"], ["970", "0"], ["8", "6", "14"]], "another result")
    rows = lean(jobs, work, "balances-runs")
    for name, row in rows:
        require(row["ok"], f"run {name}: {row.get('reason')}")
        print(f"run {name}: {row['calls']} calls, {row['pedersen']} Pedersen, {row['poseidon']} Poseidon and {row['bitwise']} bitwise records; "
              f"{row['poisoned']} changed record and price cells refused", flush=True)
    for key in ("pedersen", "poseidon", "bitwise", "prices", "lies"):
        require(any(row[key] for _, row in rows), f"no run tests {key}")
    # Calls in one memory. All premises of Certified.sound_in_chain must hold for each of them. As above, the last
    # use of each builtin reads its last cell, because the VM would cut the segment there.
    plan = [("constructor", [1000, 0, owner], GAS), ("transfer", [other, 30, 0], GAS), ("digest", [3, 4], GAS),
            ("transfer", [other, 5000, 0], GAS), ("balance_of", [other], GAS), ("mask", [12, 10], GAS)]
    linked, ends = chain_job(args, artifact, job, work, plan)
    require([r["ending"] for r in ends] == ["returned"] * 3 + ["panicked"] + ["returned"] * 2, "another ending in the chain")
    require([ends[k]["data"] for k in (1, 4, 5)] == [["1"], ["30", "0"], ["8", "6", "14"]], "another result in the chain")
    (_, row), = lean([("chain", linked)], work, "chain")
    require(row["ok"], f"chain: {row.get('reason')}")
    require(row["chain"] == len(plan) and row["moved"] >= 2, f"too few calls use range checks: {row}")
    for key in ("pedersen", "poseidon", "bitwise", "calls"):
        require(row[key], f"the chain has no {key}")
    print(f"chain: {row['chain']} calls in one memory meet all premises of sound_in_chain, with {row['calls']} system calls, {row['pedersen']} "
          f"Pedersen, {row['poseidon']} Poseidon and {row['bitwise']} bitwise records. Refused with one other word: {row['checks']} "
          f"checks of the calling program, {row['records']} cells of records, {row['words']} range checks", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    release = ROOT / "rs/target/release"
    parser.add_argument("--hc", type=Path, default=release / "hc")
    parser.add_argument("--oracle", type=Path, default=release / "hc-oracle")
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/host-run")
    parser.add_argument("--hs", type=Path, required=True, help="the independent backend")
    parser.add_argument("--class", dest="classes", type=Path, nargs="+", help="report on these class artifacts or sources")
    parser.add_argument("--scenario", type=Path, help='with one --class: {"runs": [[entry point, [calldata], gas], ...], "declared": [class hash, ...]}')
    parser.add_argument("--erc20", type=Path, help="the pinned OpenZeppelin ERC20 contract class")
    parser.add_argument("--every-word", action="store_true", help="change every word of the code, not a sample")
    args = parser.parse_args()
    os.environ.setdefault("HC_CORELIB", str(Path.home() / ".cache/hairy-cairo/cairo-2.22.0/corelib/src"))
    os.environ.update(HC_HS=str(args.hs.resolve()), HC_CHECK=str(ROOT / "checker/.lake/build/bin/hc-check"),
                      HC_ORACLE=str(args.oracle))
    subprocess.run(["lake", "build", "--wfail", "HairyCairoChecker:shared"], cwd=ROOT / "checker", check=True)
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        if args.classes:
            require(not args.scenario or len(args.classes) == 1, "a scenario belongs to one class")
            report(args, work)
            return
        if args.erc20:
            token(args, work)
            return
        circuit(args, work)
        job, artifact = compile_class(args, UNIT, work / "ledger")
        job["listing"] = str(work / "ledger.sierra")
        Path(job["listing"]).write_text(call(args.hc, "sierra-text", job["sierra"]))
        job["event"] = json.loads(call(args.runner, "selectors", "Added"))[0]
        (_, clean), = lean([("ledger", job)], work, "clean")
        require(clean["ok"], f"the class is refused: {clean.get('reason')}")
        require(clean["entries"] == 4, "an entry point is missing")
        require(job["upstream_code"], "the code is not that of upstream")
        print(f"certified: {clean['entries']} entry points, {clean['statements']} statements", flush=True)
        jobs = [(n, compile_class(args, FOLDER / f"{n}.cairo", work / n)[0]) for n, _ in OUTSIDE]
        for (name, reason), (_, row) in zip(OUTSIDE, lean(jobs, work, "outside"), strict=True):
            require(not row["ok"] and re.match(reason, row["reason"]), f"{name}: expected {reason!r}, got {row}")
            print(f"outside the theorem: {name}: {row['reason']}", flush=True)
        # Runs before forgeries: they show that the theorem is not about nothing.
        # Too little gas and wrong calldata are runs too.
        plan = [("constructor", [7], GAS), ("total", [], GAS), ("add", [35], GAS), ("who", [], GAS), ("total", [], GAS),
                ("add", [], GAS), ("total", [1], GAS), ("add", [5], 25_000), ("who", [], 10_500)]
        jobs, seen = runs(args, artifact, job, work, plan)
        met = {c[0] for row in seen for c in row["calls"]}
        require(met >= {"StorageRead", "StorageWrite", "EmitEvent", "GetExecutionInfo"}, "a system call is not exercised")
        require({row["ending"] for row in seen} == {"returned", "panicked"}, "an ending is not exercised")
        for name, row in lean(jobs, work, "runs"):
            require(row["ok"], f"run {name}: {row.get('reason')}")
            print(f"run {name}: {row['calls']} calls, changed cells: {row['refused']} refused, {row['other']} seen as other calls", flush=True)
        hashed(args, work)
        # Debug names are no part of a class. With wrong ones the answer stays the same.
        (_, row), = lean([("names", renamed(job, work, "names", mislabel))], work, "names")
        require(row == clean, f"debug names change the answer: {row}")
        planned = forged_class(job, work)
        for (name, _, reason), (_, row) in zip(planned, lean([(n, j) for n, j, _ in planned], work, "planned"), strict=True):
            require(not row["ok"] and row["reason"].startswith(reason), f"{name}: expected {reason!r}, got {row}")
        print(f"refused for the expected reason: {', '.join(n for n, _, _ in planned)}", flush=True)
        forged = forged_code(job, work, 1 if args.every_word else 12)
        reasons = {}
        for name, row in lean(forged, work, "forged"):
            require(not row["ok"], f"accepted: {name}")
            # The kernel compares certificates without a rule id. Every other reason has one.
            rule = re.match(r"(OBL|HOST)(-[A-Z0-9]+)+|statement \d+: certificate", row["reason"])
            require(rule, f"{name}: refused for no rule but {row['reason']!r}")
            rule = "certificate" if rule[0].startswith("statement") else rule[0]
            reasons[rule] = reasons.get(rule, 0) + 1
        print(f"refused {len(forged)} classes with changed code:", ", ".join(f"{k} {v}" for k, v in sorted(reasons.items())))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(f"[OBL-CONTRACT-CLASS] {error}")
