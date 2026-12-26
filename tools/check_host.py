"""Replay the v1 Quint, Lean host and Ekubo Core challenge. Offline by default."""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "conformance" / "host"
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "bench" / "contracts"))
from host_ekubo import expand, number, reference, require  # noqa: E402
from workloads import WORKLOADS  # noqa: E402
from test_ekubo_owner import challenge, check_slots  # noqa: E402

VERSION = "0.35.0"
SEED = 130
COUNTS = {"host": 3, "ekubo": 12}
BUDGET = 1 << 40
PIN = json.loads((ROOT / "bench/contracts/results.json").read_bytes())["contracts"]["ekubo"]


def encode(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True)


def digest(data):
    return sha256(data).hexdigest()


def invoke(*cmd):
    return subprocess.run(cmd, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout


def source_digest(model):
    return digest((HERE / f"{model}.qnt").read_bytes())


def itf(obj):
    if set(obj) == {"#bigint"}:
        return int(obj["#bigint"])
    return obj


def quint_traces(quint, work, seed):
    require(invoke(quint, "--version").strip() == VERSION, "unexpected Quint version")
    corpus = dict(format="hc-quint/v1", quint=VERSION, seed=seed, models={})
    for model, count in COUNTS.items():
        source = HERE / f"{model}.qnt"
        corpus["models"][model] = source_digest(model)
        invoke(quint, "typecheck", source)
        target = work / (model + "{seq}.json")
        bound = 11 if model == "ekubo" else 10
        invoke(quint, "run", source, "--backend", "typescript", f"--seed={seed}",
               f"--max-samples={count}", f"--n-traces={count}", f"--max-steps={bound}",
               "--invariant=safe", "--out-itf", target, "--verbosity=0")
        traces = corpus[model] = []
        for index in range(count):
            obj = json.loads((work / f"{model}{index}.json").read_text(), object_hook=itf)
            states = obj["states"]
            require(obj["#meta"]["status"] == "ok" and len(states) == bound+1, "incomplete ITF trace")
            if model == "host":
                traces.append([s["tx"] for s in states[1:]])
            else:
                steps = []
                for s in states:
                    require(s["order"] == states[0]["order"], "order changed")
                    steps.append({key: s[key] for key in ("phase", "amount", "book")})
                    if s["phase"] == "settled":
                        break
                traces.append(dict(order=states[0]["order"], steps=steps))
    return corpus


def coverage(corpus):
    require(corpus["format"] == "hc-quint/v1" and corpus["quint"] == VERSION
            and corpus["seed"] == SEED, "Quint fixture version")
    for model, count in COUNTS.items():
        require(corpus["models"][model] == source_digest(model), f"stale {model} traces")
        require(len(corpus[model]) == count, f"missing {model} episodes")
    require(all(len(trace) == 10 for trace in corpus["host"]), "short host trace")
    require({tx["mode"] for trace in corpus["host"] for tx in trace} == set(range(7)),
            "missing nested exit policy")
    orders, withdrawals, settlement = set(), set(), set()
    for episode in corpus["ekubo"]:
        o = episode["order"]
        orders.add((o["up"], o["exactOut"], o["multi"]))
        steps = episode["steps"]
        labels = [s["phase"] for s in steps]
        before = ["constructor", "initialize", "deposit"]
        core = (["left", "right", "exhaust", "swap"] if o["multi"]
                else ["exhaust", "swap", "owedFees", "collect", "withdraw"])
        require(labels[:-3] == before + core + ["failedPayment"] and labels[-1] == "settled"
                and set(labels[-3:-1]) == {"payX", "payY"}, "Quint action coverage")
        withdrawals.update(s["amount"] for s in steps if s["phase"] == "withdraw")
        settlement.add(labels[-2])
    require(len(orders) == 8 and len(settlement) == 2 and withdrawals == {2500000, 5000000, 7500000},
            "incomplete trade or settlement coverage")


def fixture(name, expected):
    data = (HERE / name).read_bytes()
    require(digest(data) == expected, f"{name} changed, review before updating the fixture binding")
    return json.loads(data)


def live_profile():
    profile = fixture("ekubo-live.json", "f588b04067bda98ce5ae8bbad5dbe86eecda6cc84bcc0fac16bd6cfb5af6df6f")
    require(profile["format"] == "hc-ekubo-live/v1", "unknown Ekubo recording")
    return profile


def check_files(bundle, files):
    """The reviewed manifest authenticates file names and bytes, including optimizer evidence."""
    require({p.name for p in bundle.iterdir()} == set(files) | {"manifest.json"},
            "different product file set")
    for name, expected in files.items():
        path = bundle / name
        require(path.is_file() and not path.is_symlink() and digest(path.read_bytes()) == expected,
                f"changed product file {name}")


def check_inputs(args):
    stem = "ekubo_Core"
    source, entries, stock = [args.decoded / f"{stem}.{part}.json" for part in ("sierra", "entries", "stock")]
    for path, key in ((source, "sierra_sha256"), (entries, "entries_sha256"),
                      (args.bundle / "output.casm.json", "output_sha256")):
        require(digest(path.read_bytes()) == PIN[key], f"changed {path}")
    manifest_path = args.bundle / "manifest.json"
    payload = manifest_path.read_bytes()
    product = digest(payload)
    profile = live_profile()
    require(not manifest_path.is_symlink() and product in (PIN["manifest_sha256"], profile["manifest_sha256"]),
            "unreviewed product manifest")
    manifest = json.loads(payload)
    if product == profile["manifest_sha256"]:
        check_files(args.bundle, manifest["sha256"])
        require(digest(args.class_file.read_bytes()) == profile["class_sha256"], "changed Core class")
        require(digest(stock.read_bytes()) in profile["stock_sha256"], "changed stock class file")
    candidate = args.bundle / "output.ir.json"
    require(digest(candidate.read_bytes()) == manifest["sha256"]["output.ir.json"], "changed VM image")
    artifact = json.loads(args.class_file.read_bytes())
    identity = digest(encode([artifact["sierra_program"], artifact["entry_points_by_type"]]).encode())
    require(identity == PIN["class_id"], "changed class identity")
    benchmark = json.loads((ROOT / "bench/backend/profiles/2.22.0/ekubo.json").read_bytes())
    fields = b"".join(int(w, 0).to_bytes(32, "big") for w in json.loads(stock.read_bytes())["bytecode"])
    require(digest(fields) == benchmark["programs"][stem]["field_sha256"], "changed stock class")
    return [args.runner, "contract", source, "--class", args.class_file, "--stock", stock,
            "--entry-costs", entries, "--casm", candidate, "--compact-products"], product


def product_controls(args, work):
    """Mutate only a private copy of the already checked current bundle."""
    trial = argparse.Namespace(**vars(args))
    trial.bundle = work / "trial"
    shutil.copytree(args.bundle, trial.bundle)
    check_inputs(trial)

    def reject(name, reason):
        path = trial.bundle / name
        prior = path.read_bytes() if path.exists() else None
        path.write_bytes((prior or b"") + b" ")
        try:
            check_inputs(trial)
        except ValueError as error:
            require(reason in str(error), f"wrong rejection for {name}: {error}")
        else:
            raise ValueError(f"accepted changed product file {name}")
        if prior is None:
            path.unlink()
        else:
            path.write_bytes(prior)

    reject("manifest.json", "unreviewed product manifest")
    reject("optimization.cert.json", "changed product file optimization.cert.json")
    reject("output.ir.json", "changed product file output.ir.json")
    reject("extra.json", "different product file set")


def scenario(calls, expected):
    result = []
    for request, response in zip(calls, expected, strict=True):
        entry = {k: request[k] for k in ("name", "caller", "address")}
        if "gas" in request:
            entry["gas"] = request["gas"]
        if "seed" in request:
            entry["seed"] = request["seed"]
        result.append(dict(entry, calldata=list(map(str, response["data"])), status=response["status"],
                           expect=list(map(str, response["values"]))))
    return dict(calls=result, include_effects=True)


def compare_recording(live, rows, recorded):
    """Keep every historical field. Verify the complete new observations separately."""
    require(recorded["manifest"] == PIN["manifest_sha256"], "wrong recorded product")
    historical = [{k: value for k, value in row.items() if k != "execution_context"} for row in rows]
    require(digest(encode(historical).encode()) == recorded["paired_sha256"],
            "historical paired VM rows changed")

    def common(vm):
        return encode({k: v for k, v in vm.items() if k not in ("manifest", "paired_sha256")})

    require(common(live) == common(recorded), "paired VM recording changed")


def run_pair(args, work, commands, original, *, recording=None, review=None):
    path = work / "calls.json"
    path.write_text(encode(commands))
    command, product = check_inputs(args)
    observed = json.loads(invoke(*command, "--scenario", path))
    require(check_inputs(args) == (command, product) and path.read_text() == encode(commands),
            "changed VM inputs")
    for key in ("stock_words", "candidate_words"):
        require(observed[key] == PIN[key], f"different {key}")
    entries = json.loads(args.class_file.read_bytes())["entry_points_by_type"]
    funcs = json.loads((args.decoded / "ekubo_Core.sierra.json").read_bytes())["funcs"]
    dispatch = {(funcs[row["function_idx"]]["entry_point"], str(int(row["selector"], 0)))
                for group in entries.values() for row in group}
    rows = observed["calls"]
    require(len(rows) == len(commands["calls"]), "missing VM call")
    for i, row in enumerate(rows):
        require(row["gas_counter"] + row["gas_consumed"] == commands["calls"][i].get("gas", BUDGET),
                "gas accounting")
        require(Counter(effect[0] for effect in row["effects"]) == row["syscalls"], "syscall coverage")
        call = commands["calls"][i]
        context = row["execution_context"]
        require((row["statement"], context["entry_point_selector"]) in dispatch,
                f"unknown dispatch at {i}")
        require(context == dict(format="o2-execution-context/v1",
                                entry_point_selector=context["entry_point_selector"],
                                contract_address=str(call["address"]), caller_address=str(call["caller"]),
                                block_number="0", block_timestamp="0", transaction_hash="0", signature=[]),
                f"execution context changed at {i}")
        if i < original:
            baseline = {k: v for k, v in PIN["calls"][i].items() if k != "case"}
            require({k: v for k, v in row.items() if k not in ("effects", "execution_context")} == baseline,
                    f"pinned measurement changed at {i}")
    vm = compact(rows, commands, product)
    if review:
        expected = live_profile()[review]
        require(vm["scenario"] == expected["scenario"] and vm["paired_sha256"] == expected["paired_sha256"],
                f"{review} live scenario or complete paired observations changed")
        print(f"{review} product {product}, scenario {vm['scenario']}, live rows {vm['paired_sha256']}")
    if recording is not None:
        compare_recording(vm, rows, recording)
    return vm, product


def compact(rows, commands, product):
    """Lossless projection of the supported successful host operations, including gas.
    Resolve all storage keys through one index table to avoid repeated 76-digit literals.
    """
    slots = {}
    def operation(e):
        match e:
            case ["StorageRead", g, "0", k, h, "0", v]:
                return [0, number(g), number(h), slots.setdefault(number(k), len(slots)), number(v)]
            case ["StorageWrite", g, "0", k, v, h, "0"]:
                return [1, number(g), number(h), slots.setdefault(number(k), len(slots)), number(v)]
            case ["EmitEvent", g, keys, data, h, "0"]:
                return [2, number(g), number(h), len(keys), *map(number, keys), *map(number, data)]
            case ["GetExecutionInfo", g, h, "0"]:
                return [3, number(g), number(h)]
            case _:
                raise ValueError(f"unsupported host effect {e[0]}")
    receipts = [[r["name"], r["statement"], r["status"], list(map(number, r["values"])),
                 r["gas_counter"], list(map(operation, r["effects"]))] for r in rows]
    return dict(format="hc-ekubo-vm/v1", class_id=PIN["class_id"], manifest=product,
                scenario=digest(encode(commands).encode()), slots=list(slots), receipts=receipts,
                paired_sha256=digest(encode(rows).encode()))


def check_vm(vm, commands, expected, original, product):
    require(vm["format"] == "hc-ekubo-vm/v1" and vm["class_id"] == PIN["class_id"]
            and product in (PIN["manifest_sha256"], live_profile()["manifest_sha256"])
            and vm["manifest"] == product, "wrong VM class or product")
    require(vm["scenario"] == digest(encode(commands).encode()), "scenario changed")
    slots = vm["slots"]
    require(len(set(slots)) == len(slots), "ambiguous slot table")
    result = []
    for i, (row, claim) in enumerate(zip(vm["receipts"], expected, strict=True)):
        name, entry, status, values, gas, ops = row
        label = f"VM call {i} {name}"
        require([name, entry, status, values] == [claim[k] for k in ("name", "entry", "status", "values")],
                f"{label} entry, status or ABI result differs")
        if i < original:
            require(gas == PIN["calls"][i]["gas_counter"], f"{label} budget differs")
        effects, events = [], []
        for op in ops:
            kind, before, after, *payload = map(number, op)
            if kind in (0, 1):
                slot, value = payload
                payload = [number(slots[slot]), value]
            elif kind == 2:
                length, *fields = payload
                require(length <= len(fields), f"{label} missing event key")
                events.append([fields[:length], fields[length:]])
            else:
                require(kind == 3 and not payload, f"{label} unsupported observation")
            effects.append([kind, before, after, *payload])
        require(events == claim["events"], f"{label} ordered event data differs")
        budget = commands["calls"][i].get("gas", BUDGET)
        if budget == 3_550_000:
            require(any(e[0] == 1 for e in effects), f"{label} missing pre-panic writes")
        result.append(dict(claim, budget=budget, gas=gas, effects=effects, classTag=int(vm["class_id"], 16)))
    return result


def save(directory, name, obj, keys):
    """One record per line keeps a changed observation local in a diff."""
    directory.mkdir(parents=True, exist_ok=True)
    records = dict(obj)
    with (directory / name).open("w") as f:
        for i, k in enumerate(keys):
            f.write(('{' if i == 0 else ',') + encode(k) + ':[\n')
            f.write(",\n".join(map(encode, records.pop(k))))
            f.write("\n]")
        f.write("," + encode(records)[1:] + "\n")


def controls(vm, commands, expected, original, product):
    """Exercise the VM comparison layer, including common-mode incorrect results."""
    def reject(changed, reason):
        try:
            check_vm(changed, commands, expected, original, product)
        except ValueError as e:
            require(reason in str(e), f"wrong rejection for {reason} ({e})")
            return
        raise ValueError(f"surviving VM mutation for {reason}")

    def mutate(index, change, reason):
        receipts = vm["receipts"].copy()
        row = json.loads(encode(receipts[index]))
        change(row)
        receipts[index] = row
        reject(dict(vm, receipts=receipts), reason)

    def bump_result(row):
        row[3][0] += 1

    def drop_event(row):
        row[5] = [e for e in row[5] if e[0] != 2]

    def change_status(row):
        row[2] = "success"

    swap = next(i for i, r in enumerate(expected) if r["name"] == "swap")
    failure = next(i for i, r in enumerate(expected) if r["status"] == "panic")
    reject(dict(vm, class_id="0" * 64), "wrong VM class")
    other = PIN["manifest_sha256"] if product != PIN["manifest_sha256"] else live_profile()["manifest_sha256"]
    reject(dict(vm, manifest=other), "wrong VM class")
    mutate(swap, bump_result, "ABI result differs")
    mutate(swap, drop_event, "ordered event data differs")
    mutate(failure, change_status, "status or ABI result differs")


def replay(args, work, corpus, stored_vm):
    original = WORKLOADS["ekubo"][1]
    require(digest((encode(dict(calls=original)) + "\n").encode()) == PIN["fixture_sha256"],
            "changed Ekubo workload")
    calls = original + expand(corpus["ekubo"])
    expected = reference(calls)
    commands = scenario(calls, expected)
    if stored_vm is not None:
        require(stored_vm["scenario"] == live_profile()["trades"]["scenario"], "changed live workload")
    if args.runner:
        review = "trades" if stored_vm is not None else None
        vm, product = run_pair(args, work, commands, len(original), recording=stored_vm, review=review)
    else:
        vm, product = stored_vm, PIN["manifest_sha256"]
    rows = check_vm(vm, commands, expected, len(original), product)
    controls(vm, commands, expected, len(original), product)
    path = work / "lean.json"
    path.write_text(encode(dict(host=corpus["host"], calls=rows)))
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                             ROOT / "tools/check_host.lean", path], cwd=ROOT / "spec",
                            text=True, check=True, stdout=subprocess.PIPE)
    print(result.stdout.strip())
    if args.mutate_spec and corpus["seed"] == SEED:
        import host_mutations
        host_mutations.run(path)
    counts = Counter(r["status"] for r in rows)
    effects = sum(len(r["effects"]) for r in rows)
    swaps = sum(r["name"] == "swap" and r["status"] == "success" for r in rows)
    source = "live paired VMs" if args.runner else "recorded paired VMs"
    print(f"{source} on seed {corpus['seed']}, {len(original)} pinned plus {len(calls)-len(original)} "
          f"generated calls, {effects} effects, {swaps} swaps and {counts['panic']} expected panics. "
          "Rejected five VM observation mutations.")
    return vm


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quint", type=Path, help="regenerate ITF traces using the pinned Quint executable")
    parser.add_argument("--runner", type=Path, help="live contract-enabled o2-run executable")
    parser.add_argument("--decoded", type=Path, help="directory containing ekubo_Core.{sierra,entries,stock}.json")
    parser.add_argument("--class-file", type=Path, help="ekubo_Core.contract_class.json")
    parser.add_argument("--bundle", type=Path, help="pinned Ekubo products4 bundle directory")
    parser.add_argument("--extra-seed", type=int, help="also run a fresh generated set through both local VMs")
    parser.add_argument("--mutate-spec", action="store_true", help="also test mutations of Lean definitions")
    parser.add_argument("--record", type=Path, help="write new projections for review instead of comparing pins")
    args = parser.parse_args()
    live = (args.runner, args.decoded, args.class_file, args.bundle)
    if any(live) and not all(live):
        parser.error("provide --runner, --decoded, --class-file and --bundle together")
    if (args.extra_seed is not None or args.record) and not (args.quint and args.runner):
        parser.error("fresh traces require both --quint and the live VM options")
    subprocess.run(["lake", "build", "--wfail", "HairyCairoSpec.Host.Pool"], cwd=ROOT / "spec", check=True)
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        corpus, vm = None, None
        if not args.record:
            corpus = fixture("quint.json", "8048eee216fc9fd646338be77ef9a863c580ebf4fc9d7d067ef02a515392e1fd")
            vm = fixture("vm.json", "6ecf5f84ad5b1ebd2854367579c76f49aa54255109ea4868aec1aa139d8c13c6")
        if args.quint:
            generated = quint_traces(args.quint, work, SEED)
            require(corpus is None or generated == corpus, "Quint recording changed")
            corpus = generated
        coverage(corpus)
        calls, expected = challenge()
        commands = scenario(calls, expected)
        profile = live_profile()
        require(digest(encode(commands).encode()) == profile["ownership"]["scenario"], "changed owner scenario")
        if args.runner:
            owner_vm, product = run_pair(args, work, commands, 0, review="ownership")
            check_slots(check_vm(owner_vm, commands, expected, 0, product))
            if product == profile["manifest_sha256"]:
                product_controls(args, work)
                print("Rejected changed manifest, certificate, VM image and file set.")
        fresh = replay(args, work, corpus, vm)
        if args.record:
            save(args.record, "quint.json", corpus, ["host", "ekubo"])
            save(args.record, "vm.json", fresh, ["receipts"])
            for name in ("quint.json", "vm.json"):
                print(name, digest((args.record / name).read_bytes()))
        if args.extra_seed is not None:
            extra = work / "extra"
            extra.mkdir()
            replay(args, extra, quint_traces(args.quint, extra, args.extra_seed), None)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(f"[OBL-HOST-V1] {error}")
