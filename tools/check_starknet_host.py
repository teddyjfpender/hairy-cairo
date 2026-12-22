"""Compare HairyCairoSpec.Starknet.host with the testing host of cairo-lang-runner 2.22.0.

Without options, replay the pinned recording. With --runner, generate the scenarios again, run them
and require the same recording. The recording holds what the runner printed. This tool only sorts it
into frames, and tools/check_starknet_host.lean runs the Lean host on them.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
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
from check_token_storage import scenario as erc20_scenario  # noqa: E402
import starknet_host_script as script  # noqa: E402
from starknet_host_script import require, strings, words  # noqa: E402

FIXTURE = ROOT / "conformance/starknet-host/recorded.json"
UNIT = ROOT / "conformance/starknet-host/script.cairo"
PIN = "24b4a809c6a2b0fb55a759318fa1ea08afe12f3e7501fcc5ca49133a7e5ca7d9"
CORPUS = ROOT / "conformance/corpus"
PROGRAMS = ("sn_storage", "sn_events", "sn_exec_info", "sn_calls")
SEED, COUNT = 1, 40
SPEC = ROOT / "spec/HairyCairoSpec/Starknet"
SOURCES = (SPEC / "Host.lean", SPEC / "Exec.lean", ROOT / "tools/check_starknet_host.lean")


def canonical(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"))


def digest(data):
    return sha256(data).hexdigest()


def classes(first, second):
    return [dict(hash=str(script.PLAIN), entries=strings([first]), constructor=False),
            dict(hash=str(script.FULL), entries=strings([first, second]), constructor=True),
            dict(hash=str(script.OTHER), entries=strings([second]), constructor=False)]


def record_scripts(runner, seed, count):
    first, second = map(int, runner("selectors", "first", "second"))
    unit = classes(first, second)
    specs = script.episodes(runner, first, second, seed, count)
    seen = runner.scenario(UNIT, dict(classes=unit, episodes=specs))
    return dict(classes=unit, specs=specs, seen=seen)


def record_erc20(runner, path):
    """The call sequence of tools/check_token_storage.py on the pinned OpenZeppelin class."""
    calls = erc20_scenario()["calls"]
    names = sorted({c["name"] for c in calls} - {"constructor"})
    selectors = dict(zip(names, runner("selectors", *names), strict=True))
    unit = [dict(hash="1", entries=sorted(selectors.values()), constructor=True)]
    steps = [dict(address=str(c["address"]), caller=str(c["caller"]),
                  entry=selectors.get(c["name"], "constructor"), calldata=[str(int(x)) for x in c["calldata"]],
                  gas=script.GAS) for c in calls]
    spec = dict(name="erc20", tx={}, blocks=[], derive=[], differs=[], steps=steps,
                watch=dict(addresses=sorted({s["address"] for s in steps}), keys=[]))
    seen, = runner.scenario(path, dict(classes=unit, episodes=[spec]))
    spec["watch"]["keys"] = sorted({c[2][1][0] for row in seen["steps"] for c in row["calls"]
                                    if c[0].startswith("Storage")}, key=int)
    seen, = runner.scenario(path, dict(classes=unit, episodes=[spec]))
    return dict(classes=unit, specs=[spec], seen=[seen], artifact=digest(path.read_bytes()))


def record_programs(runner):
    """The system call programs of the corpus, each in a new state."""
    paths = [CORPUS / name / "program.sierra.json" for name in PROGRAMS]
    rows = runner("programs", script.GAS, *paths)
    return [dict(name=n, sierra=digest(p.read_bytes()), row=r) for n, p, r in zip(PROGRAMS, paths, rows, strict=True)]


def crashes(runner):
    """Requests that the runner cannot serve. The model stops there, so the difference is pinned too."""
    first, second = map(int, runner("selectors", "first", "second"))
    for name, args in (("meta_tx_v0", ["MetaTxV0", "9", strings([[1], [2], [], []])]),
                       ("a block number above u64", ["GetBlockHash", "9000", strings([[2**64]])])):
        spec = dict(name=name, tx={}, blocks=[], watch=dict(addresses=[], keys=[]),
                    steps=[dict(address="5", caller="6", calls=[args])])
        path = runner.work / "crash.json"
        path.write_text(json.dumps(dict(classes=classes(first, second), episodes=[spec])))
        done = subprocess.run([runner.path, "run", UNIT, path], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        require(done.returncode != 0, f"the runner now serves {name}")


def erc20_cells(recorded):
    """The same calls were recorded before with another program and another entry charge."""
    old = json.loads((ROOT / "conformance/host/erc20-cells.json").read_text())["vm"]["calls"]
    for a, b in zip(recorded["seen"][0]["steps"], old, strict=True):
        require(words(a["data"]) == words(b["values"]) and
                (a["ending"] == "returned") == (b["status"] == "success"), "ERC20 result differs from the old one")
        require([c[0] for c in a["calls"]] == [e[0] for e in b["effects"]], "ERC20 calls differ from the old ones")
        for c, e in zip(a["calls"], b["effects"]):
            if c[0].startswith("Storage"):
                new = [c[2][1][0], c[5][0][0] if c[0] == "StorageRead" else c[2][2][0]]
                require(new == [e[3], e[6] if c[0] == "StorageRead" else e[4]], "ERC20 cell differs from the old one")


def sort(recorded):
    """Episodes for Lean, and what is known about the gas of nested frames."""
    table, out = script.Costs(), []
    group = recorded["scripts"]
    for spec, seen in zip(group["specs"], group["seen"], strict=True):
        for step, row in zip(spec["steps"], seen["steps"], strict=True):
            if "calls" not in step:
                table.learn_from(words(step["calldata"]), step["gas"], row)
    for g in [group] + ([recorded["erc20"]] if "erc20" in recorded else []):
        out += [script.replay(table, spec, seen, g["classes"]) for spec, seen in zip(g["specs"], g["seen"], strict=True)]
    for p in recorded.get("programs", []):
        out.append(program(p))
    return out, table


def program(p):
    """An ordinary program as the only frame of contract 0. Its cells are what it wrote last."""
    calls, cells, logs = p["row"]["calls"], {}, dict(events=[], messages=[])
    for name, _, args, _, flag, _ in calls:
        if flag == "done" and name == "StorageWrite":
            cells[args[1][0]] = args[2][0]
        elif flag == "done" and name == "StorageRead":
            cells.setdefault(args[1][0], "0")
        elif flag == "done" and name == "EmitEvent":
            logs["events"].append([str(len(args[0])), *args[0], str(len(args[1])), *args[1]])
        elif flag == "done" and name == "SendMessageToL1":
            logs["messages"].append([args[0][0], str(len(args[1])), *args[1]])
    world = dict(cells=[["0", k, v] for k, v in cells.items()], classes=[["0", "0"]],
                 **{k: [["0", v]] for k, v in logs.items()})
    step = dict(address="0", caller="0", calldata=[], gas=script.GAS)
    spec = dict(name=p["name"], tx={}, blocks=[], derive=[], differs=[], steps=[step])
    return script.replay(script.Costs(), spec, dict(steps=[p["row"]], world=world), [])


def coverage(recorded):
    """The recording must keep reaching every system call, text and kind of ending."""
    text = canonical(recorded["scripts"]["seen"])
    for name in script.CALLS:
        require(f'["{name}",' in text, f"no {name}")
    names = ("Syscall out of gas", "Unsupported address domain", "CLASS_HASH_NOT_FOUND", "CLASS_HASH_NOT_DECLARED",
             "CONTRACT_NOT_DEPLOYED", "ENTRYPOINT_NOT_FOUND", "ENTRYPOINT_FAILED", "CONTRACT_ALREADY_DEPLOYED",
             "INVALID_CALLDATA_LEN", "CONSTRUCTOR_FAILED", "GET_BLOCK_HASH_NOT_SET", "Out of gas")
    for name in names:
        require(f'"{script.text(name)}"' in text, f"no failure {name}")


def mutants(host):
    """Pairs of one place in Host.lean and its replacement."""
    out, at = [], host.index("def Op.price ")
    table = host[at:host.index("\n\n", at)]
    for group, price in re.findall(r"\n  \| (.*) => (\d+)", table):
        ops = group.split(" | ")
        for op in ops:
            others = "".join(f"\n  | {x} => {price}" for x in ops if x != op)
            for wrong in (int(price) - 1, int(price) + 1):
                arm = f"{others}\n  | {op} => {wrong}"
                out.append((f"price {wrong} of {op}", f"\n  | {group} => {price}", arm))
    require(len(out) == 2 * len(script.CALLS), "a system call without a price mutant")
    body = host.index("def act ")
    for m in re.finditer(r'"([A-Z][A-Za-z_ ]+)"', host[body:]):
        a, b = body + m.start(), body + m.end()
        line = host[host.rindex("\n", 0, a) + 1:host.index("\n", b)].strip()
        out.append((f"text in `{line}`", (a, b), f'"{m[1][:-1]}"'))
    out += [
        ("price limit", "q.gas < op.price", "q.gas ≤ op.price"),
        ("entry charge", "def entryCost : Nat := 10000", "def entryCost : Nat := 9999"),
        ("rollback", "then w.remove i.address else w", "then w.remove i.address else v"),
        ("rollback of a constructor", "then w.remove i.address else w", "then v else w"),
        ("failed deployment", "then w.remove i.address else w", "then w else w"),
        ("no commit", "| .returned _ => v", "| .returned _ => w"),
        ("caller of a call", ".external c i.address a", ".external c i.caller a"),
        ("caller of a library call", ".library c i.caller", ".library c i.address"),
        ("caller of a constructor", ".constructor c i.address", ".constructor c i.caller"),
        ("contract of a call", ".external c i.address a", ".external c i.address i.address"),
        ("contract of a constructor", ".constructor c i.address a", ".constructor c i.address i.address"),
        ("event order", "w.notices ++ [(a, n)]", "(a, n) :: w.notices"),
        ("event contract", "(w.publish i.address (.event ks ds))", "(w.publish i.caller (.event ks ds))"),
        ("event keys", "(.event ks ds)", "(.event ds ks)"),
        ("message dropped", "ok [] (w.publish i.address (.message to p))", "ok [] w"),
        ("write dropped", "ok [] (w.write i.address k v)", "ok [] w"),
        ("read elsewhere", "w.read i.address k", "w.read i.caller k"),
        ("read domain", '.read d k =>\n    if d ≠ 0', '.read d k =>\n    if d = 5'),
        ("write domain", '.write d k v =>\n    if d ≠ 0', '.write d k v =>\n    if d = 5'),
        ("class not replaced", "ok [] (w.assign i.address c)", "ok [] w"),
        ("early class lookup", "| none => ok [[0]] w", "| none => ok [[1]] w"),
        ("constructor without its contract", "enter i (w.assign a c) g", "enter i w g"),
        ("contract without constructor", "ok [[a.felt], []] (w.assign a c)", "ok [[a.felt], []] w"),
        ("deployer", "let a := n.derive salt c data (if zero then none else", "let a := n.derive salt c data (if !zero then none else"),
        ("second deployment", 'isSome then fail g w ["CONTRACT', 'isSome then fail g (w.assign a c) ["CONTRACT'),
        ("arguments without constructor", "else if data = [] then", "else if true then"),
        ("missing entry point", "x.1.contains selector then enter i w g .external", "true then enter i w g .external"),
        ("missing library entry point", "x.1.contains selector then enter i w g .library", "true then enter i w g .library"),
        ("place of the added word", "d ++ [text last]", "text last :: d"),
        ("result of a deployment", "some a => [[a.felt], d]", "some a => [d, [a.felt]]"),
        ("execution info", "[i.caller.felt, i.address.felt, i.selector]", "[i.address.felt, i.caller.felt, i.selector]"),
        ("constructor selector", "0x28ffe4ff0f226a9107253e17a904099aa4f63a02a5621de0576e5aa71bc5194", "0x28ffe4ff"),
        ("shared transaction", "[n i.tx.block, n i.tx.time,", "[n i.tx.time, n i.tx.block,"),
    ]
    return out


def lean(sources, path, work, name):
    trial = work / f"{name}.lean"
    trial.write_text(sources)
    # A mutant may leave a name unused. Only the replay counts here, so warnings are no errors.
    return subprocess.run(["lake", "env", "lean", "--run", trial, path], cwd=ROOT / "spec",
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)


def mutate(path, work):
    """Change one place of the Lean host per trial. The replay must refuse every change."""
    host, *rest = [p.read_text() for p in SOURCES]

    def combined(host):
        lines = [line for s in (host, *rest) for line in s.splitlines() if not line.startswith("import ")]
        return "\n".join(["import HairyCairoSpec.EndToEnd.Link", "import Lean.Data.Json", *lines]) + "\n"
    clean = lean(combined(host), path, work, "clean")
    require(clean.returncode == 0, f"unchanged host failed {clean.stdout[:500]}")
    todo = mutants(host)
    for name, before, _ in todo:
        require(isinstance(before, tuple) or host.count(before) == 1, f"ambiguous source mutation {name}")

    def trial(row):
        k, (name, before, after) = row
        if isinstance(before, tuple):
            changed = host[:before[0]] + after + host[before[1]:]
        else:
            changed = host.replace(before, after)
        done = lean(combined(changed), path, work, f"trial{k}")
        require(done.returncode == 1 and "uncaught exception:" in done.stdout and ": error" not in done.stdout,
                f"mutant not refused by the replay: {name} ({done.stdout[:300]})")
    with ThreadPoolExecutor(int(os.environ.get("HC_CHECK_JOBS", 2))) as pool:
        list(pool.map(trial, enumerate(todo)))
    print(f"The replay refused {len(todo)} changes of the Lean host.")


def check(recorded, work, name):
    episodes, table = sort(recorded)
    path = work / f"{name}.json"
    path.write_text(canonical(episodes))
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", SOURCES[2], path], cwd=ROOT / "spec",
                   check=True)
    print(f"{name}: gas of {table.frames - table.unpriced} nested frames checked on both ends,"
          f" {table.unpriced} ran out of gas without a report.")
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", type=Path, help="host-run executable, see `make runners`")
    parser.add_argument("--erc20", type=Path, help="pinned OpenZeppelin ERC20 contract class, for a live run of it")
    parser.add_argument("--extra-seed", type=int, action="append", default=[], help="also run new random scenarios")
    parser.add_argument("--count", type=int, default=COUNT, help="random scenarios for each extra seed")
    parser.add_argument("--record", action="store_true", help="write the recording instead of comparing it")
    parser.add_argument("--mutate", action="store_true", help="also test changes of the Lean host")
    args = parser.parse_args()
    if (args.erc20 or args.extra_seed or args.record) and not args.runner:
        parser.error("live runs need --runner")
    if args.record and not args.erc20:
        parser.error("a recording needs --erc20")
    subprocess.run(["lake", "build", "--wfail", "HairyCairoSpec.Starknet.Exec"], cwd=ROOT / "spec", check=True)
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        if args.runner:
            os.environ.setdefault("HC_CORELIB", str(Path.home() / ".cache/hairy-cairo/cairo-2.22.0/corelib/src"))
            runner = script.Runner(args.runner.resolve(), work)
            crashes(runner)
            fresh = dict(scripts=record_scripts(runner, SEED, COUNT), programs=record_programs(runner))
            if args.erc20:
                fresh["erc20"] = record_erc20(runner, args.erc20.resolve())
            if args.record:
                FIXTURE.write_text(canonical(fresh) + "\n")
        data = FIXTURE.read_bytes()
        require(args.record or digest(data) == PIN, "recording is not the pinned one")
        recorded = json.loads(data)
        if args.runner:
            for part, value in fresh.items():
                require(value == recorded[part], f"live run differs from the recording in {part}")
            print("Live run gives the recording again:", ", ".join(fresh))
        coverage(recorded)
        erc20_cells(recorded["erc20"])
        path = check(recorded, work, "recorded")
        for seed in args.extra_seed:
            check(dict(scripts=record_scripts(runner, seed, args.count)), work, f"seed-{seed}")
        if args.mutate:
            mutate(path, work)
        if args.record:
            print("recorded.json", digest(data))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(f"[OBL-STARKNET-HOST] {error}")
