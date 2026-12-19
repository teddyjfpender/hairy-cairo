"""Check Quint dictionary histories in Lean and optionally replay their Cairo programs."""
from __future__ import annotations

import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "conformance/dictionary-model"
MODEL = HERE / "dictionary.qnt"
VERSION, SEED, SAMPLES, STEPS = "0.35.0", 120, 12, 16
BUDGET = 1 << 40
PROFILE = "2.22.0"
PIN = "38ddc8eb411350ad2ce5242bae680a9aef5cc81a52a94d7438f217c5fb80284a"


def require(test, message):
    if not test:
        raise ValueError(message)


def invoke(*argv, env=None):
    return subprocess.check_output(argv, env=env, text=True, timeout=90)


def generate(quint, work):
    require(invoke(quint, "--version").strip() == VERSION, "unexpected Quint version")
    invoke(quint, "typecheck", MODEL)
    invoke(quint, "run", MODEL, "--backend=typescript", f"--seed={SEED}", "--invariant=safe",
           f"--max-samples={SAMPLES}", f"--n-traces={SAMPLES}", f"--max-steps={STEPS}",
           "--out-itf", work / "path{seq}.json", "--verbosity=0")
    paths = []
    for i in range(SAMPLES):
        doc = json.loads((work / f"path{i}.json").read_bytes(),
                         object_hook=lambda d: int(d["#bigint"]) if set(d) == {"#bigint"} else d)
        states = doc["states"]
        require(doc["#meta"]["status"] == "ok" and len(states) == STEPS + 1
                and states[0]["event"]["kind"] == "init" and all(s["fresh"] for s in states)
                and all(b["done"] for b in states[-1]["books"]), "incomplete Quint trace")
        paths.append([s["event"] for s in states[1:]])
    return paths


def coverage(paths):
    seen = Counter()
    require(len(paths) == SAMPLES and len({json.dumps(p) for p in paths}) == SAMPLES,
            "missing or repeated paths")
    for rows in paths:
        require(len(rows) == STEPS and Counter(r["kind"] for r in rows) ==
                {"alloc": 2, "get": 6, "close": 6, "squash": 2}, "changed action coverage")
        seen[f"base{rows[0]['ptr']}"] += 1
        seen[f"first{rows[-2]['slot']}"] += 1
        opened, assignments, touched = {}, {}, [set(), set()]
        for row in rows:
            kind, d, cells = row["kind"], row["slot"], row["writes"]
            if kind == "get":
                k = cells[0]["value"]
                opened[d] = k
                touched[d].add(k)
                seen["concurrent"] += len(opened) == 2
                seen["repeated"] += (d, k) in assignments
                seen["nonzero"] += cells[1]["value"] != 0
            elif kind == "close":
                pair = (d, opened.pop(d))
                value = cells[0]["value"]
                seen["unchanged"] += assignments.get(pair) == value
                seen["clear"] += assignments.get(pair, 0) != 0 and value == 0
                assignments[pair] = value
            elif kind == "squash":
                seen[f"keys{len(row['keys'])}"] += 1
                seen["regroup"] += row["indices"] != sorted(row["indices"])
        seen["shared"] += bool(touched[0] & touched[1])
    required = ("base100", "base118", "first0", "first1", "keys0", "keys1", "keys2", "keys3",
                "concurrent", "repeated", "nonzero", "unchanged", "clear", "shared", "regroup")
    require(all(seen[k] for k in required), f"missing dictionary coverage {seen}")
    return seen


def cairo(rows):
    """Supply only keys and new values. Observe every prior value and each sorted summary."""
    lines, results, types, pending = [], [], [], {}
    touched = [set(), set()]
    for i, r in enumerate(rows):
        d = r["slot"]
        if r["kind"] == "alloc":
            lines.append(f"let mut d{d}: Felt252Dict<felt252> = Default::default();")
        if r["kind"] == "get":
            key = r["writes"][0]["value"]
            touched[d].add(key)
            lines.append(f"let (e{i}, p{i}) = d{d}.entry({key});")
            pending[d] = i
            results.append(f"p{i}")
            types.append("felt252")
        if r["kind"] == "close":
            lines.append(f"d{d} = e{pending.pop(d)}.finalize({r['writes'][0]['value']});")
        if r["kind"] == "squash":
            lines.append(f"let t{d} = d{d}.squash().into_entries();")
            types.append("u32")
            results.append(f"t{d}.len()")
    for r in rows[-2:]:
        d = r["slot"]
        for j in range(len(touched[d])):
            names = [f"{stem}{d}_{j}" for stem in ("k", "old", "v")]
            lines.append(f"let ({', '.join(names)}) = *t{d}.at({j});")
            results.extend(names)
            types.extend(["felt252"] * 3)
    lines.append(f"({', '.join(results)})")
    return ("use core::dict::{Felt252Dict, Felt252DictTrait, Felt252DictEntryTrait, "
            "SquashedFelt252DictTrait};\n\n" + f"fn main() -> ({', '.join(types)}) {{\n"
            + "".join(f"    {line}\n" for line in lines) + "}\n").encode()


def check_sierra(path, rows):
    program = json.loads(path.read_bytes())
    ids = {d["id"]["id"]: d["long_id"] for d in program["libfunc_declarations"]}
    functions = sorted(program["funcs"], key=lambda f: f["entry_point"])
    main, = [f["id"]["id"] for f in functions if f["id"]["debug_name"].endswith("::main")]
    ends = [f["entry_point"] for f in functions[1:]] + [len(program["statements"])]
    bodies = {}
    for f, end in zip(functions, ends, strict=True):
        code = program["statements"][f["entry_point"]:end]
        bodies[f["id"]["id"]] = [ids[s["Invocation"]["libfunc_id"]["id"]] for s in code if "Invocation" in s]
    tags = {"felt252_dict_new": "alloc", "felt252_dict_entry_get": "get",
            "felt252_dict_entry_finalize": "close", "felt252_dict_squash": "squash",
            "squashed_felt252_dict_entries": "entries"}
    calls = []
    for op in bodies[main]:
        # Squash is a shared helper in this profile. Follow the concrete
        # function reference rather than assuming a name or function number.
        body = bodies[op["generic_args"][0]["UserFunc"]["id"]] if op["generic_id"] == "function_call" else [op]
        calls.extend(tags[i["generic_id"]] for i in body if i["generic_id"] in tags)
    expected = [r["kind"] for r in rows[:-2]] + ["squash", "entries"] * 2
    require(calls == expected, "missing or reordered Sierra dictionary calls")


def execute(args, rows, work):
    source = work / "history.cairo"
    source.write_bytes(cairo(rows))
    stock, local, ir = [work / f"{name}.json" for name in ("stock", "local", "ir")]
    invoke(args.oracle, "compile", source, "-o", stock)
    invoke(args.hc, "compile-cairo", source, "-o", local, "--frontend", "native",
           "--target-cairo", PROFILE, "--casm", work / "casm.json", "--o2-ir", ir,
           env=dict(os.environ, HC_HS=str(args.hs.resolve()), HC_ORACLE="/unavailable/oracle"))
    replayed = work / "reassembled.json"
    invoke(args.runner, "artifact", ir, "-o", replayed)
    require(json.loads(replayed.read_bytes()) == json.loads((work / "casm.json").read_bytes()),
            "VM input does not reconstruct the native CASM artifact")
    results = {}
    for name, path, flags in (("upstream", stock, []), ("native", local, ["--casm", ir])):
        check_sierra(path, rows)
        run = json.loads(invoke(args.runner, "run", path, *flags, "--available-gas", str(BUDGET)))
        require(run["gas"] and run["status"] == "success"
                and int(run["gas_counter"]) + int(run["gas_consumed"]) == BUDGET, "VM status or gas")
        results[name] = dict(values=list(map(int, run["values"])), steps=run["steps"],
                             builtins=run["builtins"], gas=int(run["gas_consumed"]),
                             words=run["bytecode_len"], holes=run["memory_holes"])
    return dict(source=sha256(source.read_bytes()).hexdigest(), **results)


def mutations(trial):
    """Supply one changed observation or lifecycle operation per control."""
    rows = trial["events"]
    first = 2
    second = next(i for i, r in enumerate(rows) if r["kind"] == "get" and
                  any(x["kind"] == "get" and x["slot"] == r["slot"] for x in rows[:i]))
    close = next(i for i, r in enumerate(rows) if r["kind"] == "close")
    last = next(i for i, r in enumerate(rows) if len(r["indices"]) > len(r["keys"]))
    grouped = next(i for i, r in enumerate(rows) if len(r["keys"]) > 1)

    def change(reason, edit):
        case = deepcopy(trial)
        edit(case["events"])
        require(case["events"] != rows, f"vacuous mutation {reason}")
        return dict(case, reason=reason)

    def field(i, reason, **values):
        return change(reason, lambda rs: rs[i].update(values))

    def cell(i, j, reason, **values):
        return change(reason, lambda rs: rs[i]["writes"][j].update(values))

    def bump(i, j, reason):
        return cell(i, j, reason, value=rows[i]["writes"][j]["value"] + 1)

    def move_second(rs, addr):
        rs[1]["ptr"] = rs[1]["writes"][-1]["value"] = addr

    yield change("aliased arena slot", lambda rs: move_second(rs, rs[0]["ptr"]))
    yield change("overlapping segments", lambda rs: move_second(rs, 101))
    yield bump(1, 1, "allocation record")
    yield field(first, "unknown slot", slot=2)
    yield field(second, "stale dictionary pointer", ptr=rows[second]["ptr"] - 3)
    yield field(close, "stale entry pointer", ptr=rows[close]["ptr"] + 3)
    yield field(close, "entry still open", kind="get")
    yield field(close, "squash with open entry", kind="squash")
    yield change("entry already consumed", lambda rs: rs.insert(close + 1, dict(rs[close], writes=[])))
    stale = next(i for i, r in enumerate(rows) if r["kind"] == "get" and r["writes"][1]["value"])
    yield cell(stale, 1, "stale previous value", value=0)
    yield cell(first, 1, "stale previous value", value=1)
    yield cell(first, 0, "cell layout", addr=99)
    yield cell(first, 1, "noncanonical cell", value=2**251 + 17 * 2**192 + 1)
    for value, reason in [(0, "duplicate fresh cell"), (1, "conflicting cell")]:
        yield change(reason, lambda rs: rs[first]["writes"].append(
            dict(rs[first]["writes"][1], value=value)))
    yield field(-1, "consumed dictionary", slot=rows[-2]["slot"])
    yield field(-1, "consumed dictionary", kind="get", slot=rows[-2]["slot"])
    yield change("unfinished lifecycle", lambda rs: rs.pop())
    yield field(-1, "stale squash pointer", ptr=rows[-1]["ptr"] + 3)
    yield bump(-2, 4, "arena finalization")
    yield bump(-1, 6, "arena finalization")
    xs = rows[last]["indices"]
    yield field(last, "missing access", indices=xs[:-1])
    yield field(last, "invalid access index", indices=[len(xs)] + xs[1:])
    yield field(last, "unstable access order", indices=[xs[1]] + xs[1:])
    d = rows[last]["slot"]
    ks = [r["writes"][0]["value"] for r in rows if r["kind"] == "get" and r["slot"] == d]
    i = next(i for i in range(1, len(xs)) if ks[xs[i]] == ks[xs[i-1]])
    order = xs.copy()
    order[i-1], order[i] = order[i], order[i-1]
    yield field(last, "unstable access order", indices=order)
    g = rows[grouped]
    smallest = sum(r["slot"] == g["slot"] and r["kind"] == "get"
                   and r["writes"][0]["value"] == g["keys"][0] for r in rows)
    yield field(grouped, "interleaved groups", indices=g["indices"][smallest:] + g["indices"][:smallest])
    yield field(grouped, "unordered summary keys", keys=g["keys"][::-1])
    yield field(grouped, "missing summary key", keys=g["keys"][:-1], writes=g["writes"][:-3])

    def spurious(rs):
        # A sorted, zero-valued entry for an untouched key satisfies the final
        # map lookup. Coverage must independently exclude it.
        r = next(r for r in rs[-2:] if len(r["keys"]) < 3)
        new = next(k for k in range(3) if k not in r["keys"])
        values = {k: w["value"] for k, w in zip(r["keys"], r["writes"][9::3], strict=True)}
        r["keys"] = sorted(r["keys"] + [new])
        data = [v for k in r["keys"] for v in (k, 0, values.get(k, 0))]
        r["writes"][7:] = [dict(addr=200 + 9*r["slot"] + i, value=v) for i, v in enumerate(data)]

    yield change("extraneous summary key", spurious)
    yield bump(grouped, -2, "incorrect summary record")
    yield bump(grouped, -1, "incorrect summary record")
    for first_bad in ("native", "upstream"):
        bad = deepcopy(trial)
        bad["reason"] = first_bad + " observations"
        bad["upstream"][-1] += 1
        if first_bad == "native":
            bad["native"][-1] += 1  # Same wrong answer from both compilers.
        yield bad


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quint", type=Path, help="regenerate the ITF projections with Quint 0.35.0")
    for name in ("hc", "hs", "oracle", "runner"):
        parser.add_argument(f"--{name}", type=Path)
    args = parser.parse_args()
    live = args.hc, args.hs, args.oracle, args.runner
    if any(live) and not all(live):
        parser.error("supply --hc, --hs, --oracle and --runner together")
    raw = (HERE / "traces.json").read_bytes()
    require(sha256(raw).hexdigest() == PIN, "changed trace or VM fixture")
    doc = json.loads(raw)
    require(doc["format"] == "hc-dictionary/v1" and doc["profile"] == PROFILE and
            doc["quint"] == VERSION and doc["seed"] == SEED and
            doc["model"] == sha256(MODEL.read_bytes()).hexdigest(), "stale model fixture")
    paths = doc["paths"]
    seen = coverage(paths)
    with tempfile.TemporaryDirectory(prefix="hc-dictionary-") as scratch:
        work = Path(scratch)
        if args.quint:
            require(generate(args.quint, work) == paths, "Quint trace drift")
        if args.runner:
            require(invoke(args.runner, "--version").strip() == "o2-run " + PROFILE
                    and invoke(args.oracle, "version").strip() == "cairo-lang " + PROFILE,
                    "wrong compiler profile")
        trials, observations = [], []
        for i, (rows, pin) in enumerate(zip(paths, doc["vm"], strict=True)):
            require(sha256(cairo(rows)).hexdigest() == pin["source"], "Cairo source drift")
            observed = pin
            if args.runner:
                folder = work / str(i)
                folder.mkdir()
                observed = execute(args, rows, folder)
            observations.append(observed)
            trial = dict(events=rows, native=observed["native"]["values"],
                         upstream=observed["upstream"]["values"], reason="")
            trials.append(trial)
            trials.extend(mutations(trial))
        path = work / "cases.json"
        path.write_text(json.dumps(trials, separators=(",", ":")))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                        ROOT / "tools/check_dictionary_model.lean", path],
                       cwd=ROOT / "spec", check=True, timeout=90)
        for i, (observed, pin) in enumerate(zip(observations, doc["vm"], strict=True)):
            require(observed["native"] == observed["upstream"], f"VM resource difference at history {i}")
            require(observed == pin, f"VM observation drift at history {i}")
    mode = "live" if args.runner else "recorded"
    print(f"{mode} VM pairs on {SAMPLES * 6} accesses and {SAMPLES * 2} squashes, "
          f"{seen['repeated']} repeated keys, {seen['concurrent']} concurrent entries, "
          f"{seen['keys0']} empty dictionaries and {seen['clear']} resets to zero.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, TypeError, StopIteration, subprocess.SubprocessError) as error:
        sys.exit(f"[OBL-DICTIONARY-MODEL] {error}")
