"""Check the installed entry theorem on the same artifacts as the semantic proof.

Only the five exact-source contracts carry an all-source-input execution
theorem. The additional batches certify finite, distinct inputs at every
entry. The entire batch and its metered bindings are pinned per route.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import subprocess

from outcome_image import ALLOC, P
from semantic_coverage import encoded, require
from typed_image import Deterministic


# Each digest binds every case name, complete installed receipt, assignment
# bytes, counts and independent trial digest. Reference-only CI uses the same pin.
PINS = {
    "2.19.6": {"reference": "853d6f5bcc895d7388be0c0a8a5dbd68580906fe484c38920d701e79ffdc8e42",
               "native": "f8010737191f72f19fd98d3fa2620da50dda61bb438f49eb5f3d084bb5cb170c"},
    "2.22.0": {"reference": "1c03b3afeed0eeed235ffda2ce08bc3a8af1c1decc27bfe996b1d4559781a453",
               "native": "839c6eb9e5e72bbc4e3b9e546489b1a9936d6edb3f217becaf2e99f2d82817f5"},
}


def samples(row, route):
    if row["semantics"][route]["returns"] == "unique-raw":
        return "typed-runs.json", row["typed_executions"][route]
    if route == "native":
        return "native-outcomes.json", row["native_outcome_execution"]
    return "outcome-runs.json", row["outcome_proof"]["machine"]


def trial_digest(trace):
    key = trace["sha256"]
    return key["trials"] if isinstance(key, dict) else key


def expected(bindings, digest, trace):
    require(trace["entries"] == bindings["functions"] and trace["runs"] >= trace["entries"] > 0
            and trace["steps"] >= trace["runs"], "missing function or return")
    return dict(format="hc-check/entry-runs/v1", bindings=bindings,
                executions_sha256=digest, calls=trace["runs"], entries=bindings["functions"],
                steps_including_ret=trace["steps"], scope="at-least-one-input-per-entry",
                production=False, theorem="HairyCairoChecker.V1.EntryRuns.Batch.sound",
                placement="HairyCairoChecker.V1.EntryRuns.Covered.placed"
                if bindings["route"] == "lir-sierra" else None)


def pin(version, route, ledger):
    return sha256(encoded([version, route, sorted(ledger)])).hexdigest()


def review(version, rows, paired, source_cases):
    """Revalidate coverage independently of the generator, also in preflight."""
    routes = ("reference", "native") if paired else ("reference",)
    counts = {route: Counter(source_programs=0, source_entries=0, sampled_programs=0,
                             sampled_entries=0, calls=0, steps_including_ret=0) for route in routes}
    ledgers = {route: [] for route in routes}
    require(len({r["case"] for r in rows}) == len(rows), "duplicate execution case")
    for row in rows:
        case = row["case"]
        source = case in source_cases
        require(set(row["semantics"]) == set(routes) and ("source_receipts" in row) == source,
                f"{version}/{case}: inconsistent execution routes")
        needed = set()
        for route in routes:
            tag = f"{version}/{case}/{route}"
            bindings = row["semantics"][route]
            if "refusal" in bindings:
                require(not source, f"{tag}: source proof has no semantic proof")
                continue
            if source:
                proof = row["source_receipts"][route]
                require(proof["execution"] == "all-source-inputs-through-ret" and proof["every_invocation"] is True
                        and proof["theorem"] == "HairyCairoChecker.Source.Invocations.sound"
                        and all(encoded(proof[k]) == encoded(bindings[k]) for k in
                                ("route", "upstream", "functions", "statements", "backend")
                                + (("lir_sha256", "lir_certificate_sha256") if route == "native" else ())),
                        f"{tag}: incomplete source execution")
                counts[route].update(source_programs=1, source_entries=bindings["functions"])
                continue
            needed.add(route)
            receipt = row.get("entry_runs", {}).get(route)
            require(isinstance(receipt, dict), f"{tag}: missing execution")
            _, trace = samples(row, route)
            check = expected(bindings, receipt["executions_sha256"], trace)
            require(encoded(receipt) == encoded(check), f"{tag}: invalid execution receipt")
            ledgers[route].append((case, receipt, trial_digest(trace)))
            counts[route].update(sampled_programs=1, sampled_entries=receipt["entries"],
                                 calls=receipt["calls"], steps_including_ret=receipt["steps_including_ret"])
        require(set(row.get("entry_runs", {})) == needed and ("entry_runs" in row) == bool(needed),
                f"{version}/{case}: unexpected execution receipt")
    for route, ledger in ledgers.items():
        digest = pin(version, route, ledger)
        require(digest == PINS[version][route], f"{version}/{route}: execution batches changed ({digest})")
    return {key: dict(value) for key, value in counts.items()}


def family(checker, program, work, trials):
    """Recover ABI groups from the actual stack. Lean rederives all widths and outputs."""
    sierra = program / "program.sierra.json"
    functions = json.loads(sierra.read_bytes())["funcs"]
    entries = json.loads((work / "cert.json").read_bytes())["functions"]
    code = json.loads((program / "program.casm.json").read_bytes())
    sizes = json.loads(subprocess.run([checker, "type-sizes", sierra], check=True,
                                      capture_output=True, timeout=60).stdout)
    calls = []
    for trial in trials:
        i, word = trial["index"], trial["word"]
        f, entry = functions[i], entries[i]["entry_pc"]
        cpu = Deterministic(code, entry, trial["args"])
        call = cpu.build(i)
        require(all(encoded(v) == encoded(trial[k]) for k, v in call.items())
                and cpu.allocated == (word is not None) and cpu.mem.get(ALLOC) == word,
                "family trial changed")
        widths = [sizes[str(t["id"])] for t in f["signature"]["ret_types"]]
        offset = cpu.ap - sum(widths)
        results = []
        for width in widths:
            results.append([cpu.read(j) for j in range(offset, offset + width)])
            offset += width
        call.update(fid=f["id"]["id"], sierra=f["entry_point"], entry=entry, results=results,
                    pc=cpu.pc, ap=cpu.ap, fp=cpu.fp, pointer=ALLOC if word is not None else 0, word=word)
        require(all(encoded(trial[k]) == encoded(call[k]) for k in trial.keys() & call.keys()),
                "family return mismatch")
        calls.append(call)
    return calls


def corruptions(batch):
    """Keep programs valid. Only the execution certificate changes."""
    calls = batch["calls"]
    first, *rest = calls
    yield dict(batch, bindings=dict(batch["bindings"], machine_existence=True))
    yield dict(batch, calls=[w for w in calls if w["index"] != first["index"]])
    yield dict(batch, calls=[first, *calls])
    for key in ("index", "fid", "sierra", "entry", "steps", "pc", "ap", "fp", "pointer"):
        yield dict(batch, calls=[dict(first, **{key: first[key]+1}), *rest])
    for key in ("args", "results"):
        groups = first[key]
        yield dict(batch, calls=[dict(first, **{key: [[], *groups]}), *rest])
        i = next(i for i, g in enumerate(groups) if g)
        changed = [list(g) for g in groups]
        changed[i][0] = (changed[i][0]+1) % P
        yield dict(batch, calls=[dict(first, **{key: changed}), *rest])
    (address, value), *tail = first["cells"]
    for cells in ([first["cells"][0], *first["cells"]], [(address, P), *tail],
                  [(address, (value+1) % P), *tail]):
        yield dict(batch, calls=[dict(first, cells=cells), *rest])
    yield dict(batch, calls=[dict(first, extra=0), *rest])
    for i, w in enumerate(calls):
        if w["word"] is not None:
            for mutation in (dict(w, word=None), dict(w, word=(w["word"]+1) % P),
                             dict(w, cells=[x for x in w["cells"] if x[0] != w["pointer"]])):
                yield dict(batch, calls=[*calls[:i], mutation, *calls[i+1:]])
            break


def certify(checker, base, scratch, row, route):
    case = row["case"]
    native = route == "native"
    work = scratch / case
    if native:
        work /= "native"
    program = work if native else base / case
    bindings = row["semantics"][route]
    name, trace = samples(row, route)
    raw = (work / name).read_bytes()
    require(sha256(raw).hexdigest() == trial_digest(trace), f"{case}/{route}: stale trial")
    trials = json.loads(raw)
    calls = ([dict(x, pointer=0, word=None) for x in trials] if bindings["returns"] == "unique-raw"
             else family(checker, program, work, trials))
    batch = dict(format="hc-executions/v1", bindings=bindings, calls=calls)
    data = encoded(batch)
    path = work / "entry-runs.json"
    path.write_bytes(data)
    args = [checker, "sierra-casm-semantic", program / "program.sierra.json", program / "program.casm.json",
            work / "cert.json"]
    if native:
        args.extend(["--lir", work / "lir.json", work / "lir-cert.json"])
    flags = ["--meta", work / "meta.json", "--costs", work / "costs.json", "--json"]
    proc = subprocess.run([*args, "--runs", path, *flags], capture_output=True, text=True, timeout=120)
    require(proc.returncode == 0, f"{case}/{route}: execution refused {proc.stderr[:400]}")
    receipt = json.loads(proc.stdout)
    require(encoded(receipt) == encoded(expected(bindings, sha256(data).hexdigest(), trace)),
            f"{case}/{route}: detached installed execution")
    if case in ("ap_revocation", "panic_path"):
        bad = work / "bad-entry-runs.json"
        for i, forgery in enumerate(corruptions(batch)):
            bad.write_bytes(encoded(forgery))
            rejected = subprocess.run([*args, "--runs", bad, *flags], capture_output=True, timeout=60)
            require(rejected.returncode == 1 and b": rejected: OBL-ENTRY-RUN: " in rejected.stderr
                    and not rejected.stdout, f"{case}/{route}: failed execution control {i} {rejected.stderr[:200]}")
    return receipt


def verify(checker, version, base, scratch, rows, paired, source_cases, jobs):
    work = [(row, route) for row in rows if row["case"] not in source_cases
            for route, live in row["semantics"].items() if "refusal" not in live]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for (row, route), receipt in zip(work, pool.map(lambda x: certify(checker, base, scratch, *x), work),
                                         strict=True):
            row.setdefault("entry_runs", {})[route] = receipt
    return review(version, rows, paired, source_cases)
