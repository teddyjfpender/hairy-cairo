#!/usr/bin/env python3
"""Check the meaning of direct calls on compiled programs.

Lean resolves the evidence at every function_call, then replays the calls of
sampled executions with all premises. The executions proposed here are not
trusted. They contain recursion, mutual recursion and calls that panic.

With --checker, the installed checker must print the `returned_calls` field for
the reference artifacts, and with --hs and --rust also for the native ones. It
must refuse each artifact in which one call is wrong, without printing a report.
The `counted_calls` field must list every call of the sampled programs, which are
typed, and none of a program that no typing policy accepts.
"""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_automatic_coverage as auto  # noqa: E402
from outcome_image import Arithmetic, RC, RET  # noqa: E402
import returned_calls  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "build/targets/2.22.0/corpus"
GAS = [2**40]
# Function index, arguments, returned group at the outermost call of each run.
# The second run of recursion_fib runs out of gas inside the recursion.
RUNS = {
    "recursion_fib": [(0, [[RC], GAS, [5]]), (0, [[RC], [12000], [5]])],
    "mutual_recursion": [(0, [[RC], GAS, [4]]), (1, [[RC], GAS, [3]])],
    "u32_math": [(0, [[RC], [1], [2]]), (0, [[RC], [1000], [1]])],
}


# An accepted artifact with direct calls that no typing policy accepts.
UNTYPED = "generics_traits"


class Recorder(Arithmetic):
    """Record each call together with the number of steps of its callee."""

    def record(self, index, sites):
        calls, open_calls, steps = [], [], 0
        while not (self.fp == self.frame and self.read(self.pc) == RET):
            if steps > 3000 or self.ap >= RC:
                raise ValueError(f"execution {index} is too long")
            if self.pc in sites:
                open_calls.append(dict(site=sites[self.pc], pc=self.pc, ap=self.ap, fp=self.fp, start=steps + 1))
            elif self.read(self.pc) == RET and open_calls and self.fp == open_calls[-1]["ap"] + 2:
                done = open_calls.pop()
                calls.append(dict(done, steps=steps - done.pop("start")))
            self.step()
            steps += 1
        if open_calls:
            raise ValueError("open call at the end")
        return dict(cells=sorted(self.mem.items()), calls=calls)


def run(*argv):
    result = subprocess.run([str(x) for x in argv], capture_output=True, text=True, timeout=600)
    if result.returncode:
        raise ValueError(f"{argv[1]} failed\n{result.stdout[-600:]}{result.stderr[:900]}")
    return result.stdout


def lean(*argv):
    result = subprocess.run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true", "--run",
                             "../tools/check_call_sites.lean", *map(str, argv)],
                            cwd=ROOT / "checker", capture_output=True, text=True, timeout=600)
    if result.returncode:
        raise ValueError(result.stdout[-600:] + result.stderr[:900])
    return result.stdout


def twin(program, site):
    """The same program, where the call names another function of the same signature."""
    changed = deepcopy(program)
    ident = changed["statements"][site]["Invocation"]["libfunc_id"]["id"]
    target = next(d for d in changed["libfunc_declarations"] if d["id"]["id"] == ident)
    target = target["long_id"]["generic_args"][0]["UserFunc"]
    callee = next(f for f in changed["funcs"] if f["id"]["id"] == target["id"])
    for other in changed["funcs"]:
        if other["id"]["id"] != target["id"] and other["signature"] == callee["signature"]:
            target["id"] = other["id"]["id"]
            return changed
    return None


def untyped(checker, files):
    """The same checker lists the calls of an untyped program and counts none. Returns their number."""
    proc = auto.run(checker.resolve(), "sierra-casm-math-report", files["sierra"], files["casm"],
                    files["certificate"], "--meta", files["meta"], "--costs", files["costs"], "--json")
    auto.ensure(proc.returncode == 0, f"installed report failed {proc.stderr[:300]}")
    pairs = auto.direct_calls("call site", json.loads(files["sierra"].read_bytes()))
    result = json.loads(proc.stdout)
    returned_calls.inspect(result, pairs)
    auto.ensure(pairs and result["returned_calls"]["sites"] == pairs
                and result["counted_calls"] == returned_calls.counted_field([]),
                "a call counts without a typing policy")
    return len(pairs)


def installed(checker, files, work):
    """Require the fields of the installed checker, then change one call at a time.

    Returns the number of listed calls and the names of the refused changes.
    """
    docs = {key: json.loads(files[key].read_bytes()) for key in ("sierra", "casm", "certificate", "meta", "costs")}

    def report(items):
        paths = {}
        for key, value in items.items():
            paths[key] = work / f"trial-{key}.json"
            paths[key].write_text(json.dumps(value))
        # Bind the prices to the changed program, or the digest alone would refuse it.
        for key in ("meta", "costs"):
            paths[key].write_text(json.dumps(dict(items[key], sierra_sha256=auto.digest(paths["sierra"]))))
        return auto.run(checker.resolve(), "sierra-casm-math-report", paths["sierra"], paths["casm"],
                        paths["certificate"], "--meta", paths["meta"], "--costs", paths["costs"], "--json")

    honest = report(docs)
    auto.ensure(honest.returncode == 0, f"installed report failed {honest.stderr[:300]}")
    pairs = auto.direct_calls("call site", docs["sierra"])
    result = json.loads(honest.stdout)
    returned_calls.inspect(result, pairs)
    auto.ensure(pairs and result["returned_calls"]["unresolved"] == [], "a direct call has no evidence")
    auto.ensure(returned_calls.counted(result) == [i for i, _ in pairs], "a call of a typed program does not count")

    refused = set()

    def refuse(name, marker, **edit):
        proc = report(dict(docs, **edit))
        auto.ensure(not proc.stdout and marker in auto.rejection(proc), f"{name}: wrong refusal {proc.stderr[:300]}")
        refused.add(name)

    for site, _ in pairs:
        at = f"statement {site}"
        row = docs["certificate"]["statements"][site]
        code = deepcopy(docs["casm"])
        code["bytecode"][row["pc"] + 1] = str(int(code["bytecode"][row["pc"] + 1]) + 1)
        refuse("target word", f"OBL-GLUE-INSTANCE: {at} ", casm=code)
        cert = deepcopy(docs["certificate"])
        cert["statements"][site]["impl"] = "uncertified"
        refuse("missing implementation", f"{at}: impl must be function_call", certificate=cert)
        cert = deepcopy(docs["certificate"])
        branch = cert["statements"][site]["branches"][0]
        branch["ap_change"] = branch["ap_change"] + 1 if type(branch["ap_change"]) is int else 6
        # A later statement may notice the wrong frame first.
        refuse("ap change", "OBL-GLUE-", certificate=cert)
        cert = deepcopy(docs["certificate"])
        cells = [cell for ref in cert["statements"][site]["branches"][0]["refs_out"] for cell in ref]
        for cell in cells:
            cell["deref"]["off"] -= 1
        if cells:
            refuse("result cells", f"OBL-GLUE-STACK: {at}: results not at", certificate=cert)
        other = twin(docs["sierra"], site)
        # A changed callee can also change the declared cycles or the wallet.
        if other is not None and refuse_target(report(dict(docs, sierra=other)), at):
            refused.add("callee")
    return len(pairs), refused


def refuse_target(proc, at):
    """No artifact with another callee passes. True if the call instruction itself refuses it."""
    auto.ensure(not proc.stdout, f"{at}: accepted another callee")
    return auto.rejection(proc).startswith(f"OBL-GLUE-INSTANCE: {at} ")


CHANGES = {"target word", "missing implementation", "ap change", "result cells", "callee"}


def receipts(args, directory):
    """The installed field and its refusals on each requested route."""
    routes = {"reference": 0} | ({"native": 0} if args.hs else {})
    refused = {route: set() for route in routes}
    uncounted = dict.fromkeys(routes, 0)
    for name in [*RUNS, UNTYPED]:
        base, work = args.corpus / name, directory / name
        found = dict(sierra=base / "program.sierra.json", casm=base / "program.casm.json",
                     certificate=work / "cert.json", meta=work / "meta.json", costs=work / "costs.json")
        for route in routes:
            if route == "native":
                work = work / "native"
                auto.native_program("2.22.0", name, base / "program.cairo", work, args.checker, args.oracle.resolve(),
                                    (args.hs, args.rust.resolve()))
                found = {key: work / file for key, file in dict(
                    sierra="program.sierra.json", casm="program.casm.json", certificate="cert.json",
                    meta="meta.json", costs="costs.json").items()}
            if name == UNTYPED:
                uncounted[route] = untyped(args.checker, found)
                continue
            calls, names = installed(args.checker, found, work)
            routes[route] += calls
            refused[route] |= names
    for route, calls in routes.items():
        auto.ensure(refused[route] == CHANGES, f"{route}: missing refusal {CHANGES - refused[route]}")
        print(f"Installed checker: {calls} {route} calls listed and counted, {uncounted[route]} of {UNTYPED} "
              "listed and not counted, refused changes of " + ", ".join(sorted(CHANGES)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("--corpus", type=Path, default=CORPUS)
    parser.add_argument("--all", action="store_true", help="also resolve the evidence of every other corpus program")
    parser.add_argument("--checker", type=Path, help="also check the field printed by this hc-check")
    parser.add_argument("--hs", type=Path, help="also check native artifacts, together with --rust")
    parser.add_argument("--rust", type=Path)
    args = parser.parse_args()
    auto.ensure((args.hs is None) == (args.rust is None) and (args.hs is None or args.checker is not None),
                "native receipts require --checker, --hs and --rust")
    # Lean runs in another directory.
    args.corpus = args.corpus.resolve()
    names = sorted(p.parent.name for p in args.corpus.glob("*/program.sierra.json")) if args.all else []
    total = observed = counted = 0
    with tempfile.TemporaryDirectory(prefix="hc-calls-") as directory:
        for name in [*RUNS, UNTYPED, *(n for n in names if n not in RUNS and n != UNTYPED)]:
            base, work = args.corpus / name, Path(directory) / name
            work.mkdir()
            si, casm = base / "program.sierra.json", base / "program.casm.json"
            files = [work / "cert.json", work / "meta.json", work / "costs.json"]
            for path, kind in zip(files, (("cert", "--claims", "registry"), ("gas-meta",), ("gas-costs",)), strict=True):
                run(args.oracle.resolve(), kind[0], si, *kind[1:], "-o", path)
            extra = []
            if name in RUNS:
                code, cert = json.loads(casm.read_bytes()), json.loads(files[0].read_bytes())
                sites = {row["pc"] + 1: i for i, row in enumerate(cert["statements"]) if row["impl"] == "function_call"}
                trials = [Recorder(code, cert["functions"][i]["entry_pc"], xs).record(i, sites) for i, xs in RUNS[name]]
                extra = [work / "runs.json"]
                extra[0].write_text(json.dumps(trials))
            out = lean(si, casm, *files, *extra).splitlines()
            words = out[0].split()
            if words[0] != "hc-call/returned/v1" or words[1] != words[3]:
                raise ValueError(f"{name}: {out[0]}")
            total += int(words[1])
            verdict = out[1].split()
            proved = 0 if verdict[1:] == ["open"] else int(verdict[1])
            if (verdict[0] != returned_calls.COUNTED_CLAIM or name in RUNS and proved != int(words[1])
                    or name == UNTYPED and verdict[1:] != ["open"]):
                raise ValueError(f"{name}: {out[1]}")
            counted += proved
            calls = [line for line in out if line.startswith("call ")]
            observed += len(calls)
            if extra and len(calls) != sum(len(t["calls"]) for t in trials):
                raise ValueError(f"{name}: unreplayed call")
            if extra:
                print(f"{name}: {words[1]} call sites, {len(calls)} replayed calls")
                deepest = max(calls, key=lambda x: int(x.split()[5]))
                print("  " + deepest)
                if name == "recursion_fib" and not any(int(x.split()[7]) >= 2 for x in calls):
                    raise ValueError("no nested recursion was replayed")
                if name == "recursion_fib":
                    # A variant tag of 1 is the panic arm of PanicResult.
                    panics = [x for x in calls if json.loads(x.split(" → ")[1])[-1][0] == 1]
                    if not panics:
                        raise ValueError("no panicking call was replayed")
                    print("  " + panics[-1])
        if args.checker:
            receipts(args, Path(directory))
    print(f"Resolved {total} function_call sites, {counted} proved to return, and replayed {observed} returned calls with every premise.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        raise SystemExit(f"[OBL-CALL] {error}") from None
