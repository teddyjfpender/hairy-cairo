"""Inspect or replay one pinned OS archive. Success covers only the requested checks."""
import argparse
import contextlib
from functools import partial
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import shutil
import sys
import tempfile
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_batch as batch  # noqa: E402
import check_os_records as records  # noqa: E402
import check_os_replay as replay  # noqa: E402
import check_os_snapshot as snapshot  # noqa: E402


def parse(argv):
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("action", choices=["inspect", "replay", "verify"])
    p.add_argument("pie", type=Path, nargs="?")
    p.add_argument("--runner", type=Path)
    p.add_argument("--report", type=Path)
    p.add_argument("--eth", action="append", default=[])
    p.add_argument("--starknet")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--historical", action="store_true")
    mode.add_argument("--require-pinned-program", action="store_true")
    for flag in ("--finalized", "--require-complete", "--check-assumptions", "--lean"):
        p.add_argument(flag, action="store_true")
    a = p.parse_intermixed_args(argv)
    if a.action == "inspect":
        if a.runner or a.check_assumptions or a.lean or a.starknet:
            p.error("use replay or verify for execution checks")
        if not a.pie and a.historical:
            p.error("historical mode requires a pinned archive")
    elif not a.pie or not a.runner:
        p.error("replay and verify require a PIE and --runner")
    if a.require_complete and a.action != "verify":
        p.error("--require-complete requires verify")
    if a.finalized and (not a.eth or a.historical):
        p.error("--finalized requires --eth and the December profile")
    if a.action == "verify":
        a.lean = True
    return a


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def inspect(path, historical, sha):
    if historical:
        replay.need(sha in replay.FIXTURES, "unknown historical PIE")
    from starkware.cairo.bootloaders.hash_program import HashFunction, compute_program_hash_chain
    from starkware.cairo.lang.vm.cairo_pie import CairoPieMetadata
    with zipfile.ZipFile(path) as z:
        replay.need(len(set(z.namelist())) == len(z.namelist()), "duplicate PIE member")
        meta = CairoPieMetadata.Schema().loads(z.read("metadata.json"))
        meta.run_validity_checks()
        _, sizes = batch.relocate(json.loads(z.read("metadata.json")))
        steps = json.loads(z.read("execution_resources.json"))["n_steps"]
        replay.need(type(steps) is int and steps > 0, "invalid step count")
        h = compute_program_hash_chain(meta.program, HashFunction.BLAKE)
        first, last = replay.FIXTURES[sha][:2] if historical else (None, None)
        replay.provenance(sha, historical, h, first, last, steps)
        replay.compare_sites(meta.program, historical)
        return dict(sha256=sha, program_hash=hex(h), main=meta.program.main,
                    words=sizes[0], segment_count=len(sizes), declared_steps=steps)


def run(args, on_replay=None):
    pin = json.loads(snapshot.SNAPSHOT.read_text())
    snapshot.check_lean_fragments()
    data = dict(schema="hc.os.evidence.v1", action=args.action,
                profile="historical" if args.historical else "december",
                snapshot=pin, assumptions={f"O{i}": "unchecked" for i in range(1, 7)},
                deployment_correspondence="open", owner_review="open",
                modular_contract_coverage="excluded", core_checks=[])
    with contextlib.redirect_stdout(sys.stderr):
        providers = []
        for url in args.eth:
            if args.historical:
                replay.check_core(url, True)
                data["core_checks"].append({"historical_bracket": True})
                continue

            call = partial(snapshot.rpc, url)
            receipt = {"archive": snapshot.compare_core(pin, call)}
            if args.finalized:
                receipt["finalized"] = snapshot.compare_core(pin, call, finalized=True)
                providers.append(call)
            data["core_checks"].append(receipt)
        if args.finalized:
            import os_upgrade
            heads = [row["finalized"] for row in data["core_checks"]]
            head = os_upgrade.common_head(heads, providers)
            for row, call in zip(data["core_checks"], providers, strict=True):
                row["route"] = os_upgrade.compare_route(pin, head, call)
    if not args.pie:
        return data
    data["cairo_lang"] = version("cairo-lang")
    snapshot.same("cairo-lang", data["cairo_lang"], pin["cairo_lang"])
    with tempfile.TemporaryDirectory() as tmp:
        pie = Path(tmp) / "input.zip"
        shutil.copyfile(args.pie, pie)
        sha = digest(pie)
        data["archive"] = inspect(pie, args.historical, sha)
        if args.action == "inspect":
            return data
        data["runner_sha256"] = digest(args.runner)
        if args.action == "verify":
            table = Path(tmp) / "reference.txt"
            with table.open("w", encoding="ascii") as out:
                lanes = records.audit(pie, args, records.references(), out)
            missing = sum(sum(r["missing_outputs"]) for r in lanes["records"].values())
            args.reference = (table.resolve(), missing)
            data["lean_memory"] = dict(reference_outputs_filled=missing,
                                       reference_sha256=digest(table), scope="finite builtin tables",
                                       additional_chain_check_default=0,
                                       finished_call_premises="open")
        elif args.lean:
            data["lean_memory"] = dict(reference_outputs_filled=0, scope="original sparse PIE")
        obs, identity = replay.audit(pie, args)
        replay.need(obs["sha256"] == sha and obs["steps"] == data["archive"]["declared_steps"],
                    "inconsistent replay")
        replay.need(not args.lean or obs["lean_steps"] == obs["steps"], "incomplete Lean check")
        data["replay"] = obs
        data["assumptions"] = {k: "observed in this replay" for k in data["assumptions"]}
        if args.action == "verify":
            key, counts, _ = batch.audit(pie, args.historical, allow_empty=True, replay=obs)
            replay.need(key == sha == lanes["sha256"] and obs["blocks"] == lanes["blocks"],
                        "different archives checked")
            data["records"] = lanes["records"]
            data["modular_batches"] = counts
        replay.need(digest(pie) == sha and digest(args.runner) == data["runner_sha256"],
                    "inputs changed during verification")
        if on_replay is not None:
            on_replay(obs, identity)
    return data


def main(argv):
    args = parse(argv)
    report = json.dumps(run(args), sort_keys=True, indent=2)
    if args.report:
        with args.report.open("x", encoding="utf-8") as out:
            print(report, file=out)
    print(report)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except Exception as e:
        sys.exit(f"OS evidence check failed ({type(e).__name__}) {e}")
