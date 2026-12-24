"""The board: one scoreboard over every program hairy-cairo knows (bench/board/README.md).

Programs: the conformance corpus, bench/programs, bench/parity, the bench/o1 workloads and the
cairo-compiler-challenge workloads (bench/board/programs). Each runs in two gas modes, unmetered
(compiled with gas disabled) and metered (automatic withdraw_gas, 2^40 gas), on:

  upstream   cairo-lang 2.22.0 (bench/o1/runner, o1-run)
  fork       starknet-innovation/cairo 953a81e (o1-run-fork)
  o1         hc-opt (O1) on upstream's Sierra, lowered by upstream (falls back to upstream's Sierra
             when hc-opt refuses or upstream cannot lower or run its output)
  hairy      o1, then the rule o2 of hc-opt with certified-or-refuse: `hc-check casm-o2` checks its
             output; a rejected function is left out and the rule runs again until the checker accepts
             (or nothing is rewritten). Only accepted output is scored.
  hairy_strict  use only checker-accepted O1, retrying without range elimination when needed
  On untouched metered inputs the strict arm also tries checked gas-preserving stack compaction.
  Both pipelines first try the rules fold and product on the original unmetered program. Otherwise they try power and unroll on unmetered O2 results, then superopt and compact, replaying each accepted change. Each of these goes through `hc optimize --rules`.
  cairo0     the strongest Cairo 0 variant where one exists (bench/o1/cairo0, bench/cairo0/cairo0),
             output I/O excluded (bench/o1/c0_run.py)

Every hairy, hairy_strict and o1 output must return upstream's status and values on every input
of its differential set, or the script aborts. In the metered mode, the O2 step must leave the gas
consumed equal to O1's (gas-exact, measured), and each row records the composed gas relation.

Usage (repository root):  python3 -I bench/board/run.py [--only SUBSTR]... [--jobs N] [--mode M]
Environment: as bench/o2/run.py (O1_RUN, O1_RUN_FORK, O2_RUN, HC, HC_OPT, HC_CHECK, C0_PYTHON,
UPSTREAM_CORELIB, FORK_CORELIB) and BOARD_WORK (scratch directory).
Writes results.json and BOARD.md under --output-dir (default bench/board).
--release checks both external baselines, complete coverage and resource floors before writing.
Filtered runs write only a scratch report.
"""

import argparse
import concurrent.futures
from hashlib import sha256
import json
import math
import os
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(REPO / "tools"))
from fetch_corelib import CURRENT, verify_tree  # noqa: E402
from _optimizer import Declined, casm_loops, rewrite, sierra_rules  # noqa: E402
from release_corpus import CORPUS, verify as verify_corpus  # noqa: E402

RUNNERS = REPO / "build/runners/release"
O1_RUN = os.environ.get("O1_RUN", str(RUNNERS / "o1-run"))
O1_RUN_FORK = os.environ.get("O1_RUN_FORK", str(RUNNERS / "o1-run-fork"))
O2_RUN = os.environ.get("O2_RUN", str(RUNNERS / "o2-run"))
HC_CHECK = os.environ.get("HC_CHECK", str(REPO / "checker/.lake/build/bin/hc-check"))
C0_PYTHON = os.environ.get("C0_PYTHON")
UPSTREAM_CORELIB = os.environ.get(
    "UPSTREAM_CORELIB", str(Path.home() / ".cache/hairy-cairo/cairo-2.22.0/corelib/src")
)
FORK_CORELIB = os.environ.get("FORK_CORELIB", str(REPO / "build/fork/corelib/src"))
WORK = Path(os.environ.get("BOARD_WORK", REPO / "build/board")).resolve()
C0_RUN = REPO / "bench/o1/c0_run.py"
GAS = 1 << 40
MODES = ("unmetered", "metered")
FORK_REVISION = "953a81ec181d48684dd4ba1b85e6357a47274213"
CAIRO0_VERSION = "0.14.0.1"
# Variants of the rule o2 tried in order; within each, rejected functions are skipped one by one.
O2_LADDER = {
    "o2": "",
    "o2_checked": "no-inline,no-dead-ret",
    # review 3's rewrite set (every r4 rewrite off), the last resort before no O2 at all
    "o2_r3": "no-exit-dup,no-bound,no-inline,no-mid-copies,no-ptr,no-dead-ret",
}
SKIP_ROUNDS = 12
O1_LADDER = {
    "unmetered": [(True, "stores"), (False, "stores"), (True, "peel"), (False, "peel")],
    "metered": [(True, "peel"), (False, "peel")],
}

# bench/o1 workloads: reference n, differential inputs, Cairo 0 variants (as bench/o2/run.py)
O1_WORKLOADS = {
    "felt_loop": (1000, [0, 1, 2, 7, 64], ["felt_loop_affine"]),
    "fib": (1000, [0, 1, 2, 7, 64], ["fib_ap3"]),
    "recurrence": (256, [0, 1, 2, 7, 64], ["recurrence_expert", "recurrence_loop"]),
    "u128_checked": (300, [0, 1, 2, 7, 64], ["u128_checked", "u128_checked_loop", "u128_checked_inline"]),
    "div12289": (256, [0, 1, 2, 7, 257], ["div12289_expert", "div12289_loop"]),
    "pedersen_chain": (64, [0, 1, 2, 7], ["pedersen_chain_expert"]),
    "poseidon_chain": (64, [0, 1, 2, 7], ["poseidon_chain_expert"]),
}


def discover():
    """name -> program: source, reference args, alternate arg sets, Cairo 0 variants."""
    progs = {}

    def inputs_of(d):
        f = d / "inputs.json"
        if not f.exists():
            return [], []
        j = json.loads(f.read_text())
        return j["reference"], [j["alternate"]]

    for d in sorted(CORPUS.iterdir()):
        if (d / "program.cairo").exists():
            progs[f"corpus/{d.name}"] = {"src": d / "program.cairo", "ref": [], "alts": [], "cairo0": []}
    for d in sorted((REPO / "bench/programs").iterdir()):
        if (d / "program.cairo").exists():
            ref, alts = inputs_of(d)
            progs[f"programs/{d.name}"] = {"src": d / "program.cairo", "ref": ref, "alts": alts, "cairo0": []}
    # Keep fallback costs in the same record as reference-input wins.
    edges = {
        "array_sort": [["0"], ["1"], ["2"], ["3"], ["13"], ["33"]],
        "dict_transfers": [["8", "8", "0"], ["8", "8", "88"], ["8", "8", "89"],
                           ["7", "3", "100"], ["0", "0", "0"]],
        "u128_checked": [["0", "1", "0"], ["1", "0", "4294967295"], ["2", "4294967296", "0"]],
        "div12289": [["0", "0", "0"], ["1", "0", "0"], ["2", "4294967295", "1"]],
        "recurrence": [["12289", "0"], ["12289", "1"], ["4294967295", "1"]],
    }
    for d in sorted((REPO / "bench/parity").iterdir()):
        if (d / "program.cairo").exists():
            ref, alts = inputs_of(d)
            alts += edges.get(d.name, [])
            c0 = [
                {"file": f, "inputs": []}
                for f in (REPO / f"bench/cairo0/cairo0/{d.name}.cairo", REPO / f"bench/cairo0/cairo0/{d.name}_expert.cairo")
                if f.exists()
            ]
            progs[f"parity/{d.name}"] = {"src": d / "program.cairo", "ref": ref, "alts": alts, "cairo0": c0}
    for name, (n, diff, variants) in O1_WORKLOADS.items():
        progs[f"o1/{name}"] = {
            "src": REPO / f"bench/o1/workloads/{name}.cairo",
            "ref": [str(n)],
            "alts": [[str(k)] for k in diff],
            "cairo0": [{"file": REPO / f"bench/o1/cairo0/{v}.cairo", "inputs": [f"n={n}"]} for v in variants],
        }
    for d in sorted((HERE / "programs").iterdir()):
        if (d / "program.cairo").exists():
            ref, alts = inputs_of(d)
            progs[f"ccc/{d.name}"] = {"src": d / "program.cairo", "ref": ref, "alts": alts, "cairo0": []}
    return progs


def show(cmd):
    # Record portable commands even when the binaries were copied aside
    # while testing another build. Preserve arguments relative to the repo.
    text = " ".join(map(str, cmd)).replace(str(WORK), "$BOARD_WORK")
    for key in ("O1_RUN_FORK", "O1_RUN", "O2_RUN", "UPSTREAM_CORELIB", "HC_CHECK", "HC_OPT", "HC", "FORK_CORELIB"):
        if path := os.environ.get(key):
            text = text.replace(path, "$" + key)
    if C0_PYTHON:
        text = text.replace(C0_PYTHON, "$C0_PYTHON")
    return text.replace(f"{REPO}/", "").replace(str(Path.home()), "~")


class Failed(Exception):
    pass


def sh(cmd, *, ok=(0,), timeout=600):
    try:
        out = subprocess.run([str(c) for c in cmd], cwd=REPO, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired as e:
        raise Failed(f"timeout after {timeout} s: {show(cmd)}") from e
    if out.returncode not in ok:
        lines = (out.stderr.strip() or out.stdout.strip()).splitlines()
        diagnostic = next((line for line in lines if line.startswith("error[")),
                          lines[-1] if lines else "no diagnostic")
        raise Failed(f"exit {out.returncode}: {show([diagnostic])[:400]}")
    return out


def jline(out):
    return json.loads(out.stdout.strip().splitlines()[-1])


def cabal_bin(target):
    env = dict(os.environ)
    if Path("/Library/Developer/CommandLineTools/usr/bin/ld").exists():
        env["DEVELOPER_DIR"] = "/Library/Developer/CommandLineTools"
    out = subprocess.run(["cabal", "list-bin", "--offline", target], cwd=REPO / "hs", capture_output=True, text=True, env=env)
    if out.returncode:
        raise SystemExit(out.stderr)
    return out.stdout.strip()


def shape(r):
    b = dict(r.get("builtins", {}))
    return {
        "status": r["status"],
        "values": r["values"],
        "steps": r["steps"],
        "memory_holes": r["memory_holes"],
        "range_check": b.get("range_check_builtin", 0),
        "builtins": b,
        "builtin_instances_other": sum(v for k, v in b.items() if k != "range_check_builtin"),
        "bytecode_len": r["bytecode_len"],
        **({"gas_consumed": int(r["gas_consumed"])} if r.get("gas_consumed") is not None else {}),
        **({"gas_counter": int(r["gas_counter"])} if r.get("gas_counter") is not None else {}),
    }


def same(a, b):
    return (a["status"], a["values"]) == (b["status"], b["values"])


def gas_args(mode):
    return ["--available-gas", str(GAS)] if mode == "metered" else []


def one(name, prog, mode, tools):
    """Every arm of one program in one gas mode."""
    w = WORK / mode / name.replace("/", "__")
    w.mkdir(parents=True, exist_ok=True)
    gas = ["--gas"] if mode == "metered" else []
    row = {"program": name, "mode": mode, "input": prog["ref"], "commands": {}, "notes": [],
           "source_sha256": sha256(prog["src"].read_bytes()).hexdigest()}
    base = w / "base.sierra.json"
    try:
        sh([O1_RUN, "sierra", prog["src"], "--corelib", UPSTREAM_CORELIB, *gas, "-o", base])
    except Failed as e:
        row["skipped"] = f"upstream cannot compile in this mode: {e}"
        return row
    argv = lambda args: [x for a in args for x in ("--arg", a)]  # noqa: E731
    inputs = [prog["ref"], *prog["alts"]]

    def up(args):
        return shape(jline(sh([O1_RUN, "run", base, *argv(args), *gas_args(mode)])))

    try:
        ref = {tuple(a): up(a) for a in inputs}
    except Failed as e:
        row["skipped"] = f"upstream cannot run: {e}"
        return row
    row["sierra_sha256"] = sha256(base.read_bytes()).hexdigest()
    arms = {"upstream": ref[tuple(prog["ref"])]}
    row["commands"]["upstream"] = show([O1_RUN, "run", base, *argv(prog["ref"]), *gas_args(mode)])
    def profile(sierra, casm):
        """Re-run the exact strict output with the cost table and in standalone mode."""
        if mode != "unmetered":
            # A checked strict rewrite must preserve observable gas on
            # every input. Identity already uses the reference program.
            if sierra != base or (casm is not None and casm != w / "base.casm.json"):
                for a in inputs:
                    command = [O2_RUN, "run", sierra, *(["--casm", casm] if casm else []),
                               *argv(a), *gas_args(mode)]
                    result = shape(jline(sh(command)))
                    if any(result.get(k) != ref[tuple(a)].get(k)
                           for k in ("status", "values", "gas_counter", "gas_consumed")):
                        raise SystemExit(f"{name}: strict metered result differs on {a}")
            return
        cmd = [O2_RUN, "run", sierra, *(["--casm", casm] if casm else []), *argv(prog["ref"]), "--memory-profile"]
        raw = jline(sh(cmd))
        paired = raw["memory_profile"]
        if shape(raw) != arms["hairy_strict"] or paired["stock_holes"] != raw["memory_holes"]:
            raise SystemExit(f"{name}: memory profile did not reproduce the strict run")
        row["commands"]["memory_profile"] = show(cmd)
        row["memory_profile"] = paired
        # The VM checks the return, gas counter, builtin counts and step
        # count on both runs. Read the actual standalone hole count.
        if paired["standalone_holes"] is not None:
            arms["standalone"] = shape(raw) | {"memory_holes": paired["standalone_holes"]}

    # fork
    fork = w / "fork.sierra.json"
    try:
        sh([O1_RUN_FORK, "sierra", prog["src"], "--corelib", FORK_CORELIB, *gas, "-o", fork])
        f = shape(jline(sh([O1_RUN_FORK, "run", fork, *argv(prog["ref"]), *gas_args(mode)])))
        if same(f, arms["upstream"]):
            arms["fork"] = f
        else:
            row["notes"].append(f"fork returns {f['status']} {f['values']}, not upstream's")
    except (Failed, FileNotFoundError) as e:
        row["notes"].append(f"fork: {e}")

    def agrees(sierra, casm=None, *, preserve_gas=False):
        """The candidate returns upstream's status and values on every input (o2-run)."""
        for a in inputs:
            cmd = [O2_RUN, "run", sierra, *(["--casm", casm] if casm else []), *argv(a), *gas_args(mode)]
            try:
                r = shape(jline(sh(cmd)))
            except Failed as e:
                return f"{a}: {e}"
            if preserve_gas and mode == "metered":
                original = shape(jline(sh([O2_RUN, "run", sierra, *argv(a), *gas_args(mode)])))
                if r.get("gas_consumed") != original.get("gas_consumed"):
                    return f"{a}: O2 changed gas consumption"
            if mode == "unmetered" and r.get("gas_counter") != ref[tuple(a)].get("gas_counter"):
                return f"{a}: returned gas token differs from upstream"
            if not same(r, ref[tuple(a)]):
                return f"{a}: {r['status']} {r['values']} != {ref[tuple(a)]['status']} {ref[tuple(a)]['values']}"
        return None

    # O1: the first configuration of the ladder whose output upstream lowers and that agrees with
    # upstream on every input. Metered programs use only `peel` (gas-monotone): `stores` is
    # gas-excess, which ADR 0009 decision 8 does not score in the contract arm.
    o1 = base
    o1_report = None
    o1_cmd = None
    validation = "--no-gas" if mode == "unmetered" else "--allow-metered"
    for cfg in O1_LADDER[mode]:
        ranges, entry = cfg
        label = f"{'range, ' if ranges else ''}loop {entry}"
        cand = w / f"o1.{entry}.{'on' if ranges else 'off'}.sierra.json"
        try:
            rep = sierra_rules(tools["opt"], base, cand, ranges, entry, validation)
            if not any(lp.get("applied") for lp in rep.get("loops", [])) and not any(r.get("rewrites") for r in rep.get("ranges", [])):
                row["notes"].append(f"o1 {label}: nothing rewritten")
                continue
            sh([O2_RUN, "casm", *gas, cand, "-o", w / "o1.casm.json"])
            bad = agrees(cand)
            if bad:
                raise Failed(f"O1 output differs from upstream: {bad}")
        except (Failed, Declined) as e:
            row["notes"].append(f"o1 {label} not used: {e}")
            continue
        o1, o1_report, o1_cmd = cand, rep, cfg
        break
    o1_applied = o1 != base
    row["o1"] = {
        "applied": o1_applied,
        "gas_relation": (o1_report or {}).get("gas_relation") if o1_applied else "identity",
        "loops": (o1_report or {}).get("loops", []),
        "config": o1_cmd and commands(o1_report),
    }
    # O1 can still be measured even when the IR exporter refuses a program.
    arms["o1"] = shape(jline(sh([O2_RUN, "run", o1, *argv(prog["ref"]), *gas_args(mode)])))
    # upstream's CASM (o1-loop's reference) and O1's CASM
    try:
        sh([O2_RUN, "casm", *gas, base, "-o", w / "base.casm.json"])
    except Failed as e:
        row["o2"] = {"status": "unsupported", "reason": f"o2-run casm: {e}"}
        arms["hairy"] = arms["o1"]
        arms["hairy_strict"] = arms["upstream"]
        profile(base, None)
        row["o1"]["o1_loop"] = "no executable reference"
        row["arms"] = arms
        return finish(row, prog, mode, ref)
    o1_casm = w / "o1.casm.json" if o1_applied else w / "base.casm.json"
    if o1_applied:
        chk = sh([HC_CHECK, "o1-loop", w / "base.casm.json", o1_casm], ok=(0, 1))
        row["o1"]["o1_loop"] = verdict(chk, o1_casm, "o1-loop")
    else:
        row["o1"]["o1_loop"] = "not applicable"

    def checked_pass(stage, sierra, casm, record, tag, before, *, preserve_gas=False):
        if preserve_gas:
            if mode != "metered" or stage != "compact" or sierra != base or casm != w / "base.casm.json":
                raise SystemExit("metered compaction requires the original metered lowering")
        elif mode != "unmetered":
            return casm, before
        output, cert = w / f"{tag}.{stage}.casm.json", w / f"{tag}.{stage}.cert.json"
        cmd = ["hc", "optimize", sierra, "--sierra", "--ir", casm, "--no-gas", "--rules", stage]
        if preserve_gas:
            # The engine takes metered code only from its own checked lowering.
            cmd = [tools["opt"], "make", stage, sierra, casm]
            made = sh([*cmd, "--sites", '{"program":""}'], ok=(0, 3))
            changed = made.returncode == 0
            if changed:
                proposal = json.loads(made.stdout)
                output.write_text(json.dumps(proposal["program"]))
                cert.write_text(json.dumps(proposal["witness"]))
                check = sh([HC_CHECK, "casm-superopt", sierra, casm, output, cert], ok=(0, 1))
                answer = verdict(check, cert, "casm-superopt")
                if not answer.startswith("accepted"):
                    record[stage] = {"status": "declined", "reason": answer[-220:]}
                    return casm, before
        else:
            changed = rewrite(tools["hc"], tools["opt"], HC_CHECK, stage, sierra, casm, output, cert)
        if not changed:
            record[stage] = {"status": "declined", "reason": "no accepted rewrite"}
            return casm, before
        checker = "casm-superopt" if stage == "compact" else f"casm-{stage}"
        replay = [HC_CHECK, checker, sierra, casm, output, cert]
        if not verdict(sh(replay), cert, checker).startswith("accepted"):
            raise SystemExit(f"{name}: {stage} rewrite lacks replayable evidence")
        # The metered loop below compares the entire record with the
        # reference input. Avoid launching the VM twice per output.
        bad = None if preserve_gas else agrees(sierra, output)
        if bad:
            raise SystemExit(f"{name}: checker accepted a {stage} miscompile ({bad})")
        zero_range = stage == "power" and any(
            item.get("kind") == "zero_range" for item in json.loads(cert.read_bytes())["loops"])
        samples = []
        for args in inputs:
            result = shape(jline(sh([O2_RUN, "run", sierra, "--casm", output, *argv(args), *gas_args(mode)])))
            if preserve_gas:
                prior = ref[tuple(args)]
                if (not same(result, prior) or result.get("gas_consumed") != prior.get("gas_consumed")
                        or result["memory_holes"] > prior["memory_holes"]
                        or result["bytecode_len"] >= prior["bytecode_len"]):
                    raise SystemExit(f"{name}: metered compaction changed the result, charges or costs on {args}")
            else:
                prior = shape(jline(sh([O2_RUN, "run", sierra, "--casm", casm, *argv(args)])))
            if (result.get("gas_counter") != prior.get("gas_counter") or
                    (stage == "fold" and json.loads(cert.read_bytes())["kind"] == "ledger"
                     and prior.get("gas_counter") is None)):
                raise SystemExit(f"{name}: {stage} did not preserve the returned gas token on {args}")
            if zero_range and (prior["range_check"], result["range_check"]) != (1, 0):
                raise SystemExit(f"{name}: zero range must eliminate exactly one check on {args}")
            def fixed_builtins(r):
                change_rc = zero_range or stage == "product" or (
                    stage == "fold" and json.loads(cert.read_bytes())["kind"] != "second_order")
                return {k: v for k, v in r["builtins"].items()
                        if not change_rc or k != "range_check_builtin"}
            if fixed_builtins(result) != fixed_builtins(prior):
                raise SystemExit(f"{name}: {stage} changed a preserved builtin count on {args}")
            samples.append({"input": args, "before_steps": prior["steps"], "before_range_check": prior["range_check"],
                            "before_memory_holes": prior["memory_holes"], "after": result})
        record[stage] = {"status": "checked", "command": show(cmd), "check": show(replay),
                           "before": before, "samples": samples}
        if stage == "fold":
            record[stage]["kind"] = json.loads(cert.read_bytes())["kind"]
        if stage in ("superopt", "compact"):
            if any(r["after"]["steps"] > r["before_steps"] for r in samples):
                raise SystemExit(f"{name}: {stage} increased VM steps")
            if samples[0]["after"]["bytecode_len"] > before["bytecode_len"]:
                raise SystemExit(f"{name}: {stage} increased bytecode size")
        if zero_range:
            record[stage]["zero_range"] = True
        return output, samples[0]["after"]

    def o2_arm(sierra, casm_in, tag):
        """The rule o2 with certified-or-refuse; returns the result, record and executed code."""
        rec = {"attempts": []}
        for label, variant in O2_LADDER.items():
            skip = []
            for _ in range(SKIP_ROUNDS):
                out_casm = w / f"{tag}.{label}.casm.json"
                cert = w / f"{tag}.{label}.cert.json"
                # The board checks each raw candidate itself before scoring it.
                try:
                    rep = casm_loops(tools["opt"], sierra, casm_in, out_casm, cert, variant, skip)
                except Declined as e:
                    rec["attempts"].append({"config": label, "skip": list(skip), "result": f"o2 declined: {e}"})
                    break
                applied = [lp["function"] for lp in rep["loops"] if lp["applied"]]
                callers = sorted({i["caller"] for i in rep["inlined"]})
                rec["loops"] = [{"function": lp["function"], "applied": lp["applied"], **({} if lp["applied"] else {"reason": lp["reason"]})} for lp in rep["loops"]]
                if not applied and not callers:
                    rec["attempts"].append({"config": label, "skip": list(skip), "result": "nothing rewritten"})
                    break
                chk = sh([HC_CHECK, "casm-o2", casm_in, out_casm, cert], ok=(0, 1), timeout=300)
                v = verdict(chk, cert, "casm-o2")
                rec["attempts"].append({"config": label, "skip": list(skip), "rewritten": sorted(set(applied) | set(callers)), "casm_o2": v})
                if chk.returncode == 0 and v.startswith("accepted"):
                    bad = agrees(sierra, out_casm, preserve_gas=True)
                    if bad:
                        # the checker accepted an output that disagrees: never score it, abort loudly
                        raise SystemExit(f"{name}/{mode}/{tag}: casm-o2 ACCEPTED a miscompile ({bad}); {commands(rep)}")
                    res = shape(jline(sh([O2_RUN, "run", sierra, "--casm", out_casm, *argv(prog["ref"]), *gas_args(mode)])))
                    rec.update(status="certified", config=label, skipped=list(skip), rewritten=sorted(set(applied) | set(callers)), command=commands(rep), check=show([HC_CHECK, "casm-o2", casm_in, out_casm, cert]))
                    for stage in ("power", "unroll", "superopt", "compact"):
                        out_casm, res = checked_pass(stage, sierra, out_casm, rec, tag, res)
                    return res, rec, out_casm
                m = re.search(r"rejected: (.+?)(?: \((?:old|new|base)\))?: ", v)
                if not m or m.group(1) in skip:
                    rec["attempts"][-1]["result"] = "rejected, no function to drop"
                    break
                skip.append(m.group(1))
        nothing = all(a.get("result") == "nothing rewritten" or str(a.get("result", "")).startswith("o2 declined") for a in rec["attempts"])
        rec["status"] = "no-rewrite" if nothing else "refused"
        # Stack compaction also applies to straight-line functions. Keep
        # the pre-pass output even when every O2 candidate was refused.
        if mode == "unmetered":
            before = shape(jline(sh([O2_RUN, "run", sierra, "--casm", casm_in, *argv(prog["ref"])])))
            after, result = checked_pass("superopt", sierra, casm_in, rec, tag, before)
            after, result = checked_pass("compact", sierra, after, rec, tag, result)
            if after != casm_in:
                return result, rec, after
        return None, rec, casm_in

    # All specializations start at the original Sierra statement boundaries.
    # The checker independently re-derives the candidate and preserved code.
    if mode == "unmetered":
        source = base.read_text()
        for stage, markers, status in [
            ("fold", ("int_range_pop_front", "array_slice", "felt252_dict_squash", "felt252_is_zero"), "guarded"),
            ("product", ("u128_guarantee_mul",), "specialized"),
        ]:
            if not any(token in source for token in markers):
                continue
            record = {"status": status}
            target, result = checked_pass(stage, base, w / "base.casm.json", record, "base", arms["upstream"])
            if record[stage]["status"] == "checked":
                row["o2"] = record
                arms["hairy"] = arms["hairy_strict"] = result
                profile(base, target)
                row["arms"] = arms
                return finish(row, prog, mode, ref)
            row[stage + "_declined"] = record[stage]["reason"]

    res, rec, target = o2_arm(o1, o1_casm, "o2")
    row["o2"] = rec
    arms["hairy"] = res or arms["o1"]
    if mode == "metered" and res is not None and res.get("gas_consumed") != arms["o1"].get("gas_consumed"):
        raise SystemExit(f"{name}/metered: O2 changed the gas consumed ({arms['o1'].get('gas_consumed')} -> {res.get('gas_consumed')})")
    # hairy_strict: O1 only where o1-loop accepts it
    if o1_applied and not row["o1"]["o1_loop"].startswith("accepted"):
        strict_source, strict_casm = base, w / "base.casm.json"
        # A refused O1-RANGE may hide a checkable O1-LOOP in the same program.
        for idx, cfg in enumerate(O1_LADDER[mode]):
            if cfg[0] or cfg == o1_cmd:
                continue
            cand = w / f"o1-strict-{idx}.sierra.json"
            c = w / f"o1-strict-{idx}.casm.json"
            try:
                report = sierra_rules(tools["opt"], base, cand, *cfg, validation)
                if not any(lp["applied"] for lp in report.get("loops", [])):
                    continue
                sh([O2_RUN, "casm", *gas, cand, "-o", c])
                check = [HC_CHECK, "o1-loop", w / "base.casm.json", c]
                if not verdict(sh(check, ok=(0, 1)), c, "o1-loop").startswith("accepted"):
                    continue
            except (Failed, Declined) as err:
                row["notes"].append(f"strict O1 retry: {err}")
                continue
            bad = agrees(cand)
            if bad:
                raise SystemExit(f"{name}: checker accepted a strict O1 miscompile ({bad})")
            strict_source, strict_casm = cand, c
            row["o1_strict"] = {"config": commands(report), "check": show(check),
                                "gas_relation": report.get("gas_relation")}
            break
        res_s, rec_s, target = o2_arm(strict_source, strict_casm, "o2s")
        row["o2_strict"] = rec_s
        if mode == "metered" and res_s is not None and res_s.get("gas_consumed") != arms["upstream"].get("gas_consumed"):
            raise SystemExit(f"{name}/metered: strict O2 changed the gas consumed")
        arms["hairy_strict"] = res_s or shape(jline(sh([
            O2_RUN, "run", strict_source, *argv(prog["ref"]), *gas_args(mode)])))
    else:
        arms["hairy_strict"] = arms["hairy"]
        strict_source = o1
    if mode == "metered" and strict_source == base and target == w / "base.casm.json":
        target, arms["hairy_strict"] = checked_pass(
            "compact", base, target, row.get("o2_strict", row["o2"]), "metered",
            arms["hairy_strict"], preserve_gas=True)
    profile(strict_source, target)
    row["arms"] = arms
    return finish(row, prog, mode, ref)


def commands(report):
    return " && ".join(map(show, report["commands"]))


def verdict(proc, path, stage):
    # Verify both the emitted path and the checker entry. A stale
    # acceptance line for another file or another proof cannot qualify.
    if proc.returncode == 0:
        tag = f"{path}: accepted: {stage}, "
        if not proc.stdout.startswith(tag) or "rejected:" in proc.stdout + proc.stderr:
            raise SystemExit(f"{path}: missing acceptance from {stage}")
        return proc.stdout.splitlines()[0][len(str(path)) + 2:][:600]
    diagnostic = (proc.stderr or proc.stdout).strip()
    if "accepted:" in proc.stdout + proc.stderr:
        raise SystemExit(f"{path}: contradictory checker result for {stage}")
    return "rejected: " + diagnostic.split("rejected: ", 1)[-1][:580]


def finish(row, prog, mode, ref):
    arms = row["arms"]
    if mode == "unmetered" and prog["cairo0"] and C0_PYTHON and Path(C0_PYTHON).is_file():
        c0 = {}
        for v in prog["cairo0"]:
            cmd = [C0_PYTHON, "-I", C0_RUN, v["file"], *[x for i in v["inputs"] for x in ("--input", i)]]
            try:
                r = jline(sh(cmd, timeout=900))
            except Failed as e:
                row["notes"].append(f"cairo0 {v['file'].name}: {e}")
                continue
            if r["values"] != arms["upstream"]["values"]:
                row["notes"].append(f"cairo0 {v['file'].name}: values {r['values']} differ from upstream's; not compared")
                continue
            c0[v["file"].stem] = shape(r) | {"output_io": r.get("output_io"), "command": show(cmd)}
        if c0:
            best = min(c0, key=lambda k: (c0[k]["steps"], k))
            row["cairo0_best"] = best
            arms["cairo0"] = c0[best]
            row["cairo0_variants"] = {k: v["steps"] for k, v in c0.items()}
    up = arms["upstream"]
    row["ratios_steps"] = {a: round(r["steps"] / up["steps"], 4) for a, r in arms.items() if up["steps"]}
    if "cairo0" in arms:
        row["ratios_steps_vs_cairo0"] = {a: round(r["steps"] / arms["cairo0"]["steps"], 4) for a, r in arms.items()}
    if mode == "metered":
        rel_o1 = row.get("o1", {}).get("gas_relation", "identity")
        gas = {a: r.get("gas_consumed") for a, r in arms.items() if a != "cairo0"}
        measured = all(gas[a] is not None for a in ("upstream", "o1", "hairy"))
        composed = rel_o1 if rel_o1 != "identity" else "gas-exact"
        row["gas_relation"] = {
            "o1": rel_o1,
            "o2": "gas-exact" if measured else "unmeasured",
            "composed": composed if measured else "unmeasured",
            "gas_consumed": gas,
        }
    return row


def geomean(xs):
    xs = [x for x in xs if x and x > 0]
    return round(math.exp(sum(map(math.log, xs)) / len(xs)), 4) if xs else None


def resources(group, arm="hairy_strict"):
    """ADR 0009. Zero baselines are counted explicitly even when a ratio is undefined."""
    pairs = [(r["program"], r["arms"][arm], r["arms"]["cairo0"]) for r in group]
    keys = {k for _, a, b in pairs for side in (a, b) for k in side["builtins"]}
    metrics = ["steps", "memory_holes", *sorted(keys), "bytecode_len"]
    def cost(r, metric):
        return r["builtins"].get(metric, 0) if metric in keys else r[metric]
    totals = {}
    violations = {}
    for metric in metrics:
        values = [(cost(a, metric), cost(b, metric)) for _, a, b in pairs]
        positive = [a/b for a, b in values if a > 0 and b > 0]
        totals[metric] = {
            "at_or_below": sum(a <= b for a, b in values),
            "positive_ratios": len(positive),
            "geomean_positive": geomean(positive),
            "zero_baseline_exceeded": sum(b == 0 and a > b for a, b in values),
        }
    for name, a, b in pairs:
        over = [k for k in metrics if k != "bytecode_len" and cost(a, k) > cost(b, k)]
        if over:
            violations[name] = over
    return {"rows": len(pairs), "at_parity": len(pairs)-len(violations), "metrics": totals,
            "above_baseline": violations}


def summarise(rows):
    s = {}
    for mode in MODES:
        rs = [r for r in rows if r["mode"] == mode and "arms" in r]
        arms = ["fork", "o1", "hairy", "hairy_strict"]
        g = {a: geomean([r["arms"][a]["steps"] / r["arms"]["upstream"]["steps"]
                         for r in rs if a in r["arms"]]) for a in arms}
        c0rows = [r for r in rs if "cairo0" in r["arms"]]
        def comparison(group):
            values = {a: geomean([r["arms"][a]["steps"] / r["arms"]["cairo0"]["steps"]
                                   for r in group if a in r["arms"]]) for a in ["upstream", *arms]}
            return values | {"rows": len(group)}
        g0 = comparison(c0rows)
        runtime = [r for r in c0rows if r["program"].startswith("o1/")]
        # The seven O1 kernels also appear in the multi-argument parity suite.
        # Prefer the O1 comparison for the single-row-per-kernel aggregate.
        runtime_names = {r["program"].split("/")[-1] for r in runtime}
        distinct = runtime + [r for r in c0rows if r["program"].split("/")[-1] not in runtime_names]
        st = {}
        for r in rs:
            k = r.get("o2", {}).get("status", "unsupported")
            st[k] = st.get(k, 0) + 1
        loops_found = sum(len(r.get("o2", {}).get("loops", [])) for r in rs)
        loops_cert = sum(len([f for f in r["o2"].get("rewritten", [])]) for r in rs if r.get("o2", {}).get("status") == "certified")
        reasons = {}
        for r in rs:
            for lp in r.get("o2", {}).get("loops", []):
                if not lp["applied"]:
                    key = re.sub(r"\d+", "N", lp["reason"])[:90]
                    reasons[key] = reasons.get(key, 0) + 1
        s[mode] = {
            "programs": len(rs),
            "skipped": [r["program"] for r in rows if r["mode"] == mode and "skipped" in r],
            "geomean_steps_vs_upstream": g,
            "geomean_steps_vs_cairo0": g0,
            "runtime_geomean_steps_vs_cairo0": comparison(runtime),
            "strict_resources_vs_cairo0": resources(c0rows),
            "distinct_resources_vs_cairo0": resources(distinct),
            "standalone_runs": sum("standalone" in r["arms"] for r in rs),
            "distinct_standalone_vs_cairo0": resources(
                [r for r in distinct if "standalone" in r["arms"]], "standalone"),
            "strict_at_or_below_cairo0": sum(r["arms"]["hairy_strict"]["steps"] <= r["arms"]["cairo0"]["steps"] for r in c0rows),
            **{"strict_" + stage: [r["program"] for r in rs if
                                    r.get("o2_strict", r.get("o2", {})).get(stage, {}).get("status") == "checked"]
               for stage in ("fold", "product", "power", "unroll", "superopt", "compact")},
            "distinct_geomean_steps_vs_cairo0": comparison(distinct),
            "strict_faster_than_upstream": sum(r["arms"]["hairy_strict"]["steps"] < r["arms"]["upstream"]["steps"] for r in rs),
            "strict_slower_than_upstream": [r["program"] for r in rs if r["arms"]["hairy_strict"]["steps"] > r["arms"]["upstream"]["steps"]],
            "hairy_better_than_upstream": sum(1 for r in rs if r["arms"]["hairy"]["steps"] < r["arms"]["upstream"]["steps"]),
            "hairy_worse_than_upstream": sum(1 for r in rs if r["arms"]["hairy"]["steps"] > r["arms"]["upstream"]["steps"]),
            "hairy_at_or_below_cairo0": sum(1 for r in c0rows if r["arms"]["hairy"]["steps"] <= r["arms"]["cairo0"]["steps"]),
            "o2_status": st,
            "o2_loops_seen": loops_found,
            "o2_functions_certified": loops_cert,
            "o2_loop_refusal_reasons": dict(sorted(reasons.items(), key=lambda kv: -kv[1])),
            "totals_steps": {a: sum(r["arms"][a]["steps"] for r in rs if a in r["arms"]) for a in ["upstream", "o1", "hairy", "hairy_strict"]},
        }
    return s


def md(doc):
    flag = " --release" if doc.get("baselines") else ""
    lines = [
        "# Benchmark board", "",
        f"Generated with Cairo {doc['cairo_version']} by `python3 -I bench/board/run.py{flag}`. "
        "See [method and limits](README.md) and [raw data](results.json).", "",
        "`hairy` allows unchecked O1 rewrites. `strict` requires checker acceptance of O1 rewrites. "
        "Both require checker acceptance of O2, powering, typed range specialization, unrolling, narrow products, guarded folds and final compaction. The executable lifts are trusted.", "",
        "Cells give steps / range checks / memory holes. Lower step ratios are better.", "",
    ]
    if baseline := doc.get("baselines"):
        lines += [f"Comparison tools include Cairo 0 {baseline['cairo0_version']} and "
                  f"starknet-innovation/cairo `{baseline['fork_revision'][:12]}`. "
                  "The release gate checked the complete workload set. "
                  "The source and Sierra digests appear with each executed row.", ""]
    for mode in MODES:
        s = doc["summary"][mode]
        lines += [f"## {mode}", ""]
        rows = [r for r in doc["rows"] if r["mode"] == mode and "arms" in r]
        lines.append(f"Measured {s['programs']} programs and skipped {len(s['skipped'])}.")
        lines += ["", "| Variant | Programs compared | Step ratio vs upstream, geometric mean |", "|---|---:|---:|"]
        for arm, ratio in s["geomean_steps_vs_upstream"].items():
            count = sum(arm in r["ratios_steps"] for r in rows)
            lines.append(f"| {arm} | {count} | {ratio if ratio is not None else '—'} |")
        lines.append("")
        g0 = s["geomean_steps_vs_cairo0"]
        if g0["rows"]:
            lines.append(f"On the {g0['rows']} Cairo 0 comparisons, the geometric mean step ratios were "
                         f"{g0['upstream']} for upstream, {g0['hairy']} for hairy and {g0['hairy_strict']} for strict. "
                         f"Strict matched or beat Cairo 0 in steps on {s['strict_at_or_below_cairo0']} rows.")
            runtime = s["runtime_geomean_steps_vs_cairo0"]
            if runtime["rows"]:
                lines += ["", f"On the {runtime['rows']} runtime-input comparisons, the strict step ratio "
                          f"was {runtime['hairy_strict']} against Cairo 0. "
                          "The raw data includes short runs and bytecode sizes for powered, unrolled and folded loops."]
            distinct = s["distinct_geomean_steps_vs_cairo0"]
            lines += ["", f"Counting each of the {distinct['rows']} kernels once, using the O1 row where "
                      f"available, the strict step ratio was {distinct['hairy_strict']} against Cairo 0."]
            if any(r.get("o2", {}).get("fold", {}).get("kind") == "second_order" for r in rows):
                lines += ["", "The recursive benchmark benefits from replacing a two-call tree with a loop. "
                          "The supplied Cairo 0 program uses naive recursion. This algorithmic change has a "
                          "large effect on the aggregate and does not measure a speedup over hand-optimized "
                          "iterative Cairo 0. The seven runtime comparisons above exclude that workload."]
            cost = s["distinct_resources_vs_cairo0"]
            lines += ["", f"The strict path met the [resource parity criterion](../../docs/adr/0009-cairo0-parity-north-star.md) "
                      f"on {cost['at_parity']} of {cost['rows']} distinct kernels. "
                      "This requires steps, holes and every builtin count to fit the Cairo 0 baseline together. "
                      "Bytecode size is reported separately. Ratios use only pairs with two positive counts.",
                      "", "| Resource | At or below | Positive pairs | Geometric mean ratio | Exceeded a zero baseline |",
                      "|---|---:|---:|---:|---:|"]
            for metric, stats in cost["metrics"].items():
                lines.append(f"| {metric} | {stats['at_or_below']}/{cost['rows']} | {stats['positive_ratios']} | "
                             f"{stats['geomean_positive'] or '—'} | {stats['zero_baseline_exceeded']} |")
            bare = s["distinct_standalone_vs_cairo0"]
            if bare["rows"]:
                lines += ["", "### Standalone unmetered VM", "",
                          f"The paired runner re-executed the same checked code on {s['standalone_runs']} programs "
                          "without installing the runtime cost table. Each pair must match the stock return or panic, "
                          "gas counter, steps and builtin counts. Both hole counts come directly from the VM.",
                          "", f"With this runtime, {bare['at_parity']} of {bare['rows']} distinct kernels met "
                          "the same joint resource criterion. The stock scores above retain the original runtime.",
                          "", "| Kernel | Stock holes | Standalone holes | Cairo 0 holes | Standalone costs above Cairo 0 |",
                          "|---|---:|---:|---:|---|"]
                runtime_ids = {r["program"].split("/")[-1] for r in rows
                               if r["program"].startswith("o1/") and "cairo0" in r.get("arms", {})}
                for r in rows:
                    name, arm = r["program"], r.get("arms", {})
                    if "standalone" not in arm or "cairo0" not in arm or (
                            not name.startswith("o1/") and name.split("/")[-1] in runtime_ids):
                        continue
                    over = ", ".join(bare["above_baseline"].get(name, [])) or "—"
                    lines.append(f"| {name} | {arm['hairy_strict']['memory_holes']} | "
                                 f"{arm['standalone']['memory_holes']} | {arm['cairo0']['memory_holes']} | {over} |")
            packed = [(r.get("o2_strict", r.get("o2", {}))["superopt"]["before"], r["arms"]["hairy_strict"])
                      for r in rows if r["program"] in s.get("strict_superopt", [])]
            if packed:
                lines += ["", "### Checked final compaction", "",
                          "Each row compares the strict pipeline immediately before and after the final pass. "
                          "The same VM runs both artifacts with the same inputs. Totals are unweighted.", "",
                          "| Resource | Improved | Unchanged | Increased | Before | After |",
                          "|---|---:|---:|---:|---:|---:|"]
                for label, key in [("Bytecode words", "bytecode_len"), ("Steps", "steps"),
                                   ("Memory holes", "memory_holes"), ("Range checks", "range_check")]:
                    delta = [b[key] - a[key] for a, b in packed]
                    lines.append(f"| {label} | {sum(d < 0 for d in delta)} | {delta.count(0)} | "
                                 f"{sum(d > 0 for d in delta)} | {sum(a[key] for a, _ in packed)} | "
                                 f"{sum(b[key] for _, b in packed)} |")
            products = [r for r in rows if r.get("o2", {}).get("product", {}).get("status") == "checked"]
            if products:
                lines += ["", "### Wide multiplication by a narrow factor", "",
                          "Each execution replaces nine range checks with three. Both output limbs and "
                          "the overflow branch are preserved. Counts compare to the same original lowering.",
                          "", "| Program | Original steps | Checked steps | Original range checks | Checked range checks |",
                          "|---|---:|---:|---:|---:|"]
                for r in products:
                    prior, after = r["o2"]["product"]["before"], r["arms"]["hairy_strict"]
                    lines.append(f"| {r['program']} | {prior['steps']} | {after['steps']} | "
                                 f"{prior['range_check']} | {after['range_check']} |")
            folded = [r for r in rows if r.get("o2", {}).get("fold", {}).get("status") == "checked"]
            if folded:
                lines += ["", "### Checked algorithms", "",
                          "The reference run and the most expensive sampled change in steps use the same generated code. "
                          "The latter includes short inputs and fallbacks where available. An unsampled input may cost more.",
                          "", "| Program | Algorithm | Reference steps before → after | Words before → after | Largest sampled step change | Input | Outcome |",
                          "|---|---|---:|---:|---:|---|---|"]
                for r in folded:
                    data = r["o2"]["fold"]
                    def change(sample):
                        return sample["after"]["steps"] - sample["before_steps"]
                    worst = max(data["samples"], key=change)
                    before, after = data["before"], r["arms"]["hairy_strict"]
                    lines.append(f"| {r['program']} | {data.get('kind', 'numeric')} | {before['steps']} → {after['steps']} | "
                                 f"{before['bytecode_len']} → {after['bytecode_len']} | {change(worst):+d} | "
                                 f"{', '.join(worst['input'])} | {worst['after']['status']} |")
                lines += ["", "### All programs"]
            lines.append("")
        lines.append(f"Strict used fewer steps than upstream on {s['strict_faster_than_upstream']} programs "
                     f"and more on {len(s['strict_slower_than_upstream'])}.")
        lines.append(f"Hairy used fewer steps than upstream on {s['hairy_better_than_upstream']} programs and more on "
                     f"{s['hairy_worse_than_upstream']}. The checker accepted O2 changes to "
                     f"{s['o2_functions_certified']} functions in this variant.")
        lines.append("")
        lines.append("| program | upstream | fork | o1 | hairy | strict | strict/up | Cairo 0 | strict/C0 | Rewrite for hairy | gas up → hairy |")
        lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|")
        for r in doc["rows"]:
            if r["mode"] != mode:
                continue
            if "arms" not in r:
                lines.append(f"| {r['program']} | skipped {r['skipped'][:60]} | | | | | | | | | |")
                continue
            a = r["arms"]
            c = lambda k: f"{a[k]['steps']}/{a[k]['range_check']}/{a[k]['memory_holes']}" if k in a else "-"  # noqa: E731
            o2 = r.get("o2", {})
            tag = o2.get("status", "?") + (f" ({o2.get('config')}, skip {len(o2.get('skipped', []))})" if o2.get("status") == "certified" else "")
            for stage in ("fold", "product", "power", "unroll", "superopt", "compact"):
                if o2.get(stage, {}).get("status") == "checked":
                    tag = stage if tag in ("no-rewrite", "refused") else tag + " + " + stage
            gas = ""
            if mode == "metered":
                gc = r["gas_relation"]["gas_consumed"]
                gas = ("unmeasured" if r["gas_relation"]["composed"] == "unmeasured"
                       else f"{gc['upstream']} → {gc['hairy']} ({r['gas_relation']['composed']})")
            lines.append(
                f"| {r['program']} | {c('upstream')} | {c('fork')} | {c('o1')} | {c('hairy')} | {c('hairy_strict')} | {r['ratios_steps'].get('hairy_strict')} "
                f"| {c('cairo0')} | {r.get('ratios_steps_vs_cairo0', {}).get('hairy_strict', '-')} | {tag} | {gas} |"
            )
        lines.append("")
        if s["o2_loop_refusal_reasons"]:
            lines += ["### O2 loop refusal counts", ""]
            lines += [f"- {n} × `{k}`" for k, n in s["o2_loop_refusal_reasons"].items()]
            lines.append("")
    return "\n".join(lines)


def release_inputs():
    """Check the independent reference installations before scheduling a full run."""
    if not C0_PYTHON or not Path(C0_PYTHON).is_file():
        raise Failed("--release requires C0_PYTHON")
    version = sh([C0_PYTHON, "-I", "-c", "from importlib.metadata import version; print(version('cairo-lang'))"])
    if version.stdout.strip() != CAIRO0_VERSION:
        raise Failed(f"--release requires cairo-lang {CAIRO0_VERSION} for Cairo 0")
    fork = Path(FORK_CORELIB).resolve().parents[1]
    if (sh(["git", "-C", fork, "rev-parse", "HEAD"]).stdout.strip() != FORK_REVISION
            or sh(["git", "-C", fork, "status", "--porcelain", "--", "corelib", "crates"]).stdout):
        raise Failed("fork revision or source tree differs from the reference")
    if sh([O1_RUN_FORK, "--version"]).stdout.strip() != f"o1-run-fork {CURRENT.version}":
        raise Failed("rebuild the comparison fork with the pinned runner")
    return {"fork_revision": FORK_REVISION, "cairo0_version": CAIRO0_VERSION}


def release_gate(doc, programs):
    """Refuse incomplete release comparisons and strict performance regressions."""
    expected = {(p, m) for p in programs for m in MODES}
    problems = []
    for row in doc["rows"]:
        name, mode = row["program"], row["mode"]
        key = (name, mode)
        if key not in expected:
            raise Failed(f"duplicate or unknown board row {key}")
        expected.remove(key)
        if row.get("source_sha256") != sha256(programs[name]["src"].read_bytes()).hexdigest():
            problems.append(f"{key}: source mismatch")
        if "skipped" in row:
            # The upstream gas-reserve API is cfg-gated.
            if (key != ("corpus/boxed_enum_gas", "unmetered") or "arms" in row
                    or not row["skipped"].startswith("upstream cannot compile in this mode:")
                    or "error[E0006]" not in row["skipped"]):
                problems.append(f"{key}: {row['skipped']}")
            continue
        if not re.fullmatch(r"[0-9a-f]{64}", row.get("sierra_sha256", "")):
            problems.append(f"{key}: missing Sierra digest")
        arms = row["arms"]
        required = {"upstream", "fork", "o1", "hairy", "hairy_strict"}
        if required - arms.keys():
            raise Failed(f"{key}: missing arms {sorted(required - arms.keys())}")
        base, strict = arms["upstream"], arms["hairy_strict"]
        for arm, measurement in arms.items():
            if (type(measurement["steps"]) is not int or measurement["steps"] <= 0
                    or type(measurement["memory_holes"]) is not int or measurement["memory_holes"] < 0
                    or measurement["status"] not in ("success", "panic") or not same(base, measurement)):
                raise Failed(f"{key}: invalid execution or different result in {arm}")
        if (strict["steps"] > base["steps"]
                or strict.get("gas_counter") != base.get("gas_counter")
                or strict.get("gas_consumed") != base.get("gas_consumed")):
            problems.append(f"{key}: strict step or observable regression")
        if mode == "metered" and (strict["builtins"] != base["builtins"]
                                  or strict["memory_holes"] > base["memory_holes"]
                                  or strict["bytecode_len"] > base["bytecode_len"]):
            problems.append(f"{key}: strict metered resource regression")
        if mode == "unmetered":
            refs = {v["file"].stem for v in programs[name]["cairo0"]}
            variants = row.get("cairo0_variants", {})
            if set(variants) != refs or bool(refs) != ("cairo0" in arms):
                problems.append(f"{key}: missing or extra Cairo 0 comparison")
            elif refs:
                if any(type(n) is not int or n <= 0 for n in variants.values()):
                    raise Failed(f"{key}: invalid Cairo 0 measurement")
                best = min(variants, key=lambda k: (variants[k], k))
                if row.get("cairo0_best") != best or arms["cairo0"]["steps"] != variants[best]:
                    problems.append(f"{key}: incorrect Cairo 0 selection")
                if strict["steps"] > variants[best]:
                    problems.append(f"{key}: strict steps exceeded Cairo 0")
            paired = row.get("memory_profile", {})
            if (paired.get("stock_holes") != strict["memory_holes"]
                    or arms.get("standalone") != strict | {"memory_holes": paired.get("standalone_holes")}):
                problems.append(f"{key}: missing or inconsistent paired VM measurement")
    if expected:
        problems.append(f"missing board rows {sorted(expected)}")
    if doc["summary"] != summarise(doc["rows"]):
        problems.append("summary differs from measured rows")
    if doc["summary"]["unmetered"]["distinct_standalone_vs_cairo0"]["above_baseline"]:
        problems.append("standalone execution exceeded the joint Cairo 0 resource floor")
    if problems:
        raise Failed("\n".join(problems))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", action="append", default=[])
    ap.add_argument("--jobs", type=int, default=max(2, (os.cpu_count() or 4) // 2))
    ap.add_argument("--mode", choices=MODES, action="append")
    ap.add_argument("--release", action="store_true", help="require full comparisons and strict resource floors")
    ap.add_argument("--output-dir", type=Path, default=None, help="destination for a complete results.json and BOARD.md")
    args = ap.parse_args()
    if (args.release or args.output_dir) and (args.only or args.mode):
        ap.error("--release and --output-dir require unfiltered runs")
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    baselines = release_inputs() if args.release else {}
    verify_tree(Path(UPSTREAM_CORELIB).parent, CURRENT)
    verify_corpus(CORPUS)
    for program, expected in ((O1_RUN, "o1-run"), (O2_RUN, "o2-run")):
        if sh([program, "--version"]).stdout.strip() != f"{expected} 2.22.0":
            raise Failed(f"expected the Cairo 2.22.0 {expected} binary from make runners")
    tools = {"opt": os.environ.get("HC_OPT") or cabal_bin("hc-opt:exe:hc-opt"),
             "hc": os.environ.get("HC") or str(REPO / "rs/target/release/hc")}
    progs = discover()
    if args.only:
        progs = {k: v for k, v in progs.items() if any(s in k for s in args.only)}
    modes = args.mode or list(MODES)
    WORK.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    jobs = [(n, p, m) for m in modes for n, p in progs.items()]
    rows = []
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        futs = {ex.submit(one, n, p, m, tools): (n, m) for n, p, m in jobs}
        for fut in concurrent.futures.as_completed(futs):
            n, m = futs[fut]
            try:
                r = fut.result()
            except Failed as e:
                r = {"program": n, "mode": m, "skipped": f"pipeline failed: {e}"}
            rows.append(r)
            tag = r.get("skipped") or f"{r['arms']['upstream']['steps']} -> {r['arms']['hairy']['steps']} ({r.get('o2', {}).get('status')})"
            print(f"{m:9} {n:40} {tag}", file=sys.stderr, flush=True)
    order = {k: i for i, k in enumerate(progs)}
    rows.sort(key=lambda r: (MODES.index(r["mode"]), order[r["program"]]))
    doc = {
        "format": "hc-board/v0",
        "baselines": baselines,
        "cairo_version": CURRENT.version,
        "corelib_sha256": CURRENT.tree_sha256,
        "corpus_sha256": sha256((CORPUS / "MANIFEST.sha256").read_bytes()).hexdigest(),
        "description": "One scoreboard over every program (bench/board/README.md). Runtime inputs where the program takes "
        "them. All arms can see corpus constants. Guarded folds and specialized products use the original Sierra. Remaining rows try O1 + O2 + checked powering, unrolling and final compaction under "
        "certified-or-refuse. Every scored O2 output passed hc-check casm-o2 under the trusted lift. "
        "O1 is UNCHECKED except where hc-check o1-loop accepts (hairy_strict uses O1 only there).",
        "gas": {"metered_available_gas": GAS},
        "elapsed_s": round(time.time() - t0, 1),
        "summary": summarise(rows),
        "rows": rows,
    }
    if args.only or args.mode:
        print(json.dumps(doc["summary"], indent=1))
        (WORK / "partial.json").write_text(json.dumps(doc, indent=1, default=str) + "\n")
        return
    missing = [r["program"] for r in rows if r.get("skipped", "").startswith("pipeline failed:")]
    if missing:
        raise SystemExit(f"not publishing a partial run with failed pipeline rows: {missing}")
    if args.release:
        release_gate(doc, progs)
    destination = args.output_dir or HERE
    destination.mkdir(parents=True, exist_ok=True)
    report = md(doc)
    (destination / "results.json").write_text(json.dumps(doc, indent=1, default=str) + "\n")
    (destination / "BOARD.md").write_text(report)
    print(report)


if __name__ == "__main__":
    main()
