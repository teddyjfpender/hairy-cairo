#!/usr/bin/env python3
"""Test the join of the improvement checker with the CASM checker on runs of the Cairo VM.

`Improve.Join.lifts` (checker/HairyCairoChecker/Improve/JoinRun.lean) proves that a raw run of Sierra,
whose values are cells, is a run of the machine that compares gas, whose values are contents, under
premises about the run (`Join.Honest`). This test looks for runs that break a premise or the claim.
It runs the Cairo 2.22.0 corpus in the official VM, reads every
invocation off the references of the certified code, and walks the machine along them. The machine
has to compute the cells, the results, the marks and the gas that the VM had. It then changes one
thing at a time, which has to be noticed.

`joined_typed` (checker/HairyCairoChecker/Improve/JoinTyped.lean) proves the types of most results. The test
also looks for a result that is not a value of its declared type, with what its pointers lead to, and
requires that the gas account (`Join.banked`) accepts every program that squashes no dictionary.

The VM answers the system calls of the corpus with fixed data. `calls` also tests all system calls
on records that the test writes, with both outcomes and with empty and longer spans.

A pass is evidence for these runs only.

Usage: python3 -I tools/check_join.py ORACLE [--corpus DIR]
       python3 -I tools/check_join.py ORACLE --measure MANIFEST --report FILE

The second form reports which premises of `Improve.Joined` and `Improve.JoinedTyped` hold for pairs of classes,
and for which statements the second needs premises about types (`left`). The manifest
is a list of `[name, old Sierra, its entries, new Sierra, its entries]`.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RELEASE = "2.22.0"
PROGRAMS = 100
# These programs read the gas counter, or use an operation without a meaning. `Join.ok` refuses them.
REFUSED = {
    "boxed_enum_gas": {"gas_reserve_create", "gas_reserve_utilize"},
    "boxes_spans": {"get_unspent_gas"}, "gas_balance": {"get_available_gas", "get_unspent_gas"},
    "gas_with_builtins": {"get_available_gas", "get_unspent_gas"}, "sn_cheatcode": {"cheatcode"}}
FORGED = {
    "result of a sum or product", "result of a division", "result of a function", "record of the bitwise builtin", "gas counter",
    "a word outside its type", "types of the results, by the check", "two gas counters, by the check",
    "a foreign price table, by the check", "other rows, by the check",
    "a larger refund, by the account", "amounts, by the check", "amounts, by the walk", "another operation, by the check",
    "another operation, by the walk"}
# The change exchanges sums and products. Here both give the same numbers.
HARMLESS = {("u256_inv_mod", "another operation, by the walk")}
# Interpreted operations that no run of the corpus reaches would be untested.
INTERPRETED = {
    "alloc_local", "array_get", "array_len", "bitwise", "bool_and_impl", "bool_not_impl",
    "bool_or_impl", "bool_to_felt252", "bool_xor_impl", "bounded_int_add", "bounded_int_constrain",
    "bounded_int_div_rem", "bounded_int_is_zero", "bounded_int_mul", "bounded_int_sub",
    "branch_align", "class_hash_const", "class_hash_to_felt252", "class_hash_try_from_felt252",
    "const_as_immediate", "contract_address_const", "contract_address_to_felt252",
    "contract_address_try_from_felt252", "disable_ap_tracking", "downcast", "drop", "dup",
    "enable_ap_tracking", "enum_init", "enum_match_v2", "felt252_add", "felt252_dict_squash",
    "felt252_is_zero", "felt252_mul", "felt252_sub", "finalize_locals", "hades_permutation", "jump",
    "pedersen", "redeposit_gas", "rename", "revoke_ap_tracking", "snapshot_take",
    "storage_address_from_base", "storage_address_from_base_and_offset",
    "storage_address_to_felt252", "storage_address_try_from_felt252", "storage_base_address_const",
    "storage_base_address_from_felt252", "store_local", "store_temp", "struct_construct",
    "struct_deconstruct", "u128_const", "u128_eq", "u128_guarantee_mul", "u128_is_zero",
    "u128_mul_guarantee_verify", "u128_overflowing_add", "u128_overflowing_sub", "u128_safe_divmod",
    "u128_to_felt252", "u128s_from_felt252", "u16_eq", "u16_is_zero", "u16_overflowing_add",
    "u16_overflowing_sub", "u16_safe_divmod", "u16_to_felt252", "u16_try_from_felt252",
    "u16_wide_mul", "u256_is_zero", "u256_safe_divmod", "u32_eq", "u32_is_zero",
    "u32_overflowing_add", "u32_overflowing_sub", "u32_safe_divmod", "u32_to_felt252",
    "u32_try_from_felt252", "u32_wide_mul", "u64_eq", "u64_is_zero", "u64_overflowing_add",
    "u64_overflowing_sub", "u64_safe_divmod", "u64_to_felt252", "u64_try_from_felt252",
    "u64_wide_mul", "u8_eq", "u8_is_zero", "u8_overflowing_add", "u8_overflowing_sub",
    "u8_safe_divmod", "u8_to_felt252", "u8_try_from_felt252", "u8_wide_mul", "unwrap_non_zero",
    "upcast", "withdraw_gas", "withdraw_gas_all"}


def run(*command, cwd=ROOT):
    result = subprocess.run([str(part) for part in command], cwd=cwd, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(f"{' '.join(map(str, command))}\n{result.stdout}{result.stderr}")
    return result.stdout


def lean(*args):
    """The answers of tools/check_join.lean, one JSON object for each line."""
    out = run("lake", "env", "lean", "--run", "../tools/check_join.lean", *args, cwd=ROOT / "checker")
    return [json.loads(line) for line in out.splitlines()]


def evidence(oracle, sierra, prefix, entries=None):
    """Costs, signatures and a complete certificate of a program, and its CASM if it has none."""
    prices = [] if entries is None else ["--entry-costs", entries]
    file = {kind: Path(f"{prefix}.{kind}.json") for kind in ("casm", "cert", "costs", "signatures")}
    run(oracle, "gas-costs", sierra, *prices, "-o", file["costs"])
    run(oracle, "cert", sierra, *prices, "--claims", "registry", "-o", file["cert"])
    file["signatures"].write_text(run(oracle, "signatures", sierra))
    if entries is not None:
        run(oracle, "casm", sierra, *prices, "-o", file["casm"])
    return file


def record(oracle, source, work):
    """Run one corpus program on the VM, with everything that the walk needs."""
    sierra, casm = source / "program.sierra.json", source / "program.casm.json"
    file = evidence(oracle, sierra, work / source.name)
    trace = work / f"{source.name}.run.json"
    run(oracle, "vm-run", sierra, "--casm", casm, "-o", trace)
    pinned = json.loads((source / "run.json").read_bytes())
    outcome = json.loads(trace.read_bytes())["outcome"]
    if outcome["status"] != pinned["status"] or outcome["values"] != pinned["values"]:
        raise SystemExit(f"{source.name}: the recorded run is not the pinned one: {outcome}")
    entry = [f["id"]["id"] for f in json.loads(sierra.read_bytes())["funcs"]
             if f["id"].get("debug_name") == pinned["entry"]]
    if len(entry) != 1:
        raise SystemExit(f"{source.name}: expected one entry function, found {entry}")
    return [source.name, *map(str, (trace, sierra, casm, file["cert"], file["costs"], file["signatures"], entry[0]))]


def judge(name, result):
    """The problems of one run."""
    if name in REFUSED:
        blamed = {why.split(":")[0] for why in result.get("refusals", [])}
        return [] if result.get("ok") is False and blamed == REFUSED[name] else [f"{name}: expected a refusal: {result}"]
    if result.get("ok") is not True or "steps" not in result:
        return [f"{name}: {result.get('error') or result.get('differs') or result.get('refusals')}"]
    if not isinstance(result["types"], int):
        return [f"{name}: {result['types']}"]
    if result["banked"] == result["squashes"]:
        return [f"{name}: the gas account {'accepts' if result['banked'] else 'refuses'} the program"]
    noticed = result["noticed"]
    missed = {what for what, seen in noticed.items() if not seen and (name, what) not in HARMLESS}
    return [f"{name}: not noticed: {what}" for what in sorted(missed | (set(noticed) - FORGED))]


def test(options):
    sources = sorted(path for path in options.corpus.iterdir() if (path / "run.json").exists())
    if len(sources) != PROGRAMS:
        raise SystemExit(f"expected {PROGRAMS} corpus programs, found {len(sources)}")
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        manifest = work / "manifest.json"
        manifest.write_text(json.dumps([record(options.oracle, source, work) for source in sources]))
        results = {row["name"]: row["result"] for row in lean("runs", manifest)}
        calls = {}
        for source in sources:
            if source.name.startswith("sn_") or source.name in ("keccak_u256", "sha256_words", "sha512_block"):
                calls |= lean("calls", source / "program.sierra.json", work / f"{source.name}.signatures.json")[0]
    problems = [p for name, result in results.items() for p in judge(name, result)]
    problems += [f"{name}: {why}" for name, why in calls.items() if why != "ok"]
    seen = [what for result in results.values() for what, ok in result.get("noticed", {}).items() if ok]
    problems += [f"no run admits this forgery: {what}" for what in sorted(FORGED - set(seen))]
    used = {name for result in results.values() for name in result.get("used", [])}
    problems += [f"no run uses {name}" for name in sorted(INTERPRETED - used)]
    if len(results) != PROGRAMS or problems:
        raise SystemExit("\n".join(problems or ["missing results"]))
    walked = [result for result in results.values() if "steps" in result]
    print(f"join: {len(walked)} runs are runs on contents ({sum(r['invocations'] for r in walked)} invocations, "
          f"{sum(r['withdrawals'] for r in walked)} withdrawals), {len(REFUSED)} programs refused, "
          f"{len(seen)} changes noticed, {len(calls)} system calls, "
          f"{sum(r['types'] for r in walked)} results whose types are premises")


def measure(options):
    report = {}
    with tempfile.TemporaryDirectory() as temporary:
        for k, (name, old, prices, new, prices_) in enumerate(json.loads(options.measure.read_bytes())):
            before = evidence(options.oracle, old, Path(temporary) / f"{k}.old", prices)
            after = evidence(options.oracle, new, Path(temporary) / f"{k}.new", prices_)
            report[name] = lean("measure", old, new, before["costs"], after["costs"],
                                after["signatures"], after["casm"], after["cert"])[0]
            print(name, json.dumps(report[name]), flush=True)
    options.report.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("oracle", type=Path)
    parser.add_argument("--corpus", type=Path, default=ROOT / "conformance" / "corpus")
    parser.add_argument("--measure", type=Path)
    parser.add_argument("--report", type=Path)
    options = parser.parse_args()
    for key in ("oracle", "corpus", "measure", "report"):
        if value := getattr(options, key):
            setattr(options, key, value.resolve())
    if run(options.oracle, "version").strip() != f"cairo-lang {RELEASE}":
        raise SystemExit(f"expected the oracle of Cairo {RELEASE}")
    if (options.measure is None) != (options.report is None):
        raise SystemExit("--measure and --report go together")
    measure(options) if options.measure else test(options)


if __name__ == "__main__":
    main()
