"""Check complete conditional receipts and all external-scope refusals (LN-5).

Run python3 -I tools/check_lean_policy.py ORACLE HC HC_HS HC_CHECK [--report FILE].
Use the other profile's oracle to repeat the check on its exact inputs.
No CLI verdict supplies a Lean Typing witness or validates entry values.
"""

from __future__ import annotations

import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_proof_scopes import empty_match, invoked_ids  # noqa: E402
from check_sierra_sim import casm, execute, pinned, read, require  # noqa: E402
from check_strict import environment  # noqa: E402

PINNED = {"external_air": "pedersen_hash", "external_system": "sn_storage",
          "external_debug": "debug_branch", "external_cheatcode": "sn_cheatcode",
          "external_circuit": "circuit_modmul"}
BOXED = "external_boxed_guarantee"
OBLIGATIONS = REPO / "checker/HairyCairoChecker/SierraCasm/Obligations.lean"


def declared_scopes(source):
    """The external scopes of `ProofScope`: every constructor, bound to its public label.

    Reading both the constructors and `ProofScope.label` means that a moved or renamed
    definition fails here instead of leaving a scope without a policy probe."""
    require(source.count("inductive ProofScope where") == source.count("def ProofScope.label ") == 1,
            "ProofScope or its labels moved; update check_lean_policy.py")
    kinds = source.split("inductive ProofScope where", 1)[1].split("deriving", 1)[0]
    kinds = re.findall(r"^  \| (\w+)$", kinds, re.M)
    rows = source.split("def ProofScope.label ", 1)[1].split("\n\n", 1)[0]
    labels = dict(re.findall(r'^  \| \.(\w+) => "(\w+)"$', rows, re.M))
    require(kinds and len(set(kinds)) == len(kinds) and set(labels) == set(kinds)
            and all(name == label for name, label in labels.items()),
            f"proof scope labels do not match the constructors {set(kinds) ^ set(labels)}")
    external = {label for label in labels.values() if label.startswith("external_")}
    require(external, "no external proof scope found")
    return external


def ty(name, droppable=False, copy=False):
    return (f"type {name} = {name} [storable: true, drop: {str(droppable).lower()}, "
            f"dup: {str(copy).lower()}, zero_sized: false];\n")


def examples():
    """Isolate specific reasons. A dictionary program normally has three."""
    field = ty("felt252", True, True)
    dictionary = field + ty("Felt252Dict<felt252>")
    arena = ty("SegmentArena")
    return {
        "external_random": ty("EcState", True, True) + """
libfunc init = ec_state_init;
libfunc save = store_temp<EcState>;
init() -> (s);
save(s) -> (out);
return(out);
demo::main@0() -> (EcState);
""",
        "external_rc96": ty("RangeCheck96") + ty("U96Guarantee") + """
libfunc verify = u96_guarantee_verify;
libfunc save = store_temp<RangeCheck96>;
verify(p, token) -> (r);
save(r) -> (out);
return(out);
demo::main@0(p: RangeCheck96, token: U96Guarantee) -> (RangeCheck96);
""",
        "external_arena": dictionary + arena + """
libfunc create = felt252_dict_new<felt252>;
libfunc saveA = store_temp<SegmentArena>;
libfunc saveD = store_temp<Felt252Dict<felt252>>;
create(a) -> (next, dict);
saveA(next) -> (n);
saveD(dict) -> (d);
return(n, d);
demo::main@0(a: SegmentArena) -> (SegmentArena, Felt252Dict<felt252>);
""",
        "external_dictionary": dictionary + ty("Felt252DictEntry<felt252>") + """
libfunc begin = felt252_dict_entry_get<felt252>;
libfunc finish = felt252_dict_entry_finalize<felt252>;
libfunc saveD = store_temp<Felt252Dict<felt252>>;
libfunc save = store_temp<felt252>;
begin(d, k) -> (e, old);
save(old) -> (prior);
finish(e, v) -> (next);
saveD(next) -> (out);
save(prior) -> (value);
return(out, value);
demo::main@0(d: Felt252Dict<felt252>, k: felt252, v: felt252) -> (Felt252Dict<felt252>, felt252);
""",
        "external_squash": dictionary + arena + ty("RangeCheck") + ty("GasBuiltin")
        + ty("SquashedFelt252Dict<felt252>", True) + """
libfunc off = disable_ap_tracking;
libfunc squash = felt252_dict_squash<felt252>;
libfunc saveR = store_temp<RangeCheck>;
libfunc saveG = store_temp<GasBuiltin>;
libfunc saveA = store_temp<SegmentArena>;
libfunc saveD = store_temp<SquashedFelt252Dict<felt252>>;
off() -> ();
squash(rc, gas, arena, d) -> (r, g, a, s);
saveR(r) -> (r);
saveA(a) -> (a);
saveG(g) -> (g);
saveD(s) -> (s);
return(r, a, g, s);
demo::main@0(rc: RangeCheck, arena: SegmentArena, gas: GasBuiltin, d: Felt252Dict<felt252>) -> (RangeCheck, SegmentArena, GasBuiltin, SquashedFelt252Dict<felt252>);
""",
        "external_empty_enum": empty_match(),
        "local": field + """
libfunc save = store_temp<felt252>;
save(x) -> (out);
return(out);
demo::main@0(x: felt252) -> (felt252);
""",
    }


def boxed_helper(path):
    """Retain the original exported blocks and both actual BLAKE consumers.

    The pinned caller XORs two final words. Return one, dropping the other,
    so external_air cannot mask the direct-entry boxed guarantee policy.
    """
    program = read(path)
    names = invoked_ids(program)
    pos = names.index("u32_bitwise")
    require(names[pos:] == ["u32_bitwise", "drop", "drop", "store_temp", "store_temp", ""],
            "review the new BLAKE consumer tail")
    tail = deepcopy(program["statements"][pos:])
    p, x, y = tail[0]["Invocation"]["args"]
    tail[1]["Invocation"]["args"] = [x]
    tail[3]["Invocation"]["args"] = [p]
    tail[4]["Invocation"]["args"] = [y]
    program["statements"][pos:] = [tail[i] for i in (1, 3, 4, 5)]
    return program


def metadata(program, name):
    counts = Counter()
    for func, count in Counter(invoked_ids(program)).items():
        if not func:
            continue
        item = tomllib.loads((REPO / "libfuncs" / func / "libfunc.toml").read_text())
        scope = item.get("proof_scope", "")
        if scope.startswith("external_"):
            counts[scope] += count
    if name == BOXED:
        counts[BOXED] = 4
    if name == "external_empty_enum":
        counts[name] = 1
    return counts


def partial(checker, files, args):
    proof = read(files["certificate"])
    site = proof["statements"][0]
    require(not site["hints"] and not any(s["impl"] == "uncertified" for s in proof["statements"]),
            "expected a single certified store")
    proof["scope"] = "partial"
    site["impl"] = "uncertified"
    altered = files["certificate"].with_name("partial.json")
    altered.write_text(json.dumps(proof, sort_keys=True, separators=(",", ":")) + "\n")
    inputs = [files["sierra"], files["casm"], altered, *args]
    summary = execute(checker, "sierra-casm", *inputs)
    require("(partial)" in summary and "conditional on 1 uncertified" in summary
            and "check_sound" not in summary, f"ambiguous partial verdict {summary}")
    execute(checker, "sierra-casm", *inputs, "--json", status=1, reason="OBL-COMPLETE")
    execute(checker, "sierra-casm-complete", *inputs, "--json", status=1, reason="OBL-COMPLETE")
    # No flag may make the extra Lean hypotheses disappear.
    execute(checker, "sierra-casm-complete", files["sierra"], files["casm"], files["certificate"],
            *args, "--typed", "--json", status=2, reason="usage:")
    return {"partial_sha256": sha256_file(altered), "conditional": True,
            "receipt_refused": True, "complete_refused": True, "typed_flag_unavailable": True}


def check_policy(options, folder, version, name, fixtures):
    folder.mkdir()
    simulated = examples()
    source = folder / "input.sierra.json"
    if name in PINNED:
        source = fixtures[PINNED[name]] / "program.sierra.json"
    elif name == BOXED:
        program = boxed_helper(fixtures["blake_guarantees"] / "program.sierra.json")
        source.write_text(json.dumps(program, sort_keys=True, separators=(",", ":")) + "\n")
    else:
        text = folder / "input.sierra"
        text.write_text(simulated[name])
        execute(options.oracle, "assemble", text, "-o", source)
    costs = folder / "prices.json"
    execute(options.oracle, "gas-costs", source, "-o", costs)
    expected = metadata(read(source), name)
    require((name == "local" and not expected) or (expected and name == min(expected)),
            f"{name}: expected isolated or first external scope, found {expected}")
    env = environment(options.haskell, options.checker, folder)

    def run(label, strict):
        out = folder / label
        out.mkdir()
        files = {"sierra": source, "costs": costs, "casm": out / "program.casm.json",
                 "certificate": out / "cert.json", "meta": out / "meta.json"}
        receipt = out / "receipt.json"
        cmd = [options.rust, "compile", source, "-o", files["casm"], "--target-cairo", version,
               "--cert-v1", files["certificate"], "--gas-meta", files["meta"], "--receipt", receipt,
               "--require-complete", "--costs", costs]
        if strict:
            cmd.append("--reject-external")
        result = subprocess.run(cmd, cwd=REPO, env=env, text=True, capture_output=True, timeout=120)
        require(not result.stdout and not any(folder.rglob(".hc-*")), f"{name}: unexpected publication")
        if strict and expected:
            require(result.returncode == 1 and f"--reject-external refuses {name}" in result.stderr
                    and not list(out.iterdir()), f"{name}: invalid policy rejection {result.stderr}")
            return None
        require(result.returncode == 0, f"{name}: positive control rejected: {result.stderr}")
        return files, receipt

    files, receipt = run("normal", False)
    wallet = ["--meta", files["meta"], "--costs", costs]
    base = [source, files["casm"], files["certificate"], *wallet]
    summary = execute(options.checker, "sierra-casm", *base)
    require("(complete)" in summary and "check_sound applies" in summary
            and "check_sound_typed" not in summary, f"{name}: incorrect conditional summary")
    replay = execute(options.checker, "sierra-casm-complete", *base, "--json")
    require(receipt.read_bytes() == replay.encode(), f"{name}: replayed receipt differs")
    verdict = json.loads(replay)
    scopes = verdict["proof_scopes"]
    actual = {k: v for k, v in scopes.items() if k.startswith("external_")}
    require(actual == expected and all(type(v) is int and v > 0 for v in scopes.values()),
            f"{name}: recorded {actual}, expected {expected}")
    require(verdict == {"format": "hc-check/sierra-casm/v1", "mode": "metered", "scope": "complete",
                        "kernel": True, "proof_scopes": scopes,
                        **{k + "_sha256": sha256_file(v) for k, v in files.items()}}
            and verdict["kernel"] is True, f"{name}: invalid receipt fields or bytes")
    for cmd, key in [("cert", "certificate"), ("gas-meta", "meta"), ("casm", "casm")]:
        path = folder / ("reference." + key)
        extra = ["--claims", "registry"] if key == "certificate" else []
        execute(options.oracle, cmd, source, *extra, "-o", path)
        require(casm(path) == casm(files[key]) if key == "casm" else path.read_bytes() == files[key].read_bytes(),
                f"{name}: {key} differs from the release oracle")
    strict = run("strict", True)
    row = {"test": name, "pinned_case": PINNED.get(name), "receipt": verdict,
           "external_policy": "rejected" if expected else "accepted"}
    if not expected:
        require(strict[1].read_bytes() == receipt.read_bytes(), "policy altered a local receipt")
        row["partial_control"] = partial(options.checker, files, wallet)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("oracle", "rust", "haskell", "checker"):
        parser.add_argument(key, type=lambda p: Path(p).resolve())
    parser.add_argument("--report", type=Path)
    parser.add_argument("--keep-going", action="store_true")
    options = parser.parse_args()
    version = execute(options.oracle, "version").strip().removeprefix("cairo-lang ")
    require(version in (UPSTREAM_VERSION, LEGACY_VERSION), f"unexpected oracle {version}")
    declared = declared_scopes(OBLIGATIONS.read_text(encoding="utf-8"))
    tests = set(PINNED) | {BOXED} | set(examples())
    require(tests == declared | {"local"}, f"review missing or stale scopes {tests ^ (declared | {'local'})}")
    fixtures = {p.name: p for p in pinned(version)}
    rows = []
    with tempfile.TemporaryDirectory(prefix="hc-scope-policy-") as tmp:
        for name in sorted(tests):
            try:
                rows.append(check_policy(options, Path(tmp) / name, version, name, fixtures))
            except (ValueError, KeyError, subprocess.SubprocessError) as error:
                if not options.keep_going:
                    raise
                print(f"{version}/{name}: {error}", file=sys.stderr)
    require(len(rows) == len(tests), "incomplete external contract policy checks")
    if options.report:
        report = {"format": "hc-lean-policy/v1", "upstream": version, "complete_conditional": True,
                  "typed_guarantee": False, "external_scopes": sorted(declared), "cases": rows}
        options.report.parent.mkdir(parents=True, exist_ok=True)
        options.report.write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"{version}: {len(declared)} named external policies rejected with no publication, "
          "local metered replay passed, partial receipt and unproved typed flag refused")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
