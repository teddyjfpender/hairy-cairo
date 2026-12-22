"""Measure safe typed returns, the weakest of the three semantic levels.

A receipt says that no invocation is ill-typed and that every return has the
declared shapes. It does not say that a return exists or that it is unique. The
result is kept outside a row's `semantics`, so the release gate cannot count it.
"""
import json
import re
import subprocess

from semantic_coverage import EXACTNESS, encoded, require

LABEL = "safe-typed-returns"
THEOREMS = "HairyCairoChecker.V1.AutomaticSafe."
# Programs that have this level and neither of the two stronger ones, on both
# routes. A lost program fails the measurement, and so does an unreviewed one.
ONLY_SAFE = {"2.22.0": frozenset(
    "bytes31_ops debug_branch felt_compare panic_message range_iterator range_signed "
    "uint_narrow unreachable_branch".split())}


def attempt(checker, files, native=False):
    """One independent run. Only an explicit refusal of this level counts as open."""
    lir = ["--lir", files["lir"], files["lir_certificate"]] if native else []
    done = subprocess.run([str(x) for x in [
        checker, "sierra-casm-safe", files["sierra"], files["casm"], files["certificate"], *lir,
        "--meta", files["meta"], "--costs", files["costs"], "--json"]],
        text=True, capture_output=True, timeout=120)
    if done.returncode == 0:
        return json.loads(done.stdout)
    found = re.search(r"rejected: (OBL-AUTO-(?:SAFE|TYPE): .+)", done.stderr)
    require(done.returncode == 1 and not done.stdout and found, f"unexpected safe typing failure {done.stderr[:300]}")
    return {"refusal": found[1]}


def contract(version, backend, functions, statements, lir=None):
    result = dict(format="hc-check/safe-typing/v1", upstream="cairo-lang-" + version, backend=backend,
                  scope="all-functions", functions=functions, statements=statements, exactness=LABEL,
                  return_exists=False, return_unique=False, opaque_types="cell-count-only",
                  theorem=THEOREMS + "sound", casm_theorem=THEOREMS + "machine",
                  casm="conditional-on-Automatic.Run", machine_existence=False,
                  source_preservation=False, production=False, route="sierra")
    if lir is not None:
        result.update(route="lir-sierra", lir_sha256=lir["lir_sha256"],
                      lir_certificate_sha256=lir["certificate_sha256"], composition=THEOREMS + "placed")
    return result


def verify(version, rows, paired):
    """Check every receipt against its artifacts and count each route."""
    require(LABEL not in {label for label, _ in EXACTNESS.values()}, "ambiguous exactness label")
    counts = {}
    for route in ("reference", "native") if paired else ("reference",):
        safe, only = [], set()
        for row in rows:
            tag, result = f"{version}/{row['case']}/{route}", row["safe_typing"][route]
            stronger = "refusal" not in row["semantics"][route]
            if set(result) == {"refusal"}:
                require(not stronger, f"{tag}: a stronger level without this one ({result['refusal']})")
                continue
            backend, lir = row["operations"][route]["backend"], None
            functions, statements = row["functions"], row["statements"]
            if route == "native":
                program, lir = json.loads(row["native_sierra"]), row["native_lir"]
                functions, statements = len(program["funcs"]), len(program["statements"])
            require(encoded(result) == encoded(contract(version, backend, functions, statements, lir)),
                    f"{tag}: invalid safe typing receipt")
            safe.append((functions, statements))
            if not stronger:
                only.add(row["case"])
        if version in ONLY_SAFE:
            require(only == ONLY_SAFE[version],
                    f"{version}/{route}: safe typing changed: {sorted(only ^ ONLY_SAFE[version])}")
        counts[route] = {"programs": len(safe), "functions": sum(f for f, _ in safe),
                         "statements": sum(s for _, s in safe), "without_stronger_level": len(only)}
    return counts
