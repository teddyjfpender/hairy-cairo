"""Locate and compare actual gas transitions, separately from final spend.

A withdrawal may need more gas than an execution eventually consumes. Each
reported positive boundary is witnessed by adjacent VM runs. No monotonicity
is assumed for Cairo programs that observe or branch on the remaining gas.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from functools import cache
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import sha256_file  # noqa: E402
from check_native import GAS, PROFILES, UPSTREAM_VERSION, Failed, invoke, validate_runner  # noqa: E402


def transition(matches, spend: int) -> int:
    """Return one adjacent false-to-true edge or zero if the ordinary output is already present."""
    if type(spend) is not int or not 0 <= spend <= GAS:
        raise ValueError("invalid initial gas spend")
    if not matches(GAS):
        raise ValueError("upper budget did not reproduce the ordinary run")
    if matches(0):
        return 0
    low, high = 0, max(1, spend)
    while not matches(high):
        low, high = high, min(GAS, 2 * high)
    while high > low + 1:
        midpoint = (low + high) // 2
        if matches(midpoint):
            high = midpoint
        else:
            low = midpoint
    if matches(high - 1) or not matches(high):
        raise ValueError("unwitnessed transition")
    return high


# Keep probing earlier native boundaries after a fix moves the observed edge.
# The intermediate 60,270 edge exposed a redundant return-stack copy.
SERDE = "corpus/serde_roundtrip"
SERDE_EDGES = (60_070, 60_270, 63_180, 83_900)


def probe_budgets(name, version, boundaries):
    edges = set(boundaries)
    if name == SERDE and version == "2.22.0":
        edges.update(SERDE_EDGES)
    return sorted({max(0, x + d) for x in edges for d in (-1, 0, 1)})


def check_serde(budget, outcome):
    """Derive the closed Order observation without consulting either compiler.

    Gas amounts are pinned VM observations, not a proof of the gas schedule.
    """
    amount = (2 << 128) + 5
    path = [int.from_bytes(s, "big") for s in (b"ETH", b"USDC", b"STRK")]
    # Owner, low and high limbs, Fee, length and path, then Option::Some.
    cells = [0x0123456789ABCDEF, amount % (1 << 128), amount >> 128, 10_000, 7,
             len(path), *path, 0, 1_700_000_000]
    checksum = 0
    for cell in cells:
        checksum = 3 * checksum + cell  # All intermediate values fit in felt252.
    if budget == 60_069:
        expected = ("panic", [str(int.from_bytes(b"Out of gas", "big"))], 58_100)
    elif budget in {x + d for x in SERDE_EDGES for d in (-1, 0, 1)}:
        expected = ("success", [str(len(cells)), str(checksum), "1"], 57_400)
    else:
        return
    if tuple(outcome) != expected:
        raise ValueError(f"{SERDE}: unexpected result at {budget} gas: {outcome}")


def measure(vm: Path, work: Path, name: str, row: dict) -> dict:
    upstream = PROFILES[row.get("upstream", UPSTREAM_VERSION)] / name.split("/")[1] / "program.sierra.json"
    native = work / "metered" / name / "native.json"
    sample, = row["samples"]
    if sample["inputs"] or row["status"] != "pass" or not row["measured_gas"]:
        raise ValueError(f"{name}: expected a passing metered ::main with no inputs")
    native_digest, reference_digest = sha256_file(native), sha256_file(upstream)
    if (row.get("native_sha256", native_digest) != native_digest
            or row.get("reference_sha256", reference_digest) != reference_digest):
        raise ValueError(f"{name}: changed input program for budget comparison")
    primary = (sample["status"], sample["values"])

    @cache
    def run(program: Path, budget: int):
        try:
            obj = json.loads(invoke(vm, "run", program, "--available-gas", str(budget)))
        except Failed as error:
            if str(error) == f"{vm.name}: Error: Not enough gas to call function.":
                return "entry-refusal", [], None
            raise
        if (obj["gas"] is not True or obj["status"] not in ("success", "panic")
                or not isinstance(obj["values"], list)
                or not all(type(s) is str and s.isascii() and s.isdecimal() for s in obj["values"])):
            raise ValueError(f"{name}: invalid VM response")
        used = obj["gas_consumed"]
        if (not isinstance(used, str) or not used.isascii() or not used.isdecimal()
                or int(used) > budget or obj["gas_counter"] != str(budget - int(used))):
            raise ValueError(f"{name}: invalid gas counter at {budget}")
        return obj["status"], obj["values"], int(used)

    def locate(program: Path, spend: int) -> int:
        if run(program, GAS) != (*primary, spend):
            raise ValueError(f"{name}: stale native report or VM inputs")
        return transition(lambda budget: run(program, budget)[:2] == primary, spend)

    local, reference = (locate(program, spend)
                        for program, spend in zip((native, upstream), sample["gas"], strict=True))
    budgets = probe_budgets(name, row.get("upstream", UPSTREAM_VERSION), (local, reference))
    changes, counters, observations = [], [], []
    for budget in budgets:
        left, right = run(native, budget), run(upstream, budget)
        if name == SERDE and row.get("upstream", UPSTREAM_VERSION) == "2.22.0":
            check_serde(budget, left)
            check_serde(budget, right)
        observations.append({"budget": budget, "native": list(left), "reference": list(right)})
        if left[:2] != right[:2]:
            changes.append(budget)
        if left[2] != right[2]:
            counters.append(budget)
    return {"sierra_sha256": reference_digest, "native_sierra_sha256": native_digest,
            "native": local, "reference": reference,
            "budgets": budgets, "observations": observations,
            "changed_status_or_values": changes, "changed_gas": counters}


def check_floor(actual: dict, baseline: dict) -> None:
    if actual.keys() != baseline.keys():
        raise ValueError("budget case set changed, review every newly visible or missing gas counter")
    for name, row in actual.items():
        old = baseline[name]
        if row["sierra_sha256"] != old["sierra_sha256"] or row["reference"] != old["reference"]:
            raise ValueError(f"{name}: upstream Sierra or observed transition changed")
        if old["native"] == old["reference"] and row["native"] != row["reference"]:
            raise ValueError(f"{name}: lost matching transition")
        if row["native"] > max(old["native"], old["reference"]):
            raise ValueError(f"{name}: increased gas needed to recover the ordinary output")
        for metric in ("changed_status_or_values", "changed_gas"):
            if not old[metric] and row[metric]:
                raise ValueError(f"{name}: new difference in {metric}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vm", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("work", type=Path, help="the --work directory used by check_native.py")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--floor", type=Path)
    parser.add_argument("--target-cairo", choices=sorted(PROFILES), default=UPSTREAM_VERSION)
    parser.add_argument("--jobs", type=int, default=int(os.getenv("HC_CHECK_JOBS", "4")))
    args = parser.parse_args()
    data = json.loads(args.report.read_bytes())
    validate_runner(args.vm, args.target_cairo)
    cases = sorted(f"corpus/{p.parent.name}" for p in PROFILES[args.target_cairo].glob("*/program.cairo"))
    if any(data[n]["metered"]["upstream"] != args.target_cairo for n in cases):
        raise ValueError("native report and VM target differ")
    names = [name for name in cases if data[name]["metered"]["measured_gas"]]
    if not names:
        raise ValueError("no visible counters")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        def check(name):
            return name, measure(args.vm, args.work, name, data[name]["metered"])
        results = dict(pool.map(check, names))
    values = list(results.values())
    print(f"budget transitions: {len(values)} metered programs, "
          f"{sum(len(r['budgets']) for r in values)} matched-budget comparisons, "
          f"{sum(r['native'] == r['reference'] for r in values)} equal boundaries, "
          f"programs with different outcomes: {sum(bool(r['changed_status_or_values']) for r in values)}")
    for name, result in results.items():
        for obs in result["observations"]:
            if obs["native"][:2] != obs["reference"][:2]:
                print(f"  incompatible {name} at {obs['budget']} gas, "
                      f"native {obs['native'][:2]}, reference {obs['reference'][:2]}")
    if args.floor:
        check_floor(results, json.loads(args.floor.read_bytes()))
    args.out.write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
