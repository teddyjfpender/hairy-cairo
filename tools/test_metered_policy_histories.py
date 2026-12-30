"""Independent Rust testing-runner regression for the two counter policies.

Every decrease is followed by a real getter. Use the full test_metered_policy
driver separately for the Lean proof and the cross-kernel schedule audit.
"""
import argparse
from collections import Counter
from pathlib import Path
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_metered_policy as policy  # noqa: E402
from check_class_binding import Rejected, canonical, decode, digest, fixture_root, run, same  # noqa: E402

MAX = 2**128-1
# Avoid the fixed schedule's gas thresholds and their predecessors.
INTERVALS = [(129401, 130869), (130871, 131869), (131871, 2**28), (2**28, 2**64)]
REFUSED = [str(int.from_bytes(b"Syscall out of gas", "big"))]
SHORT = [str(int.from_bytes(b"u128_sub Overflow", "big"))]
# Canonical JSON arrays of the 70 decimal CASM words checked by the paired test.
IMAGES = {"allow": "682a13ee5b036e19924dad2742bac4531dbec80c69be01ebde1f139ba23671be",
          "deny": "9c5705935c91c82075336b787aedc8e55e4c0ee6e5c8d06f35b91caa7561ff91"}


def sequence(rng, initial):
    # Choose the same inputs for both policies. Mix amounts around the
    # expected balance with independent u128s, including late zero debits.
    balance = initial
    for k in range(96):
        band = (k//2) % len(INTERVALS)
        gas = rng.randrange(*INTERVALS[band])
        caller = rng.randrange(100, 2**31)
        amount = rng.choice([rng.randint(1, max(1, balance//12)), 0, min(MAX, balance+1),
                             rng.getrandbits(128), rng.randrange(1, 2**63)])
        if k % 13 == 7:
            amount = min(balance, rng.randrange(1, 2**100))
        if k == 87:
            amount = balance
        yield caller, amount, gas, rng.randrange(19481, 2**48)
        if amount <= balance and band >= 2:
            balance -= amount


def outcome(name, balance, amount, gas):
    """Branch, public result words, inclusive charge and exclusive parent steps."""
    if name == "deny":
        return "denied", [], 85910, 78
    if amount > balance:
        return "underflow", SHORT, 125870, 101
    if gas < 130870:
        return "failed_write", REFUSED, 125870, 101
    if gas < 131870:
        return "failed_event", REFUSED, 130870, 128
    return "committed", [], 131860, 129


def history(args, work, inputs, root, stock, selectors, child, name, batch, initial, calls):
    planned = [policy.counter.request("constructor", [initial, 42], gas=324554+batch)]
    expected = []
    balance = initial
    for caller, amount, gas, viewgas in calls:
        label, values, charge, steps = outcome(name, balance, amount, gas)
        before = balance
        if label == "committed":
            balance -= amount
        expected.append((label, before, balance, values, charge, steps))
        planned.extend((dict(name="decrease_counter", address=77, caller=caller,
                             calldata=[str(amount)], gas=gas, probe_status=True),
                        policy.counter.request("get_counter", expected=[balance], gas=viewgas)))
    rows, frames = policy.scenario_rows(args, work, inputs, root, stock, name+str(batch), child, planned)
    same(len(frames), 1+len(calls)*3, "number of frames")
    same(rows[0]["status"], "success", "history constructor")
    spent = 0
    for i, (call, result) in enumerate(zip(calls, expected, strict=True)):
        caller, amount, gas, viewgas = call
        label, before, balance, values, charge, steps = result
        index = 2*i + 1
        pair = policy.paired(rows[index], frames, index, amount, gas)
        settled = policy.check_pair(pair, selectors[228], caller, name == "allow", before, amount, gas, REFUSED)
        same(settled, balance, "journal and schedule disagree")
        parent = pair["parent"]
        same((parent["values"], parent["panic"], parent["left"], parent["steps"], parent["range"]),
             (values, bool(values), gas-charge, steps, [5 if name == "deny" else 7]), "decrease result")
        frame = frames[3*i+3]
        same((frame["call_index"], frame["path"], frame["committed"]), (index+1, [], True), "getter frame")
        getter = policy.receipt(rows[index+1], [], viewgas, frame)
        read = ["StorageRead", str(viewgas-14480), "0", policy.counter.KEY, str(viewgas-19480), "0", str(balance)]
        same((getter["caller"], getter["address"], getter["selector"], getter["panic"], getter["values"],
              getter["left"], getter["effects"], getter["steps"], getter["range"]),
             ("9", "77", selectors[0], False, [str(balance)], viewgas-17840, [read], 28, [2]), "post-call getter")
        if label == "committed":
            spent += amount
        same(balance+spent, initial, "conservation after each call")
        yield name, caller, amount, gas, label, before, balance, steps, parent["left"]


def check(args, work):
    rng = random.Random(args.seed)
    starts = [rng.getrandbits(128), 139, rng.randrange(2**90, 2**126), MAX-21]
    histories = [(n, list(sequence(rng, n))) for n in starts]
    target = policy.compile_policies(args.scarb, work)
    root, code = policy.counter.data(args.classes or fixture_root(policy.counter.VERSION))
    inputs, stock = work / "decoded", work / "root.json"
    run(args.oracle, "class-inputs", root, "-o", inputs)
    run(args.oracle, "class-casm", root, "-o", stock)
    same(decode(stock.read_bytes()), {k: v for k, v in code.items() if k != "pythonic_hints"}, "counter image")
    selectors = {row["offset"]: str(int(row["selector"], 16)) for kind in ("CONSTRUCTOR", "EXTERNAL")
                 for row in code["entry_points_by_type"][kind]}
    records = []
    for name, expected in IMAGES.items():
        child, image = policy.peer(args, target, name, work)
        same(digest(canonical(image["code"])), expected, name+" policy code")
        for batch, (initial, calls) in enumerate(histories):
            records.extend(history(args, work, inputs, root, stock, selectors, child, name, batch, initial, calls))
    totals = Counter(row[4] for row in records)
    same(sorted(totals), ["committed", "denied", "failed_event", "failed_write", "underflow"], "branch coverage")
    return dict(seed=args.seed, totals=totals, checked_pairs=len(records),
                distinct_gas=len({row[3] for row in records}), distinct_callers=len({row[1] for row in records}),
                records_sha256=digest(canonical(records)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "runner", "scarb"):
        parser.add_argument("--"+name, required=True, type=Path)
    parser.add_argument("--classes", type=Path, help="pinned cairo-lang-starknet test_data")
    parser.add_argument("--seed", type=int, default=165319)
    with tempfile.TemporaryDirectory(prefix="hc-policy-histories-") as directory:
        print(canonical(check(parser.parse_args(), Path(directory))).decode())


if __name__ == "__main__":
    try:
        main()
    except (Rejected, OSError, KeyError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f"[POLICY-HISTORIES] {exc}")
