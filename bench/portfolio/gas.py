"""Summarize observed metered corpus gas boundaries without hiding missing counters."""

import argparse
from collections import Counter
import json
from pathlib import Path
import sys


def summarize(data):
    corpus = Path(__file__).resolve().parents[2] / "conformance/corpus"
    cases = {f"corpus/{p.parent.name}" for p in corpus.glob("*/program.cairo")}
    rows = {k: v["metered"] for k, v in data.items() if k.startswith("corpus/")}
    if cases != rows.keys() or any(r["status"] != "pass" for r in rows.values()):
        raise ValueError("need all pinned metered cases with matching ordinary runs")
    out, deltas = {}, Counter()
    for name, row in sorted(rows.items()):
        if not row["measured_gas"]:
            continue
        sample, = row["samples"]
        native, reference = sample["gas"]
        if any(type(value) is not int or value < 0 for value in (native, reference)):
            raise ValueError(f"{name}: invalid gas counters")
        deltas["higher" if native > reference else "lower" if native < reference else "equal"] += 1
        probes = sample["budgets"]
        expected = sorted({0} | {max(0, gas + d) for gas in (native, reference) for d in (-1, 0, 1)})
        if [b["budget"] for b in probes] != expected:
            raise ValueError(f"{name}: missing or repeated budget")
        changed = [b["budget"] for b in probes if b["native"][:2] != b["reference"][:2]]
        parity = native == reference and all(b["native"] == b["reference"] for b in probes)
        if (row["same_gas"] != (native == reference)
                or row["same_boundaries"] != all(b["native"] == b["reference"] for b in probes)):
            raise ValueError(f"{name}: inconsistent gas verdict")
        out[name] = dict(native=native, reference=reference, probes=len(probes),
                         changed_status_or_values=changed, parity=parity)
    if not out:
        raise ValueError("no gas meters observed")
    print(f"{len(rows)} regular runs, {len(out)} measured, {dict(deltas)}, "
          f"{sum(r['probes'] for r in out.values())} probes, "
          f"{sum(bool(r['changed_status_or_values']) for r in out.values())} different outcomes, "
          f"{sum(r['parity'] for r in out.values())} full matches", file=sys.stderr)
    return out


def check_floor(current, baseline):
    if current.keys() != baseline.keys():
        raise ValueError("changed set of metered cases, review each missing or new counter")
    for name, row in current.items():
        previous = baseline[name]
        if row["reference"] != previous["reference"]:
            raise ValueError(f"{name}: pinned reference spend changed")
        if previous["parity"] and (not row["parity"] or row["native"] != row["reference"]):
            raise ValueError(f"{name}: lost gas or boundary parity")
        if not previous["changed_status_or_values"] and row["changed_status_or_values"]:
            raise ValueError(f"{name}: introduced a gas-dependent output difference")
        if row["native"] > max(previous["native"], row["reference"]):
            raise ValueError(f"{name}: increased gas spend above the reference")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--floor", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    data = summarize(json.loads(args.report.read_bytes()))
    if args.floor:
        check_floor(data, json.loads(args.floor.read_bytes()))
    text = json.dumps(data, indent=2)
    if args.out:
        args.out.write_text(text + "\n")
    else:
        print(text)


if __name__ == "__main__":
    main()
