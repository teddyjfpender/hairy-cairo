"""Summarize observed metered corpus gas boundaries without hiding missing counters."""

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
        if not isinstance(native, int) or not isinstance(reference, int):
            raise ValueError(f"{name}: invalid gas counters")
        deltas["higher" if native > reference else "lower" if native < reference else "equal"] += 1
        probes = sample["budgets"]
        expected = sorted({max(0, gas + d) for gas in (native, reference) for d in (-1, 0, 1)})
        if [b["budget"] for b in probes] != expected:
            raise ValueError(f"{name}: missing or repeated budget")
        changed = [b["budget"] for b in probes if b["native"][:2] != b["reference"][:2]]
        parity = native == reference and all(b["native"] == b["reference"] for b in probes)
        if parity != (row["same_gas"] and row["same_boundaries"]):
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


if __name__ == "__main__":
    print(json.dumps(summarize(json.loads(Path(sys.argv[1]).read_bytes())), indent=2))
