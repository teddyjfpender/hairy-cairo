"""Show what the recorded calls spend their gas on, before and after `hc optimize --contract`.

    python3 -I bench/contracts/spending.py --ekubo .. --decoded .. --ecosystem .. --saved DIR --out FILE

`--saved` is the folder that `reprice.py --save` wrote. The price of each statement comes from
`hc-oracle class-gas`, how often it runs from the trace of the pinned compiler's code, and the price of
each request from the gas counter around it. The rest of the gas that a call pays is `unused`: a
branch paid for the dearest way through its function and took a cheaper one. The sum of all groups is
the gas that the runner measured, so nothing is left out.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reprice import ROOT, normalized, read, require  # noqa: E402
from run import call, replay, resolve, select  # noqa: E402

GROUPS = ("requests", "hashes", "arguments", "conversions", "arithmetic", "arrays", "moves", "calls", "gas", "other",
          "unused")
MOVES = {"store_temp", "store_local", "alloc_local", "finalize_locals", "rename", "dup", "drop", "snapshot_take",
         "struct_construct", "struct_deconstruct", "struct_snapshot_deconstruct", "enum_init", "enum_match",
         "enum_match_v2", "enum_snapshot_match", "branch_align", "jump", "into_box", "unbox", "local_into_box",
         "const_as_immediate", "const_as_box", "felt252_const", "revoke_ap_tracking", "enable_ap_tracking",
         "disable_ap_tracking", "upcast", "box_forward_snapshot", "null", "nullable_from_box", "match_nullable"}


def group(op: str) -> str:
    if op.endswith("_syscall"):
        return "requests"
    if op in ("pedersen", "hades_permutation") or op.startswith("storage_") and "base" in op:
        return "hashes"
    if op in ("array_snapshot_pop_front", "span_pop_front_wrapper"):
        return "arguments"
    if op in ("function_call", "coupon_call"):
        return "calls"
    if op in ("withdraw_gas", "withdraw_gas_all", "redeposit_gas", "get_builtin_costs"):
        return "gas"
    if op.startswith("array_") or op.startswith("span_"):
        return "arrays"
    if op in MOVES:
        return "moves"
    if op.endswith("_try_from_felt252") or op.endswith("_from_felt252") or op.endswith("_to_felt252") or op == "downcast":
        return "conversions"
    if any(part in op for part in ("overflowing", "divmod", "mul", "bitwise", "_eq", "is_zero", "sqrt", "bounded_int",
                                   "felt252_add", "felt252_sub", "u512", "div_rem", "diff")):
        return "arithmetic"
    return "other"


class Prices:
    """What each statement of a class costs at each of its branches."""

    def __init__(self, table):
        self.operations, self.costs = table["operations"], table["costs"]
        self.rows, self.words, self.prices = table["statements"], table["code_end"], table["prices"]
        self.prepaid, self.entry = table["syscall_prepaid"], table["entry_gas"]
        self.size = [b[0] - a[0] for a, b in zip(self.rows, self.rows[1:] + [[self.words]])]
        self.into = Counter(to for row in self.rows for to in row[4])
        self.unknown = 0  # gas of branches for which the trace does not say which way they took

    def runs(self, at, visits):
        """How often the way that starts at `at` ran, or nothing if another way meets it before its first instruction."""
        while self.into[at] == 1:
            if self.size[at]:
                return visits.get(at, 0)
            if len(self.rows[at][4]) != 1:
                return None
            at = self.rows[at][4][0]
        return None

    def spent(self, visits):
        out = Counter()
        for at, n in visits.items():
            _, op, cost, _, after = self.rows[at]
            if op is None:
                continue
            name, branches = self.operations[op], self.costs[cost]
            amounts = [sum(x * y for x, y in zip(b, self.prices, strict=True)) for b in branches]
            if len(set(amounts)) == 1:
                out[name] += n * amounts[0]
                continue
            taken = [self.runs(to, visits) for to in after]
            if taken.count(None) == 1:
                taken[taken.index(None)] = n - sum(x for x in taken if x is not None)
            elif None in taken:
                # Count the cheapest branch. The difference stays in `unused`.
                rest = n - sum(x for x in taken if x is not None)
                self.unknown += rest * (max(amounts) - min(amounts))
                out[name] += rest * min(a for a, x in zip(amounts, taken, strict=True) if x is None)
                taken = [x or 0 for x in taken]
                n -= rest
            require(None not in taken and sum(taken) == n, f"statement {at}: {name}: {taken} of {n}")
            out[name] += sum(x * y for x, y in zip(taken, amounts, strict=True))
        return out


def spending(prices, row):
    visits = {int(k): v for k, v in row["statement_visits"].items()}
    by = prices.spent(visits)
    # A request pays the least price of a request with its own statement, and the rest at the host.
    host = sum(effect[1] for effect in normalized(row["effects"]))
    groups = Counter()
    for name, amount in by.items():
        groups[group(name)] += amount
    groups["requests"] += host
    groups["unused"] = row["gas_consumed"] - sum(groups.values())
    return {"gas": row["gas_consumed"], "groups": {k: groups[k] for k in GROUPS},
            "operations": dict(by.most_common(12)), "host": host}


def profile(args, work, name, calls, files):
    src, entries, stock, path = files
    scenario, table = work / "scenario.json", work / "class-gas.json"
    scenario.write_text(json.dumps({"calls": [dict(c, profile=True) for c in calls], "include_effects": True}))
    call(args.oracle, "class-gas", path, "-o", table)
    out = json.loads(call(args.runner, "contract", src, "--class", path, "--stock", stock, "--entry-costs", entries,
                          "--scenario", scenario))
    prices = Prices(read(table))
    rows = []
    for step, row in zip(calls, out["calls"], strict=True):
        require(row["status"] == step.get("status", "success"), f"{name} {step['name']}: different outcome")
        rows.append({"name": step["name"], "status": row["status"], **spending(prices, row)})
    print(f"  {prices.unknown} gas of branches with an unknown way", file=sys.stderr)
    return rows


COLUMNS = {"requests": ("requests",), "hashes": ("hashes",), "arithmetic, conversions": ("arithmetic", "conversions"),
           "arrays, arguments": ("arrays", "arguments"), "moves, calls": ("moves", "calls", "other"),
           "gas tests, unused": ("gas", "unused")}


def table(record, chosen):
    """A row for the successful calls of each class, or of one entry point: `(label, class, name or None)`."""
    out = ["| Successful calls | Number | Gas before | Gas after | " + " | ".join(f"Of it {k}" for k in COLUMNS) + " |",
           "| --- |" + " ---: |" * (3 + len(COLUMNS))]
    for label, contract, name in chosen:
        rows = [p for p in record["contracts"][contract] if p[0]["status"] == "success" and name in (None, p[0]["name"])]
        old, new = (sum(p[i]["gas"] for p in rows) for i in (0, 1))
        parts = [sum(p[1]["groups"][g] for p in rows for g in groups) for groups in COLUMNS.values()]
        require(sum(parts) == new, f"{label}: the groups do not add up")
        out.append(f"| {label} | {len(rows)} | {old:,} | {new:,} | " + " | ".join(f"{100 * x / new:.0f}%" for x in parts)
                   + " |")
    return "\n".join(out)


CHOSEN = [("ERC20 `transfer`", "openzeppelin", "transfer"), ("ERC20 `transfer_from`", "openzeppelin", "transfer_from"),
          ("ERC20 `approve`", "openzeppelin", "approve"), ("Account", "openzeppelin-account", None),
          ("Multisig", "openzeppelin-multisig", None), ("ERC721", "openzeppelin-erc721", None),
          ("Golden Token", "golden-token", None), ("Number Guess", "number-guess", None), ("Vesu", "vesu", None),
          ("Vesu V2", "vesu-v2", None), ("Renderer", "death-mountain-renderer", None)]


TOKEN = ("transfer", "approve", "transfer_from", "balance_of")


def ceiling(now, unfolded):
    """What a compiler could save at most in each token call, from the records of `hc optimize` and of `unfolded.py`.
    The requests have to stay. The last column is the saving if all else cost nothing."""
    out = ["| Call | Class | Gas | Requests | Of it paid at the host | Hashes | Rest | If hashes and rest were free |",
           "| --- | --- |" + " ---: |" * 6]
    first = lambda record, name: next(p for p in record["contracts"]["openzeppelin"]
                                      if p[0]["name"] == name and p[0]["status"] == "success")
    for name in TOKEN:
        old, new = first(now, name)
        again, best = first(unfolded, name)
        require(old["gas"] == again["gas"], f"{name}: the records are about different classes")
        for label, row in (("original", old), ("`hc optimize`", new), ("unfolded", best)):
            asked, hashes = row["groups"]["requests"], row["groups"]["hashes"]
            rest = row["gas"] - asked - hashes
            out.append(f"| `{name}` | {label} | {row['gas']:,} | {asked:,} | {row['host']:,} | {hashes:,} | {rest:,} | "
                       f"{100 * (hashes + rest) / row['gas']:.1f}% |")
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--ekubo", type=Path)
    parser.add_argument("--decoded", type=Path)
    parser.add_argument("--ecosystem", type=Path, required=True)
    parser.add_argument("--saved", type=Path, help="the folder of reprice.py --save, for the new classes")
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--suite", choices=["contracts", "clob"], default="contracts")
    parser.add_argument("--only", action="append")
    parser.add_argument("--ceiling", type=Path, metavar="RECORD",
                        help="print what a compiler could save at most in each token call. RECORD is an earlier output "
                             "for the classes of `hc optimize`, and --saved is the folder of unfolded.py")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    index, rows = replay.load(), {}
    for name, (module, calls) in select(args, parser).items():
        old = resolve(args, module, index)
        with tempfile.TemporaryDirectory(prefix="hc-spending-") as tmp:
            pair = [profile(args, Path(tmp), name, calls, old)]
            if args.saved:
                saved = args.saved / name
                new, stock = saved / "new.contract_class.json", Path(tmp) / "new.stock.json"
                call(args.oracle, "class-casm", new, "-o", stock)
                bundle = saved / "bundle" if (saved / "bundle").exists() else saved
                pair.append(profile(args, Path(tmp), name, calls, (bundle / "program.sierra.json",
                                                                   bundle / "program.entries.json", stock, new)))
        rows[name] = [list(x) for x in zip(*pair, strict=True)]
        print(name, len(calls), "calls", flush=True)
    record = {"format": "hc-bench/spending/v1", "cairo": replay.TARGET, "contracts": rows}
    args.out.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
    if args.saved and all(c in rows for _, c, _ in CHOSEN):
        print(table(record, CHOSEN))
    if args.ceiling:
        print(ceiling(read(args.ceiling), record))


if __name__ == "__main__":
    main()
