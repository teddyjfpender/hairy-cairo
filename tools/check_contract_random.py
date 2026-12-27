"""Search for sources that the contract reader misunderstands, with random contracts.

The reader of `hc-check contract-source` is trusted text. If it gives a source a wrong meaning, the class of this very source normally
does something else, and the comparison refuses it. So this tool writes random contracts (tools/contract_random.py), compiles
each one with the official compiler, and compares it with its own class. A refusal by the reader (`source:`) is a construct that it does not
know. A refusal by the comparison (`sierra:`) is a mistake of the reader or a limit of the walk. To tell them apart, the evaluator
of the source and the class also get the same random calls: every system call and result must agree. It fails if a call differs, or if
the comparison refuses for a reason that is not in `LIMITS`. A search finds faults and does not prove that there are none.

    check_contract_random.py --hs HC_HS [--seed N] [--contracts N] [--report FILE] [--keep FOLDER]
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import re
import subprocess
from shutil import rmtree
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_contract_class import call, put  # noqa: E402
from check_contract_source import ROOT, Source, build, replay, tools, verdict  # noqa: E402
from contract_random import contract, words  # noqa: E402
from starknet_host_script import require, strings  # noqa: E402

OPTIONS = [("--seed", dict(type=int, default=1)), ("--contracts", dict(type=int, default=24)),
           ("--report", dict(type=Path, help="write the result of every contract")),
           ("--keep", dict(type=Path, help="keep the sources with a finding in this folder"))]
# Refusals by the comparison that are limits of the walk and no fault of the reader, each with a function that shows it (`shown`).
# These have a reason of their own.
LIMITS = {
    "no quotient is known": ("a quotient of a constant", "fn {n}(self: @T, x: u128) -> u128", "0_u128 / x"),
    "a result without known limbs": ("a sum in a product of `u256`", "fn {n}(self: @T, x: u256) -> u256", "(x + 1) * (x + 2)"),
    "a felt without a range": ("a number from a constant that is not reduced", "fn {n}(self: @T, x: u128) -> u128",
                               "((-1_felt252) * (-1_felt252) + 0).try_into().unwrap_or(x)"),
    # The random contracts have no bitwise operators on integers.
    # They have no loops, and no `?` in a helper with `self`.
    "a jump out of an expression": ("`?` in a function with `self`", "fn {n}(self: @T, x: u128) -> u128", "self.half(x).unwrap_or(7)"),
    "a gas withdrawal that is not the one of the wrapper": ("a loop", "fn {n}(self: @T, x: u128) -> u128", "let mut i = x; while i > 10 { i -= 1; } i"),
    "Builtin.bitwise": ("a bitwise operator on integers", "fn {n}(self: @T, x: u128) -> u128", "(x & 3) | (x ^ 5)"),
}
# For these the comparison has another term than the source, or follows a path that cannot happen. A wrong reading would give the same
# reasons, so they count only for an entry point that has such an operation (`Body.hard`), and the calls must show that it agrees.
HARD = [
    ("a product of a product in `u256`", "fn {n}(self: @T, x: u256) -> u256", "x * x * x"),
    ("a product of constants of `u256`", "fn {n}(self: @T, x: u256) -> u256", "3_u256 * 5_u256"),
    ("a `u256` from a negative constant", "fn {n}(self: @T, x: u256) -> u256", "let a: u256 = (-1_felt252).into(); a"),
    ("a number from a negative constant", "fn {n}(self: @T, x: u128) -> u128", "(-1_felt252).try_into().unwrap_or(x)"),
    ("a quotient of a number and itself", "fn {n}(self: @T, x: u128) -> u128", "let a = x / x; a * a"),
    # The random contracts have no such map.
    ("a map with the key `()`", "fn {n}(self: @T, x: u128) -> u128", "x / 2 + self.unit.read(())"),
]
SHOWN = """#[starknet::interface]
trait IK<T> {{ {0} }}
#[starknet::contract]
mod k {{
    use starknet::storage::{{Map, StorageMapReadAccess}};
    #[storage]
    struct Storage {{ unit: Map<(), u128> }}
    fn odd(x: u128) -> Option<u128> {{ if x == 1 {{ None }} else {{ Some(x) }} }}
    #[generate_trait]
    impl H of HT {{ fn half(self: @ContractState, x: u128) -> Option<u128> {{ let y = odd(x)?; Some(y / 2) }} }}
    #[abi(embed_v0)]
    impl K of super::IK<ContractState> {{ {1} }}
}}
"""


# A contract with more paths than the checker follows in this time is left out, and counted.
SECONDS = 60


def kind(reason):
    """A reason without its numbers and names."""
    return re.sub(r"`[^`]*`", "`..`", re.sub(r"statement \d+", "statement N", reason)) if reason.startswith("source") else re.sub(r"statement \d+", "statement N", reason)


def limit(reason, hard):
    """The refusal says nothing about the reader."""
    other = any(x in reason for x in ("differ", "after the end", "does not make"))
    return reason.startswith("source: ") or any(x in reason for x in LIMITS) or hard and other


def shown(args, work):
    """Each limit has a function that is refused for it, although the calls agree with the source."""
    rows = [*((reason, *x) for reason, x in LIMITS.items()), *(("differ", *x) for x in HARD)]
    heads = [head.format(n=f"f{i}") for i, (_, _, head, _) in enumerate(rows)]
    text = SHOWN.format(" ".join(f"{h};" for h in heads), " ".join(f"{h.replace('@T', '@ContractState')} {{ {row[3]} }}" for h, row in zip(heads, rows, strict=True)))
    entries = {f"f{i}": ["u256" if "x: u256" in h else "u128"] for i, h in enumerate(heads)}
    built = valid(args, text, entries, work / "shown")
    require(not isinstance(built, str), f"the limits: {built}")
    source, job, artifact, _ = built
    found = verdict(args, source, job, Path(job["sierra"]).parents[1])[1]
    for i, (reason, what, _, _) in enumerate(rows):
        require(found[f"f{i}"]["result"] == "refused" and reason in found[f"f{i}"]["reason"], f"{what} is no limit any more: {found[f'f{i}']}")
    _, _, differ = called(args, random.Random(1), source, artifact, found, entries, work / "shown")
    require(not differ, f"the limits: {differ}")
    return len(rows)


def valid(args, text, entries, folder, others=None):
    """Compiles the contract. An entry point that the compiler rejects is taken out. Gives the source and its files, or nothing."""
    for at in range(6):
        place = folder / f"try{at}"
        place.mkdir(parents=True)
        path = place / "unit.cairo"
        path.write_text(text)
        modules = []
        for m, other in (others or {}).items():
            modules.append((m, place / f"{m.replace('::', '_')}_.cairo"))
            modules[-1][1].write_text(other)
        source = Source(path, "k", at="unit::a::n" if others else "unit", modules=tuple(modules), edition="2024_07")
        try:
            return source, *build(args, source, place / "class"), entries
        except ValueError as error:
            if "host-run class failed" not in str(error):
                raise
            # The message is cut, so ask the compiler again.
            project = place / "class-project"
            said = subprocess.run([args.runner, "class", "--allow-warnings", project], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True).stderr
            lines = text.split("\n")
            blocks = [b for b in re.split(r"\n(?=error)", said) if b.startswith("error")]
            wrong = {lines[int(m[1]) - 1] for b in blocks for m in [re.search(rf"{'a/n' if others else 'lib'}\.cairo:(\d+):", b)] if m}
            names = {m[1] for x in wrong for m in [re.match(r"fn (f\d+)\(ref self: ContractState|fn (f\d+)\(self: @ContractState", x)] if m} - {None}
            names |= {m[1] for x in wrong for m in [re.match(r"fn (f\d+)\(self: @ContractState", x)] if m}
            if not names or len(names) == len(entries):
                return blocks[0][:300] if blocks else said[-300:]
            text = "\n".join(x for x in lines if not any(x.startswith(f"fn {n}(") for n in names))
            entries = {n: ts for n, ts in entries.items() if n not in names}
    return "too many rejected entry points"


def called(args, rng, source, artifact, rows, entries, work):
    """Random calls on one state, by the class and by the evaluator of the source."""
    given = [(n, sum((words(rng, t) for t in entries[n]), [])) for n in entries for _ in range(3)]
    rng.shuffle(given)
    given = [(n, d if rng.random() > 0.03 else d[:-1] if d and rng.random() < 0.5 else [*d, 1]) for n, d in given]
    steps = [dict(address="77", caller=rng.choice(("12", "13", "0")), entry=rows[n]["selector"], calldata=strings(d), gas=10**9) for n, d in given]
    path = put(work / "scenario.json", dict(classes=[], episodes=[dict(tx={}, blocks=[], steps=steps, watch=dict(addresses=["77"], keys=[]))]))
    (seen,) = [e["steps"] for e in json.loads(call(args.runner, "run", artifact, path))]
    job = [dict(name=n, calldata=strings(d), gas=10**9, price=0, **{k: s[k] for k in ("calls", "data", "ending")})
           for (n, d), s in zip(given, seen, strict=True)]
    wrong, compared = [], 0
    # The evaluator stops at the first difference. Go on without this entry point.
    done = replay(source, put(work / "job.json", [job]))
    if done.returncode == 0:
        compared = int(done.stdout)
    else:
        wrong.append(done.stderr.strip()[-600:])
    return compared, sum(s["ending"] == "returned" for s in seen), wrong


def one(args, seed, work):
    """The result for one contract."""
    rng = random.Random(seed)
    text, entries, hard, others = contract(rng)
    folder = work / str(seed)
    try:
        built = valid(args, text, entries, folder, others)
        if isinstance(built, str):
            return dict(seed=seed, rejected=built)
        source, job, artifact, entries = built
        try:
            answer, rows = verdict(args, source, job, Path(job["sierra"]).parents[1], SECONDS)
        except subprocess.TimeoutExpired:
            return dict(seed=seed, slow=len(entries))
        row = dict(seed=seed, unread=answer["unread"], entries=len(entries), accepted=[n for n, r in rows.items() if r["result"] == "accepted"],
                   refused={n: r["reason"] for n, r in rows.items() if r["result"] != "accepted"}, hard=sorted(hard & set(rows)))
        if not rows:
            return row | dict(whole=answer["reason"])
        row["calls"], row["returned"], row["differ"] = called(args, rng, source, artifact, rows, entries, folder)
        if args.keep and (row["differ"] or any(not r.startswith("source: ") for r in row["refused"].values())):
            args.keep.mkdir(parents=True, exist_ok=True)
            for m, path in source.files():
                (args.keep / f"{seed}{'' if m == source.at else '-' + m.replace('::', '-')}.cairo").write_text(path.read_text())
        return row
    except Exception as error:  # noqa: BLE001 -- a failure of another tool must not end a long search, and is reported
        return dict(seed=seed, failed=str(error)[-600:])
    finally:
        rmtree(folder, ignore_errors=True)


def main():
    args = tools(__doc__, OPTIONS)
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        limits = shown(args, Path(folder))
        rows = list(pool.map(lambda at: one(args, args.seed * 1_000_000 + at, Path(folder)), range(args.contracts)))
    if args.report:
        args.report.write_text(json.dumps(rows, indent=1) + "\n")
    read = [r for r in rows if "entries" in r]
    refused = Counter(kind(x) for r in read for x in r["refused"].values())
    accepted, entries = sum(len(r["accepted"]) for r in read), sum(r["entries"] for r in read)
    failed = [r for r in rows if "failed" in r]
    print(f"random contracts: {len(rows)} from seed {args.seed}, {sum('rejected' in r for r in rows)} rejected by the compiler, "
          f"{sum('slow' in r for r in rows)} without an answer in {SECONDS} seconds, "
          f"{sum('whole' in r for r in read)} refused as a whole; {accepted} of {entries} entry points agree with their source, "
          f"{sum(n for x, n in refused.items() if x.startswith('source: '))} are outside of the reader")
    calls = sum(r.get("calls", 0) for r in read)
    print(f"random calls: {calls} agree with the evaluator of the source, and {sum(r.get('returned', 0) for r in read)} calls return")
    print(f"limits: {limits} are shown by a function each; {sum(len(r['hard']) for r in read)} entry points have an operation of `HARD`")
    for x, n in refused.most_common():
        if not x.startswith("source: "):
            print(f"  {n} x {x}")
    differ = [f"{r['seed']}: {x}" for r in read for x in r.get("differ", [])]
    unknown = [f"{r['seed']} {n}: {x}" for r in read for n, x in r["refused"].items() if not limit(x, n in r["hard"])]
    require(not failed, f"{len(failed)} contracts failed: {failed[:3]}")
    require(not differ, f"{len(differ)} contracts whose calls differ from the source: {differ[:5]}")
    require(not unknown, f"{len(unknown)} refusals by the comparison that are no known limit: {unknown[:5]}")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        sys.exit(f"error: {error}")
