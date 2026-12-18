"""Check mirrored transfers against both a sequential ledger and the unmodified VM."""

from concurrent.futures import ThreadPoolExecutor
import os
import json
from pathlib import Path
from random import Random
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_fold import ROOT, casm, mutations, run  # noqa: E402

EXAMPLE = (ROOT / "bench/parity/dict_transfers/program.cairo").read_text()
EXAMPLE = EXAMPLE[EXAMPLE.index("use core::"):]
MAX = 2**128 - 1


def source(rate, fee, rotate):
    text = EXAMPLE.replace("10 * round + k.into() + 1", f"{rate} * round + k.into() + {fee}")
    if rotate:
        text = text.replace("accounts: u32, rounds: u128, start: u128",
                            "rounds: u128, start: u128, accounts: u32")
    for old, new in [("accounts", "count"), ("rounds", "cycles"), ("start", "initial"),
                     ("bal", "table"), ("round", "period"), ("applied", "updated")]:
        text = text.replace(old, new)
    return text


def sequential(n, t, opening, rate, fee):
    """Actually execute the checked payments, including self-payments and skips."""
    balances = [opening] * n
    accepted = 0
    for r in range(t):
        for k in range(n):
            amount = rate*r + k + fee
            if amount > balances[k]:
                continue
            balances[k] -= amount
            balances[n-1-k] += amount
            if balances[n-1-k] > MAX:
                return None
            accepted += 1
    if sum(balances) > MAX:
        return None
    checksum = sum((i+1)*x for i, x in enumerate(balances))
    refund = 4050 * (n + n*t + 3*accepted)
    return [sum(balances), checksum, accepted], refund


def samples(rate, fee):
    rng = Random(849 + 33*rate + fee)
    yield from [(0, 0, 0), (1, 1, MAX), (2, 1, MAX), (3, 0, MAX),
                (2, 0, 2**96-1), (2, 0, 2**96), (2, 0, 2**96+1),
                (1, 1, 0), (7, 3, 1), (8, 8, 100), (9, 8, 0)]
    for n, t in [(0, 4), (1, 7), (3, 0), (5, 4), (8, 8), (12, 1)]:
        threshold = max(n*t, rate*t + n + fee)
        for offset in [-1, 0, 1]:
            yield n, t, max(0, threshold+offset)
    for _ in range(12):
        n, t = rng.randrange(12), rng.randrange(8)
        yield n, t, rng.randrange(2*(1 + rate*t + n + fee))


def controls(check, oracle, root):
    """Compile well-typed variations that change observable operations."""
    edits = [
        ("start);", "start + 1);"), ("accounts - 1 - k", "k"),
        ("amount <= from_balance", "amount < from_balance"),
        ("from_balance - amount", "amount"), ("to_balance + amount", "to_balance + from_balance"),
        ("get(to)", "get(from)"), ("insert(to,", "insert(from,"),
        ("applied += 1;", "applied += 2;"), ("10 * round + k.into()", "10 * round"),
        ("10 * round", "4294967296 * round"), ("total += b", "total += start"),
        ("(k + 1).into()", "k.into()"), ("(total, check, applied)", "(total, check, 0)"),
        ("bal.insert(k.into(), start);", "bal.insert(k.into(), start);\n        let _ = bal.get(k.into());"),
    ]
    src, s = root / "alternate.cairo", root / "alternate.json"
    for old, new in edits + [("", "")]:
        changed = EXAMPLE.replace(old, new, 1)
        if old and changed == EXAMPLE:
            raise ValueError(f"ineffective control {old}")
        src.write_text(changed)
        run(oracle, "compile", src, "-o", s, *(["--no-gas"] if old else []))
        try:
            run(check, "plan-fold", s, expect=3)
        except RuntimeError as error:
            raise ValueError(f"unexpected transfer plan for change {old!r} to {new!r}") from error
    return len(edits) + 1


def exercise(bins, root, rate, fee, rotate):
    hc, oracle, vm, check, fold = bins
    loc = root / str(rate)
    loc.mkdir()
    src = loc / "private.cairo"
    src.write_text(source(rate, fee, rotate))
    docs = [loc / f"{k}.json" for k in ("sierra", "before", "after", "proof")]
    s, old, new, proof = docs
    run(oracle, "compile", src, "-o", s, "--no-gas")
    run(vm, "casm", s, "-o", old)
    run(fold, s, old, "-o", new, "--cert", proof, "--checker", check)
    run(check, "casm-fold", *docs)
    plan = json.loads(proof.read_bytes())
    if (plan["kind"], plan["rate"], plan["fee"]) != ("ledger", rate, fee):
        raise ValueError(f"unexpected transfer plan {plan}")
    run(hc, "assemble-ir", new, "-o", loc / "rust")
    run(vm, "artifact", new, "-o", loc / "reference")
    if casm(loc / "rust") != casm(loc / "reference"):
        raise ValueError("different assembled artifact")

    def execute(code, n, t, opening):
        args = (t, opening, n) if rotate else (n, t, opening)
        argv = [arg for x in args for arg in ("--arg", str(x))]
        return json.loads(run(vm, "run", s, "--casm", code, "--standalone", *argv))

    fast = fallback = panics = 0
    for n, t, opening in samples(rate, fee):
        expected = sequential(n, t, opening, rate, fee)
        ref, result = (execute(f, n, t, opening) for f in (old, new))
        if any(result[k] != ref[k] for k in ("status", "values", "gas_consumed", "gas_counter")):
            raise ValueError(f"changed effect for {rate, fee, n, t, opening}: {ref} vs {result}")
        if expected is None:
            if result["status"] != "panic":
                raise ValueError("expected overflow")
            panics += 1
        elif (result["status"] != "success" or result["values"] != list(map(str, expected[0]))
              or result["gas_counter"] != str(expected[1])):
            raise ValueError(f"ledger error for {rate, fee, n, t, opening}: {result} vs {expected}")
        if max(n*t, rate*t + n + fee) <= opening < 2**96:
            if (result["steps"] > 50 or result["memory_holes"] != 0
                    or result["builtins"] != {"range_check_builtin": 5}):
                raise ValueError(f"missed funded path {result}")
            fast += 1
        else:
            if not ref["steps"] < result["steps"] <= ref["steps"] + 33:
                raise ValueError(f"unexpected fallback cost {ref} vs {result}")
            fallback += 1

    # Four billion iterations are infeasible to replay. Derive the expected
    # checksum by summing the final balance of each key, without the cubic.
    n, t, opening = 65535, 65535, 2**96-1
    result = execute(new, n, t, opening)
    checksum = sum((k+1)*(opening + t*(n-1-2*k)) for k in range(n))
    if (result["status"] != "success" or result["values"] != list(map(str, (n*opening, checksum, n*t)))
            or result["gas_counter"] != str(4050*(n + 4*n*t)) or result["steps"] > 50):
        raise ValueError("large funded batch failed")
    return fast, fallback, panics, (mutations(check, loc, docs) if rate == 7 else 0)


def main():
    if len(sys.argv) != 6:
        sys.exit("check_ledger.py HC ORACLE O2_RUN CHECK FOLD")
    bins = [Path(p).resolve() for p in sys.argv[1:]]
    tests = [(7, 1, True), (35, 2, False), (12345, 37, True), (1, 0, False),
             (0, 2, True), (65539, 1, False), (2**32-1, 2**32-1, True)]
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(int(os.getenv("HC_CHECK_JOBS", "3"))) as pool:
        root = Path(tmp)
        jobs = [pool.submit(exercise, bins, root, *sample) for sample in tests]
        invalid = controls(bins[3], bins[1], root)
        fast, fallback, panics, changed = map(sum, zip(*(job.result() for job in jobs)))
    print(f"ledger: {fast} funded, {fallback} fallback VM pairs including {panics} panics, "
          f"{len(tests)} large batches, {invalid} source controls and {changed} alterations rejected")


if __name__ == "__main__":
    main()
