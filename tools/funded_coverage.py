"""Independently account for all guarded entries without changing the unrestricted gate."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from semantic_coverage import check_lir, contract, encoded, independent, require


# Solved wallet at *every* declared function in order, including panic helpers.
WALLETS = {
    "closures": [3170, 3770, 1870, 1870, 700, 700, 700, 400],
    "felt_div": [3170, 3670, 1870, 700, 700, 400],
    "loop_break": [2970, 3470, 1870, 1870, 1870, 700, 700, 1870, 1870, 700, 700, 400],
    "loop_sum": [2870, 1870, 1870, 700, 700, 1870, 700, 400],
    "mutual_recursion": [1870, 2570, 2870, 700, 700, 1870, 400, 1870, 700],
    "recursion_fib": [1980, 2380, 700, 1980, 400],
    "u16_math": [3070, 3570, 1870, 700, 700, 700, 400],
    "u256_divmod": [3470, 4070, 1970, 700, 700, 700, 400],
}
# These three layouts prove a smaller net-credit bound. The last entries are payload helpers.
REFUNDS = {"felt_div": 800, "u16_math": 700, "u256_divmod": 800}
TOKEN_COSTS = {
    "account_multisig", "bitwise_u256", "erc20_allowance", "gas_with_builtins", "hash_mix",
    "keccak_u256", "merkle_claim", "pedersen_hash", "poseidon_hash", "shifts_pow2",
    "sn_secp256k1", "sn_secp256r1", "tx_nonce_hash", "u256_checked_math",
}
# Bind the complete installed receipts independently for each release and producer.
PINS = {
    "2.19.6": {"reference": "3f5101f91932693f924f6477d17a89be0d5ac65ee40d51ad520149cd9e8ea463",
               "native": "464012b7ca707e664150a249c99b127477397fbf559f4fd048b49887987db371"},
    "2.22.0": {"reference": "c77e7e8fb788a7a60ed565db1acd289ba6f5a1aa50ab764cc0b1f24c9160ff12",
               "native": "87174b434b585372f1831b968e86cfef26550df2fa8571fbca90746f3d2c6c3a"},
}
THEOREM = "HairyCairoChecker.V1.Funded.Checked."
GUARD = "entry-counter-plus-headroom-lt-2^64"


def expected(version, name, backend, raw, lir):
    program = json.loads(raw)
    functions, statements = program["funcs"], program["statements"]
    require(backend["sierra_sha256"] == sha256(raw).hexdigest() and backend["kernel"] is True
            and backend["mode"] == "metered" and backend["scope"] == "complete",
            f"{name}: detached funded target")
    if lir is not None:
        check_lir(version, lir, backend, len(functions), len(statements))
    result = contract(version, "exact-family", backend, len(functions), len(statements), lir)
    # The funded theorem has its own guarded domain and prints no exactness claim.
    del result["exactness"], result["exactness_theorem"]
    if lir is not None:
        result["composition"] = THEOREM+"placed"
    limits = []
    for i, (fn, wallet) in enumerate(zip(functions, WALLETS[name], strict=True)):
        headroom = (REFUNDS[name] if i < 3 else 0) if name in REFUNDS else wallet
        limits.append(dict(id=fn["id"]["id"], entry=fn["entry_point"], wallet=wallet, headroom=headroom))
    result.update(format="hc-check/funded/v1", guard=GUARD, limits=limits,
                  policy="net-refund" if name in REFUNDS else "entry-reserve",
                  theorem=THEOREM+"sound", domain=THEOREM+"entries_exact", budget=THEOREM+"funded")
    return result


def review(version, base, rows, paired):
    """Reconstruct the entire contract from actual Sierra and independently bound artifacts."""
    routes = ("reference", "native") if paired else ("reference",)
    names = {row["case"] for row in rows}
    require(len(names) == len(rows) and WALLETS.keys() <= names, "missing or duplicate funded cases")
    ledgers = {route: [] for route in routes}
    for row in rows:
        name = row["case"]
        require(set(row.get("funded", {})) == set(routes), f"{name}: missing or surplus funded route")
        for route in routes:
            receipt = row["funded"][route]
            tag = f"{version}/{name}/{route}"
            if name not in WALLETS:
                refusal = "OBL-FUNDED-PRICE" if name in TOKEN_COSTS else "OBL-FUNDED"
                require(receipt == {"refusal": refusal}, f"{tag}: unreviewed funded decision")
                continue
            native = route == "native"
            raw = row["native_sierra"].encode() if native else (base/name/"program.sierra.json").read_bytes()
            lir, backend = row["native_lir"] if native else None, row["operations"][route]["backend"]
            program = json.loads(raw)
            require(row["status"] == "conditional" and "source_receipts" not in row
                    and independent(version, name, route, row["semantics"][route], backend,
                                    len(program["funcs"]), len(program["statements"]), lir),
                    f"{tag}: guarded evidence promoted")
            want = expected(version, name, backend, raw, lir)
            require(encoded(receipt) == encoded(want), f"{tag}: invalid funded proof or entry domain")
            ledgers[route].append((name, receipt))
    summary = {}
    for route, ledger in ledgers.items():
        digest = sha256(encoded(sorted(ledger))).hexdigest()
        require(digest == PINS[version][route], f"{version}/{route}: funded bindings changed ({digest})")
        summary[route] = dict(programs=len(ledger), functions=sum(x["functions"] for _, x in ledger),
                              statements=sum(x["statements"] for _, x in ledger),
                              net_refund=sum(x["policy"] == "net-refund" for _, x in ledger),
                              entry_reserve=sum(x["policy"] == "entry-reserve" for _, x in ledger))
    return summary


def invoke(checker, base, scratch, name, route):
    work = scratch/name
    native = route == "native"
    if native:
        work = work/"native"
    program = work if native else base/name
    sierra, casm = program/"program.sierra.json", program/"program.casm.json"
    cert = work/"cert.json"
    cli = [checker, "sierra-casm-funded", sierra, casm, cert]
    placement = ["--lir", work/"lir.json", work/"lir-cert.json"] if native else []
    prices = ["--meta", work/"meta.json", "--costs", work/"costs.json", "--json"]

    def run(args):
        return subprocess.run(args, text=True, capture_output=True, timeout=90)

    def refusal(proc, reason):
        require(proc.returncode == 1 and not proc.stdout and
                proc.stderr.startswith(f"{cert}: rejected: {reason}"),
                f"{name}/{route}: expected {reason}, got {proc.returncode} {proc.stderr[:200]}")

    result = run(cli+placement+prices)
    if name not in WALLETS:
        reason = "OBL-FUNDED-PRICE" if name in TOKEN_COSTS else "OBL-FUNDED"
        refusal(result, reason+":")
        return {"refusal": reason}
    require(result.returncode == 0 and not result.stderr,
            f"{name}/{route}: funded proof refused {result.stderr[:280]}")
    receipt = json.loads(result.stdout)
    with TemporaryDirectory(dir=work) as directory:
        changed = Path(directory)/"changed.json"
        for index, reason in [(1, "OBL-META-BIND:"), (3, "OBL-META-SOLVE:")]:
            data = json.loads(prices[index].read_bytes())
            data["sierra_sha256"] = "f"*64
            changed.write_text(json.dumps(data))
            altered = prices.copy()
            altered[index] = changed
            refusal(run(cli+placement+altered), reason)
        code = json.loads(casm.read_bytes())
        code["instructions"][0]["size"] += 1
        changed.write_text(json.dumps(code))
        refusal(run([*cli[:3], changed, cert]+placement+prices), "OBL-AUTO-CASM:")
        refusal(run(cli+placement+["--runs", changed]+prices), "OBL-FUNDED:")
        if native:
            refusal(run(cli+prices), "OBL-SEMANTIC-PROFILE:")
            changed.write_bytes(placement[1].read_bytes()+b"\n")
            refusal(run(cli+["--lir", changed, placement[2]]+prices), "LIR: artifact digest mismatch")
        missing = run(cli+placement+["--no-gas", "--json"])
        require(missing.returncode != 0 and not missing.stdout and "expected" in missing.stderr,
                f"{name}/{route}: accepted unpriced funded proof")
    return receipt


def verify(checker, version, base, scratch, rows, paired, jobs):
    routes = ("reference", "native") if paired else ("reference",)
    require(all("funded" not in row for row in rows), "stale funded receipts")
    tasks = [(row, route) for row in rows for route in routes]

    def prove(task):
        row, route = task
        return invoke(checker, base, scratch, row["case"], route)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        receipts = list(pool.map(prove, tasks))
    for (row, route), result in zip(tasks, receipts, strict=True):
        row.setdefault("funded", {})[route] = result
    return review(version, base, rows, paired)
