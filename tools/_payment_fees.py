"""Check both five-input source policies and their original Sierra files."""

import hashlib
import json
import subprocess

from _common import UPSTREAM_VERSION
from _stand_in import require
from fetch_scarb import executable


HEADER = """pub fn main(payer: u128, recipient: u128, collector: u128, amount: u128, fee: u128) -> (u128, u128, u128) {
"""
SPLIT = "split128.cairo"
SURCHARGE = "surcharge128.cairo"
TEXTS = {
    SPLIT: HEADER + """    let remaining = payer - amount;
    let net = amount - fee;
    (remaining, recipient + net, collector + fee)
}
""",
    SURCHARGE: HEADER + """    let gross = amount + fee;
    (payer - gross, recipient + amount, collector + fee)
}
""",
}


DEBIT = [str(int.from_bytes(b"u128_sub Overflow", "big"))]
CREDIT = [str(int.from_bytes(b"u128_add Overflow", "big"))]
MAX = 2**128 - 1
THEOREM = "HairyCairoChecker.V1.SourceSierra.Fees.Exact"
OPERATIONS = {
    "split": ["payer-amount", "amount-fee", "recipient+net", "collector+fee"],
    "surcharge": ["amount+fee", "payer-gross", "recipient+amount", "collector+fee"],
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exact(policy, source, image):
    return {
        "result": "accepted", "claim": THEOREM, "policy": f"recorded-{policy}-fee", "table": [[0, 0]],
        "runs": "a recorded run exists for every input and all recorded returns agree",
        "inputs": ["payer", "recipient", "collector", "amount", "fee"],
        "outputs": ["payer", "recipient", "collector"], "operations": OPERATIONS[policy], "first_failure": True,
        "debit_panic": DEBIT, "credit_panic": CREDIT, "source_sha256": digest(source), "sierra_sha256": digest(image),
    }


def replay(t, policy, source, image, accept=False):
    command = [t.args.checker, f"source-sierra-{policy}", source, image, "--no-gas", "--json"]
    done = subprocess.run(command, capture_output=True)
    answer = json.loads(done.stdout)
    if accept:
        require(done.returncode == 0 and answer == exact(policy, source, image), f"{source} {image}: {answer}")
    else:
        require(done.returncode == 1 and answer["result"] == "refused"
                and answer["source_sha256"] == digest(source) and answer["sierra_sha256"] == digest(image),
                f"accepted or rebound {policy} {source} {image}: {answer}")


def examples(t, policy, image):
    """Differential controls on the same ten routes as Fees.Controls."""
    split = policy == "split"
    paid = ["35", "49", "4"] if split else ["31", "53", "4"]
    cases = [((65, 23, 0, 30, 4), "success", paid, 4),
             ((0, 0, 0, MAX, 1), "panic", DEBIT if split else CREDIT, 1),
             ((5, 0, 0, 1, 2) if split else (1, 0, 0, 1, 1), "panic", DEBIT, 2),
             ((2, MAX, MAX, 2 if split else 1, 1), "panic", CREDIT, 3),
             ((1, 0, MAX, 1 if split else 0, 1), "panic", CREDIT, 4)]
    for args, status, values, checks in cases:
        argv = [part for n in args for part in ["--arg", str(n)]]
        raw = subprocess.check_output([t.args.oracle, "run", image, "--no-gas", *argv])
        run = json.loads(raw)
        count = run["resources"]["builtins"]["range_check_builtin"]
        require((run["status"], run["values"], count) == (status, values, checks),
                f"{policy} oracle disagrees on {args}: {run}")


def substitutions(t, directory, policy, src, image):
    other = "surcharge" if policy == "split" else "split"
    replay(t, other, src, image)
    replay(t, policy, t.work / f"{other}128.cairo", image)
    for what in ("output", "adjacent", "jump", "entry", "operand", "credit", "debit", "typed-store",
                 "range", "width", "alias", "label", "callee"):
        doc = json.loads(image.read_bytes())
        statements = doc["statements"]
        types, functions = doc["type_declarations"], doc["funcs"]
        ops = doc["libfunc_declarations"]
        if what == "output":
            statements[10]["Invocation"]["args"].reverse()
        elif what == "adjacent":
            statements[8]["Invocation"]["branches"][0]["target"] = {"Statement": 9}
        elif what == "jump":
            statements[21]["Invocation"]["branches"][0]["target"] = {"Statement": 35}
        elif what == "entry":
            functions[0]["entry_point"] = 1
        elif what == "operand":
            statements[8]["Invocation"]["args"][2]["id"] = 2
        elif what in ("credit", "debit"):
            slot = 3 if (what == "debit") == (policy == "split") else 4
            types[slot]["long_id"]["generic_args"][1]["Value"][1][0] ^= 1
        elif what == "typed-store":
            statements[13]["Invocation"]["libfunc_id"] = ops[8]["id"]
        elif what == "range":
            statements[13]["Invocation"]["args"][0]["id"] = 16
        elif what == "width":
            types[7]["long_id"]["generic_args"].pop()
        elif what == "alias":
            functions[3]["id"]["id"] = functions[2]["id"]["id"]
        elif what == "label":
            functions[0]["signature"]["ret_types"][1]["debug_name"] = "other"
        else:
            ops[11]["long_id"]["generic_args"][0]["UserFunc"] = functions[2]["id"]
        changed = directory / f"{what}.json"
        changed.write_text(json.dumps(doc))
        replay(t, policy, src, changed)


def check_fee(t, policy):
    """Check both original representations and refuse a different arithmetic order."""
    path = t.work / f"{policy}128.cairo"
    name, claim = f"source-sierra-{policy}", f"source-to-sierra-{policy}"
    where = t.work / f"{policy}-cases"
    where.mkdir()
    saved = where / "certificate"
    ordinary = t.certify(path, "--no-gas", result="certified")
    require(not any(c["id"] == name for c in ordinary["units"][0]["checks"]), "fee check ran by default")
    flags = ["--no-gas", "--reject-external", "--require", claim]
    report = t.certify(path, *flags, "-o", saved, result="certified")
    require(set(report["claims"]) == set(ordinary["claims"]) | {claim}, "changed ordinary claims")
    unit = report["units"][0]
    checks = {c["id"]: c for c in unit["checks"]}
    require(checks["source-sierra"]["receipt"]["policy"] == "panic-results"
            and checks["sierra-casm-outcomes"]["receipt"]["panic_contents"] == "not-modeled",
            "silently strengthened another receipt")
    proof, = (p for p in unit["proved"] if p["claim"] == claim)
    require(proof["premises"] == [] and proof["strength"] == f"recorded-{policy}-fee"
            and proof["theorem"] == THEOREM and proof["checked_by"] == name
            and proof["functions"] == [f"{policy}128::{policy}128::main"], f"wrong proof: {proof}")
    source, image = saved / "program.cairo", saved / "sierra.json"
    require(source.read_bytes() == path.read_bytes() and checks[name]["receipt"] == exact(policy, path, image),
            "the receipt is for another source, Sierra program or fee policy")
    # Distinct source trees can give identical data on every input. Order is part of the claim.
    reversed_source = where / "reordered.cairo"
    if policy == "split":
        first, second = "    let remaining = payer - amount;", "    let net = amount - fee;"
        revised = path.read_text().replace(f"{first}\n{second}", f"{second}\n{first}")
    else:
        revised = path.read_text().replace("amount + fee", "fee + amount")
    reversed_source.write_text(revised)
    replay(t, policy, reversed_source, image)
    changed = where / "parameters.cairo"
    changed.write_text(path.read_text().replace("payer: u128, recipient:", "recipient: u128, payer:"))
    replay(t, policy, changed, image)
    changed.write_text(path.read_text().replace("amount", "price"))
    replay(t, policy, changed, image, True)
    duplicate = where / "ambiguous.json"
    duplicate.write_text(json.dumps(json.loads(image.read_bytes())).replace('"version": 1', '"versio\\u006e": 2, "version": 1', 1))
    bad = subprocess.run([t.args.checker, name, source, duplicate, "--no-gas", "--json"], capture_output=True)
    require(bad.returncode == 2 and b"duplicate object key" in bad.stderr, "accepted repeated version")
    replay(t, policy, source, image, True)
    examples(t, policy, image)
    substitutions(t, where, policy, source, image)

    project = where / "stock"
    (project / "src").mkdir(parents=True)
    (project / "Scarb.toml").write_text(
        f'[package]\nname = "{policy}128"\nversion = "0.1.0"\nedition = "2024_07"\n'
        '[lib]\n[cairo]\nenable-gas = false\n')
    original = project / "src/lib.cairo"
    original.write_bytes(path.read_bytes())
    subprocess.run([executable(UPSTREAM_VERSION), "--offline", "build"], cwd=project, check=True, capture_output=True)
    stock = project / f"target/dev/{policy}128.sierra.json"
    raw = stock.read_bytes()
    require("debug_info" in json.loads(raw) and raw != image.read_bytes(), "expected original Scarb file")
    replay(t, policy, original, stock, True)
    examples(t, policy, stock)
    substitutions(t, where, policy, original, stock)
    require(stock.read_bytes() == raw, "rewrote the original Scarb file")
    opposite = "split" if policy == "surcharge" else "surcharge"
    denied = t.certify(path, "--no-gas", "--require", f"source-to-sierra-{opposite}", result="not-certified")
    require(f"source-to-sierra-{opposite}" not in denied["claims"] and "source-to-sierra" in denied["claims"],
            "accepted the opposite fee policy or lost the ordinary proof")
    metered = t.certify(path, "--require", claim, result="not-certified")
    status = next(c["status"] for c in metered["units"][0]["checks"] if c["id"] == name)
    require(status == "not applicable", "accepted a metered fee program")
