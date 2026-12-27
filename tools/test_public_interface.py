"""Pin the names, formats and fields that other programs read from the tools.

Usage: python3 -I tools/test_public_interface.py HC_ORACLE HC HC_HS HC_CHECK

A program that calls `hc certify --json` compares some values as a whole. So a claim, a check or a field in this
file keeps its name and its meaning, and a list that is compared here gets no new word. New facts go into new
fields. The other tests check that the answers are true. This one checks that they stay readable.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION  # noqa: E402
from check_class_binding import fixture_root  # noqa: E402

CLAIMS = {"lowered-to-sierra", "sierra-to-casm", "typed", "typed-family", "safe-typing", "storage-safe",
          "source-to-sierra", "source-to-sierra-transfer", "source-to-sierra-split", "source-to-sierra-surcharge",
          "source-to-casm-honest", "source-to-casm", "source-to-casm-exact", "contract-class"}
RECORDED = {f"source-sierra-{policy}" for policy in ("transfer", "split", "surcharge")}
# The assumptions of the example class with a request for storage-safe, in the order of the report.
ASSUMED = ["run", "checker", "class", "costs", "allocation", "external_system", "gas_metadata", "range_check",
           "external_storage_gas"]
# The example of docs/certify.md.
TRANSFER = """fn main(payer: u128, payee: u128, amount: u128) -> (u128, u128) {
    (payer - amount, payee + amount)
}
"""


def require(condition: bool, message: str) -> None:
    if not condition:
        sys.exit(f"test_public_interface: {message}")


def ask(*command, **options):
    """The JSON that a program prints. It has no fraction and no key twice, so that any reader can compare it."""
    def fraction(text):
        raise ValueError(f"{command[1]} prints the fraction {text}")

    def fields(pairs):
        require(len(dict(pairs)) == len(pairs), f"{command[1]} prints a key twice")
        return dict(pairs)

    done = subprocess.run([str(part) for part in command], capture_output=True, text=True, **options)
    require(done.returncode == 0, f"{command[1]} ended with {done.returncode}: {done.stderr or done.stdout}")
    return json.loads(done.stdout, parse_float=fraction, object_pairs_hook=fields)


def only(rows: list, key: str, value: str) -> dict:
    found = [row for row in rows if row[key] == value]
    require(len(found) == 1, f"{len(found)} rows with the {key} {value}, not one")
    return found[0]


def inventory(hc: str, checker: str, env: dict) -> None:
    version = ask(hc, "version", "--json", "--tools", env=env)
    require((version["format"], version["error_format"], version["certify"]["format"])
            == ("hc-version/v1", "hc-error/v1", "hc-certify/v1"), "formats of hc version")
    require(UPSTREAM_VERSION in version["cairo"] and "certify.casm" in version["certify"]["capabilities"], "targets")
    require(CLAIMS <= set(version["certify"]["claims"]), f"lost {CLAIMS - set(version['certify']['claims'])}")
    for name in ("hc", "hc-check", "hc-oracle", "o2-run"):
        require({"available", "path", "sha256"} <= set(only(version["programs"], "name", name)), f"fields of {name}")
    known = ask(checker, "capabilities", "--json")
    require(known["format"] == "hc-check-capabilities/v1" and RECORDED <= set(known["commands"]), "checker commands")


def source(hc: str, checker: str, env: dict, work: Path) -> None:
    path, out = work / "send128.cairo", work / "transfer"
    path.write_text(TRANSFER)
    wanted = ["sierra-to-casm", "typed-family", "source-to-sierra", "source-to-casm-honest", "source-to-sierra-transfer"]
    report = ask(hc, "certify", path, "--no-gas", "--reject-external", "--require", ",".join(wanted), "--json",
                 "-o", out, env=env)
    require(report == json.loads((out / "report.json").read_text()), "the kept report is another one")
    require((report["result"], report["exit_code"], report["production"]) == ("certified", 0, False), "verdict")
    require(report["required"] == [{"claim": claim, "reached": True} for claim in wanted], "the field `required`")
    (unit,) = report["units"]
    for name in ("program.cairo", "sierra.json", "casm.json", "cert.json"):
        require(unit["sha256"][name] == hashlib.sha256((out / name).read_bytes()).hexdigest(), f"digest of {name}")
    # Each claim about the source has a row of its own, with the premises that only this claim has.
    for claim, check, premises in (("source-to-sierra", "source-sierra", []),
                                   ("source-to-casm-honest", "source-casm", ["honest_placement"]),
                                   ("source-to-sierra-transfer", "source-sierra-transfer", [])):
        proved, row = only(unit["proved"], "claim", claim), only(unit["checks"], "id", check)
        require(row["status"] == "accepted" and claim in row["claims"], f"{check} does not give {claim}")
        require(proved["checked_by"] == check and proved["premises"] == premises, f"premises of {claim}")
        require(proved["theorem"] == row["receipt"]["claim"], f"theorem of {claim}")
        require(set(premises) <= {a["name"] for a in unit["assumptions"]}, f"no text for the premises of {claim}")
    # The checker alone gives the same receipts.
    text, sierra, casm, cert, costs = (out / f for f in ("program.cairo", "sierra.json", "casm.json", "cert.json",
                                                         "costs.json"))
    for check, files in (("sierra-casm-complete", [sierra, casm, cert]), ("sierra-casm-outcomes", [sierra, casm, cert]),
                         ("source-sierra", [text, sierra]), ("source-casm", [text, sierra, casm, cert, costs]),
                         ("source-sierra-transfer", [text, sierra])):
        receipt = only(unit["checks"], "id", check)["receipt"]
        require(ask(checker, check, *files, "--no-gas", "--json") == receipt, f"receipt of {check}")
    same = ask(checker, "sierra-same", sierra, sierra, "0:0")
    require(same["format"] == "hc-check/same/v1" and same["functions"]
            == [{"old": 0, "new": 0, "result": "same", "evidence": "proved"}], "answer of sierra-same")


def compiled_class(hc: str, oracle: str, env: dict, work: Path) -> None:
    path = fixture_root(UPSTREAM_VERSION) / "hello_starknet__hello_starknet.contract_class.json"
    casm = work / "hello.compiled_contract_class.json"
    subprocess.run([oracle, "class-casm", path, "-o", casm], check=True)
    report = ask(hc, "certify", path, "--casm", casm, "--require", "storage-safe", "--json", env=env)
    require(report["input"]["kind"] == "contract class", "kind of the input")
    (unit,) = report["units"]
    receipt = only(unit["checks"], "id", "compiled-class")["receipt"]
    require(receipt["evidence"] == "compared" and receipt["equal"] == ["bytecode", "entry points"],
            f"the comparison with --casm says {receipt['equal']}")
    require(receipt["file_sha256"] == hashlib.sha256(casm.read_bytes()).hexdigest(), "digest of the compiled class")
    require(receipt["not_compared"] == ["hints", "segment lengths"], f"not compared: {receipt['not_compared']}")
    require(only(unit["proved"], "claim", "storage-safe")["premises"] == ["external_storage_gas"], "storage premise")
    # A report has the assumptions of the claims that somebody asked for, and of no other.
    require(set(report["claims"]) == {"sierra-to-casm", "storage-safe"}, f"claims without a request: {report['claims']}")
    names = [row["name"] for row in unit["assumptions"]]
    require(names == ASSUMED, f"assumptions of a class: {names}")
    for entry in unit["entry_points"]:
        require({"kind", "selector", "name", "function_id", "statement", "offset"} <= set(entry)
                and entry["claim"] == "storage-safe", "fields of an entry point")


    # The claim of the prover for whole classes needs the whole image. Nobody has such a prover, so the claim is refused.
    done = subprocess.run([hc, "certify", path, "--casm", casm, "--require", "contract-class", "--json"], env=env,
                          capture_output=True, text=True)
    require(done.returncode == 1, f"contract-class without a prover: {done.returncode}")
    receipt = only(json.loads(done.stdout)["units"][0]["checks"], "id", "compiled-class")["receipt"]
    require((receipt["equal"], receipt["not_compared"]) == (
        ["bytecode", "entry points", "hints", "segment lengths", "compiler version"], ["pythonic_hints"]),
        f"the comparison of the whole image says {receipt}")


def main() -> None:
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    oracle, hc, hs, checker = (str(Path(tool).resolve()) for tool in sys.argv[1:])
    env = {k: v for k, v in os.environ.items() if not k.startswith("HC_") or k == "HC_CORELIB"}
    env |= {"HC_HS": hs, "HC_CHECK": checker, "HC_ORACLE": oracle}
    with tempfile.TemporaryDirectory() as folder:
        inventory(hc, checker, env)
        source(hc, checker, env, Path(folder).resolve())
        compiled_class(hc, oracle, env, Path(folder).resolve())
    print("test_public_interface: names, formats, fields and receipts are as documented")


if __name__ == "__main__":
    main()
