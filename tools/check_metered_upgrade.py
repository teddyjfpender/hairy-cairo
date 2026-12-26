"""Reproduce cairo-vm-lean #239 in the official testing runner.

Each row starts from default Starknet state. class-run registers the class
as hc-bound. The empty-registry journal adapter has a different domain.
No VM proof or complete entry credit is awarded by this check.
"""
from pathlib import Path
import json
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_class_binding import decode, fixture_root, run, same  # noqa: E402
from contract_coverage import PAIRS, RECORD, pair  # noqa: E402

NAME = "upgradable_counter__counter_contract"
DECLARED = "0x68632d626f756e64"
# Class hash, total budget, status, gas consumed. In particular, enough gas
# to pay the final net charge is insufficient to execute the whole call.
CASES = (
    ("0", 74009, "panic", 10000),
    ("0", 85009, "panic", 80010),
    ("0", 85010, "panic", 85010),
    ("0", 96010, "panic", 85010),
    (DECLARED, 96000, "panic", 91010),
    (DECLARED, 96009, "panic", 91010),
    (DECLARED, 96010, "success", 96000),
    (DECLARED, 96011, "success", 96000),
)


def check(oracle):
    pin = decode(PAIRS.read_bytes())[UPSTREAM_VERSION][NAME]
    original, _ = pair(fixture_root(UPSTREAM_VERSION), NAME, pin)
    entries = decode(RECORD.read_bytes())["classes"][NAME]["entries"]
    [upgrade] = [e for e in entries if e["kind"] == "external" and e["name"] == "upgrade"]
    same((upgrade["statement"], upgrade["offset"]), (245, 344), "upgrade moved")
    calls = [[dict(selector=upgrade["selector"], calldata=[value], gas=budget)]
             for value, budget, _, _ in CASES]
    with tempfile.TemporaryDirectory() as tmp:
        src, dest = Path(tmp) / "calls.json", Path(tmp) / "result.json"
        src.write_text(json.dumps(calls))
        run(oracle, "class-run", original, src, "-o", dest)
        result = decode(dest.read_bytes())
    same((result["format"], result["upstream"], result["class_sha256"]),
         ("hc-test/class-run/v1", f"cairo-lang-{UPSTREAM_VERSION}", sha256_file(original)),
         "upgrade runner identity")
    for case, sequence in zip(CASES, result["sequences"], strict=True):
        [row] = sequence
        same((row["status"], row["gas"]), case[2:], f"upgrade {case[0]} at budget {case[1]}")
    print(f"upgrade — {len(CASES)} official runner cases, VM host proof open (cairo-vm-lean #239)")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve(strict=True))
