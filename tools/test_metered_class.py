"""Run a real required claim on an original pair and check its narrowly scoped record.

The optional --counter target requires the separate MeteredCounter proof.
Refusals, observations, cached proofs and ordinary lowering cannot pass.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_metered_class as adapter  # noqa: E402
import metered_instance as instance  # noqa: E402
from _common import REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_class_binding import Rejected, decode, digest, fixture_root, require, same  # noqa: E402
from check_contract_vm import COUNTER, MINIMAL, VM_PIN  # noqa: E402
from contract_coverage import PAIRS, pair  # noqa: E402


TARGETS = {
    MINIMAL: "external:0x1fc3f77ebc090777f567969ad9823cf6334ab888acb385ca72668ec5adbde80",
    COUNTER: "external:0x3370263ab53343580e77063a719a5865004caff7f367ec136a6cdd34b6786ca",
}


def checked_record(name, report, files):
    """Assert both the positive call theorem and the negative coverage boundaries."""
    require(report["result"] == "certified" and report["exit_code"] == 0
            and report["production"] is False and report["source_covered"] is False, "scope")
    minimal = name == MINIMAL
    outcomes = name == MINIMAL
    grants = ["contract-entry", "sierra-to-casm", "contract-class"]
    if outcomes:
        grants.append("typed-family")
    require(sorted(report["claims"]) == sorted(grants), "changed proof scope")
    [unit] = report["units"]
    checks = {c["id"]: c for c in unit["checks"]}
    statuses = {k: c["status"] for k, c in checks.items()}
    required = {"compiled-class": "accepted", "sierra-casm-complete": "accepted",
                "sierra-casm-typed": "refused", "sierra-casm-outcomes": "accepted" if outcomes else "refused",
                "contract-class": "accepted", "contract-entry": "accepted"}
    require(required.items() <= statuses.items(), f"incorrect checks: {statuses}")
    if outcomes:
        outcome = checks["sierra-casm-outcomes"]["receipt"]
        scope = {"scope": "all-functions-outcomes", "functions": 4, "statements": 52,
                 "sierra": "total-exact-return-family", "casm": "conditional-on-Automatic.Run",
                 "panic_contents": "not-modeled", "theorem": "HairyCairoChecker.V1.AutomaticOutcome.check_sound"}
        require(scope.items() <= outcome.items(), "changed metered outcome scope")
        same(checks["sierra-casm-complete"]["receipt"], outcome["backend"], "unbound outcome check")
    pins = decode(PAIRS.read_bytes())[UPSTREAM_VERSION][name]
    image = checks["compiled-class"]["receipt"]
    require({"hints", "entry points", "bytecode", "segment lengths", "compiler version"}
            <= set(image["equal"]) and image["file_sha256"] == pins["compiled_sha256"], "wrong image")
    expected = {k: sha256_file(files / k) for k in adapter.FILES.values()}
    dispatch = "class-entries.json"
    same({**expected, dispatch: sha256_file(files / dispatch)}, unit["sha256"], "saved inputs")
    require(expected["input.contract_class.json"] == pins["original_sha256"], "wrong original")
    receipt = checks["contract-class"]["receipt"]
    one = checks["contract-entry"]["receipt"]
    require(receipt["format"] == "hc-class-check/v2" and receipt["profile"] == adapter.PROFILE
            and receipt["ok"] is True and receipt["charged"] is True
            and receipt["vm_source_sha256"] == VM_PIN and receipt["sha256"] == expected, "class proof")
    require(receipt["scope"] == "compiled-vm" and
            receipt["theorem"] == "CheckedClass.whole", "wrong class scope")
    require(any("typed Sierra outcomes" in line for line in report["not_covered"]) == (not outcomes),
            "scope must reflect the separate Sierra outcome check")
    require(one["format"] == "hc-entry-check/v1" and one["entry"] == TARGETS[name]
            and one["sha256"] == expected and one["image_sha256"] == pins["compiled_sha256"],
            "entry receipt")
    require(len(receipt["entries"]) == (1 if minimal else 4), "incomplete dispatch")
    covered = {row["name"]: row for row in receipt["entries"] if row["reason"] == ""}
    same(sorted(covered), ["empty"] if minimal else ["constructor", "decrease_counter", "get_counter", "increase_counter"],
         "entry proof scope")
    proved = covered["empty" if minimal else "get_counter"]
    if not minimal:
        for method, obligation in (("constructor", adapter.CONSTRUCTOR), ("get_counter", adapter.GETTER),
                                   ("increase_counter", adapter.INCREASE), ("decrease_counter", adapter.DECREASE)):
            for key, value in obligation.items():
                same(covered[method][key], value, "changed entry domain")
            same(covered[method]["claim"], "contract-entry", "missing entry proof")
        require(covered["constructor"]["offset"] == 344 and
                covered["constructor"]["claim"] == "contract-entry", "constructor entry")
    same(one["entries"], [proved], "unrelated proof")
    require(proved["name"] == ("empty" if minimal else "get_counter")
            and proved["kind"] + ":" + proved["selector"] == TARGETS[name] and proved["offset"] == 0
            and proved["domain"] and proved["claim"] == "contract-entry", "changed target")
    premises = set(receipt["always"] + proved["premises"])
    require(set(adapter.ALWAYS) <= premises <= {r["name"] for r in unit["assumptions"]}, "omitted assumption")
    names = ["identical", "selected", "typed", "rows"]
    names += ["calls", "history", "whole"] if minimal else [
        "getter", "construct", "readback", "increase", "decrease", "history", "whole", "rollback", "unique"]
    audited = receipt["proof"]["theorems"]
    require(set(audited) == {"CheckedClass." + k for k in names} and
            all(set(a) <= instance.AXIOMS for a in audited.values()), "axiom audit")
    require(one["theorem"] == proved["theorem"] == ("CheckedClass.calls" if minimal else "CheckedClass.getter"),
            "wrong entry proof")
    require(not receipt["together"] and receipt["history"].get("theorem") == "CheckedClass.history", "history")
    return {"name": name, "statuses": required, "claims": sorted(grants),
            "compiled_sha256": pins["compiled_sha256"], "selected": TARGETS[name], "receipt": receipt}


def controls(args, files, tmp):
    """Mutate the evidence before Lean. This must fail before any expensive rebuild."""
    data = {k: (files / f).read_bytes() for k, f in adapter.FILES.items()}
    for role, content in data.items():
        source = decode(content)
        altered = json.dumps({**source, "unbound": True}).encode()
        folder = tmp / role
        folder.mkdir()
        try:
            if role == "source":
                adapter.identify(altered)
            else:
                adapter.project(args, folder, dict(data, **{role: altered}))
        except Rejected as e:
            require(str(e).startswith(("class projection mismatch", "no metered theorem")), str(e))
        else:
            raise Rejected(f"accepted changed {role}")
    for output in ("", "'T' depends on axioms: [unreviewed]", "'U' does not depend on any axioms"):
        try:
            instance.audit(output, ["T"])
        except Rejected:
            continue
        raise Rejected("accepted incomplete or unexpected axioms")


def outcome_controls(args, files, folder):
    """Check both return paths and the getter obstruction on the original inputs."""
    pins = decode(PAIRS.read_bytes())[UPSTREAM_VERSION]
    counter, _ = pair(fixture_root(UPSTREAM_VERSION), COUNTER, pins[COUNTER])
    inputs = folder / "getter"
    subprocess.run([args.oracle, "class-inputs", counter, "-o", inputs], check=True)
    subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--run",
                    "../tools/MeteredOutcomeControls.lean", files, inputs / "input.sierra.json"],
                   cwd=REPO / "checker", check=True)


def challenge():
    def call(name, data, budget, steps=4096):
        return dict(entry=name, caller="33", calldata=data, budget=str(budget), step_limit=steps)

    read = call("get_counter", [], 19480)
    schedules = [[call("constructor", ["11", "42"], budget), read] for budget in (35749, 35750)]
    schedules += [[call("increase_counter", ["1"], 49989), read, call("increase_counter", ["1"], 49990),
                   read, call("increase_counter", [str(2**128-1)], 49990), call("decrease_counter", ["1"], 129400)],
                  [call("get_counter", [], 9999)], [read, call("get_counter", [], 19480, 27)]]
    return [dict(address="77", counter="7", other="42", calls=calls) for calls in schedules]


def check_session(receipt, path):
    # Keep optional caller data out of the reproducible universal proof record.
    session = receipt.pop("session")
    same(session["requests"], challenge(), "scenario inputs")
    same(session["input_sha256"], sha256_file(path), "scenario digest")
    same(session["checked_by"], "MeteredHistory.run", "missing history check")
    failed, paid, changes, low, short = session["results"]
    for run in (failed, paid, changes):
        same(run["blocked"], None, "unexpected blocked run")
    for run, outcome, visible in ((failed, "panic", "7"), (paid, "success", "11")):
        create, read = run["receipts"]
        same([create["tentative"]["counter"], create["status"], read["words"], run["final"]["counter"]],
             ["11", outcome, [visible], visible], "constructor readback")
    same([[r["status"], r["steps"], r["after"]["counter"]] for r in changes["receipts"]],
         [["panic", 87, "7"], ["success", 28, "7"], ["success", 88, "8"],
          ["success", 28, "8"], ["panic", 60, "8"], ["panic", 63, "8"]], "late failures")
    for row in changes["receipts"]:
        if row["status"] == "panic":
            same(row["before"], row["after"], "panic changed the world")
    for run, count, reason in ((low, 0, "admission"), (short, 1, "step_limit")):
        same(run["blocked"], {"index": count, "reason": reason}, "wrong halt")
        same(len(run["receipts"]), count, "wrong checked prefix")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hc", "hs", "checker"):
        parser.add_argument(name, type=lambda p: Path(p).resolve(strict=True))
    parser.add_argument("--counter", action="store_true", help="require the counter class, typed histories and get_counter")
    parser.add_argument("--report", type=Path, help="retain the complete live hc report")
    parser.add_argument("--write", action="store_true", help="record this fresh gate after review")
    args = parser.parse_args()
    name = COUNTER if args.counter else MINIMAL
    record = REPO / "conformance" / ("contract-getter.json" if args.counter else "contract-minimal.json")
    cls, image = pair(fixture_root(UPSTREAM_VERSION), name, decode(PAIRS.read_bytes())[UPSTREAM_VERSION][name])
    env = {k: v for k, v in os.environ.items() if not k.startswith("HC_")}
    env.update(HC_CLASS_CHECK=str(Path(adapter.__file__).resolve()), HC_ORACLE=str(args.oracle),
               HC_CHECK=str(args.checker), HC_CHECK_JOBS=os.getenv("HC_CHECK_JOBS", "2"),
               HC_HS=str(args.hs), HC_CAIRO_VM_LEAN=os.environ["HC_CAIRO_VM_LEAN"])
    with tempfile.TemporaryDirectory(prefix="hc-metered-claim-") as directory:
        folder = Path(directory)
        files = folder / "proof"
        if args.counter:
            request = folder / "history.json"
            request.write_text(json.dumps(challenge()))
            env["HC_COUNTER_CASE"] = str(request)
        grants = "contract-class,contract-entry" if args.counter else "contract-class,contract-entry,typed-family"
        run = subprocess.run([args.hc, "certify", cls, "--casm", image, "--entry", TARGETS[name],
                              "--require", grants, "--timeout", "1200", "--json", "-o", files],
                             env=env, capture_output=True, timeout=1300)
        if args.report:
            with args.report.open("xb") as output:
                output.write(run.stdout)
        report = decode(run.stdout)
        reasons = [c["reason"] for u in report["units"] for c in u["checks"] if c["id"] == "contract-class"]
        require(run.returncode == 0, f"{name}: {report['reasons']}, {reasons}, {run.stderr[-300:]}")
        result = checked_record(name, report, files)
        if args.counter:
            check_session(result["receipt"], request)
        controls(args, files, folder)
        if name == MINIMAL:
            outcome_controls(args, files, folder)
        if args.write:
            record.write_text(json.dumps(result, sort_keys=True, indent=1) + "\n")
        else:
            same(decode(record.read_bytes()), result, "metered proof changed, review with --write")
        print(name, result["claims"], "and six input controls passed")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as exc:
        sys.exit(f"[METERED-CLASS] {exc}")
