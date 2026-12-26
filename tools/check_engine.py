"""Test the search of `hc optimize`: a wrong rule, a checker that refuses, broken tools and bad bundles.

Nothing that a rule proposes may reach the output unless the checker accepts it, and the original
program has to remain when nothing is accepted.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from inspect import getsource
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FLAGS = ["--no-gas", "--sierra"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*cmd, env=None, status=0):
    p = subprocess.run(list(map(str, cmd)), capture_output=True, text=True, timeout=300, env=env)
    require(p.returncode == status, f"{cmd}: expected {status}, got {p.returncode}: {p.stderr[:800]}")
    return p


def read(path):
    return json.loads(Path(path).read_bytes())


def wrong(document, name):
    """Add one to the first immediate operand in the named function."""
    start = next(f["entry"] for f in document["functions"] if f["name"] == name)
    for ins in document["instructions"]:
        rhs = ins["body"].get("AssertEq", {}).get("b", {}) if ins["pc"] >= start else {}
        rhs = rhs.get("BinOp", {}).get("b", {}) if "BinOp" in rhs else rhs
        if "Immediate" in rhs:
            rhs["Immediate"] = hex(int(rhs["Immediate"], 16) + 1)
            return
    raise ValueError("no immediate to change")


def proxy(path, body):
    path.write_text(f"#!{sys.executable} -I\nimport json, subprocess, sys\n{body}")
    path.chmod(0o700)
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("hc", "oracle", "runner", "check", "opt"):
        parser.add_argument(name, type=lambda p: Path(p).resolve(strict=True))
    args = parser.parse_args()
    env = dict(os.environ, HC_CHECK=str(args.check), HC_OPT=str(args.opt), O2_RUN=str(args.runner))
    count = 0
    with tempfile.TemporaryDirectory(prefix="hc-engine-") as tmp:
        work = Path(tmp)
        source = work / "program.sierra.json"
        run(args.oracle, "compile", ROOT / "bench/o1/workloads/felt_loop.cairo", "--no-gas", "-o", source)

        def build(name, *flags, status=0, **tools):
            out = work / name
            p = run(args.hc, "optimize", "--json", source, "-o", out, *FLAGS, *flags, status=status, env=env | tools)
            require(status == 0 or not out.exists(), f"{name}: a failed run wrote output")
            return p, out

        # The normal result, twice. The engine has no clock, so both agree byte for byte.
        first, good = build("good", "--require-rewrite")
        _, again = build("again", "--require-rewrite")
        files = {p.name: p.read_bytes() for p in good.iterdir()}
        require(files == {p.name: p.read_bytes() for p in again.iterdir()}, "two runs differ")
        names = json.loads(first.stdout)["rewrites"]
        require(names == ["loop", "o2", "power"], f"unexpected rules {names}")
        cert = read(good / "optimization.cert.json")
        require([s["rule"] for s in cert["steps"]] == names, "the certificate has other steps")
        checked = [args.check, "optimization", good / "optimization.cert.json"]
        require("accepted: optimization, 3 steps" in run(*checked).stdout, "no verdict")

        require(json.loads(first.stdout)["lowering"] == {"base": "complete", "o1": "complete"}, "no proof scopes")

        # One loop that spoils its callers does not cost the other two.
        nested = work / "nested.sierra.json"
        run(args.oracle, "compile", ROOT / "build/targets/2.22.0/corpus/nested_arrays/program.cairo",
            "--no-gas", "-o", nested)
        p = run(args.hc, "optimize", "--json", nested, "-o", work / "nested", *FLAGS, "--rules", "loop", env=env)
        require(json.loads(p.stdout)["rewrites"] == ["loop"] and p.stderr.count("loop: refused") == 1,
                f"lost the loops next to a refused one: {p.stderr}")

        # Each rule alone keeps the program if its output is wrong, whatever else it says.
        for rule in ("o2", "power"):
            ahead = names[:names.index(rule)]
            _, base = build(f"base-{rule}", "--rules", ",".join(ahead))
            require(rule in names, rule)
            main_name = next(f["name"] for f in read(base / "output.ir.json")["functions"]
                             if f["name"].endswith("::main"))
            log = work / f"{rule}.log"
            bad = proxy(work / f"{rule}.tool", f"""
p = subprocess.run([{str(args.opt)!r}, *sys.argv[1:]], capture_output=True)
if p.returncode or sys.argv[1:3] != ["make", {rule!r}]:
    sys.stdout.buffer.write(p.stdout); sys.stderr.buffer.write(p.stderr); sys.exit(p.returncode)
{getsource(wrong)}
made = json.loads(p.stdout)
wrong(made["program"], {main_name!r})
open({str(log)!r}, "a").write("changed\\n")
print(json.dumps(made))
""")
            p, out = build(f"wrong-{rule}", "--rules", ",".join([*ahead, rule]), HC_OPT=str(bad))
            require(log.read_text().count("changed") >= 1, f"{rule}: nothing was changed")
            require(json.loads(p.stdout)["rewrites"] == ahead and f"{rule}: refused" in p.stderr,
                    f"{rule}: kept a wrong rewrite")
            require(read(out / "output.ir.json") == read(base / "output.ir.json"), f"{rule}: not the original")
            count += log.read_text().count("changed")

        # A checker that refuses one kind of step leaves the program before it.
        for kind, rest in (("casm-o2", ["loop"]), ("casm-power", ["loop", "o2"]), ("o1-loop", None)):
            log = work / f"{kind}.log"
            deny = work / f"{kind}.tool"
            deny.write_text(f"""#!/bin/sh
if [ "$1" = {kind} ]; then
  echo called >> {shlex.quote(str(log))}
  for last; do :; done
  [ {kind} = casm-power ] && last=$5
  echo "$last: rejected: test" >&2
  exit 1
fi
exec {shlex.quote(str(args.check))} "$@"
""")
            deny.chmod(0o700)
            p, out = build(f"deny-{kind}", HC_CHECK=str(deny))
            left = json.loads(p.stdout)["rewrites"]
            require(kind == "o1-loop" and "loop" not in left or left == rest, f"{kind}: kept {left}")
            require("accepted: optimization" in run(args.check, "optimization", out / "optimization.cert.json").stdout,
                    "the shorter certificate fails")
            count += log.read_text().count("called")

        # Broken tools are errors, not refusals. They write nothing.
        silent = work / "silent"
        silent.write_text("#!/bin/sh\nexit 1\n")
        silent.chmod(0o700)
        for tool in ("true", silent, "/unavailable"):
            build("broken", "--rules", "o2", status=2, HC_CHECK=str(tool))
            build("broken", "--rules", "o2", status=2, HC_OPT=str(tool))
            count += 2
        build("unknown", "--rules", "o3", status=2)
        build("mixed", "--rules", "none,o2", status=2)
        build("nothing", "--rules", "none", "--require-rewrite", status=1)
        count += 3

        # Prices of off-chain code come from the official VM. On an empty loop the squaring loses.
        _, short = build("short", "--sample", "0")
        _, long = build("long", "--sample", "1000", "--sample", "0")
        require("power" not in read(short / "manifest.json")["rewrites"], "kept a slower version")
        require("power" in read(long / "manifest.json")["rewrites"], "lost the faster version")

        # Replay needs no rule, and refuses changed bundles even with new digests.
        offline = dict(env, HC_OPT="/unavailable", HC_ORACLE="/unavailable", HC_HS="/unavailable")
        verify = [args.hc, "verify", "--json", good, "--against", source, *FLAGS]
        run(*verify, env=offline)
        run(*verify, "--rules", "loop,o2", env=offline, status=1)

        # Text for a reader, JSON for a program, and the same answer in both. A bundle has no report.
        report = work / "report.json"
        shown = run(*(x for x in verify if x != "--json"), "--report", report, env=offline).stdout
        require("passes, optimized" in shown and "  proved " in shown and "loop (checked by o1-loop)" in shown, shown)
        made = json.loads(run(*verify, env=offline).stdout)
        require(made == read(report) and (made["result"], made["exit_code"]) == ("optimized", 0), "two reports")
        for file in (good / "report.json", work / "other/../good/report.json"):
            (work / "other").mkdir(exist_ok=True)
            run(*verify, "--report", file, env=offline, status=2)
            require(not (good / "report.json").exists(), "a report in the bundle")
        for more, tools, status, result, code in (
                (["--rules", "loop"], offline, 1, "refused", "refused"),
                (["--rules", "o3"], offline, 2, "error", None),
                ([], offline | {"HC_CHECK": "/unavailable"}, 2, "error", "missing-program")):
            answer = json.loads(run(*verify, *more, "--report", report, env=tools, status=status).stdout)
            require(answer == read(report), f"{more}: the file has not the error: {read(report)}")
            require((answer["format"], answer["command"], answer["result"], answer["exit_code"])
                    == ("hc-error/v1", "verify", result, status), f"{more}: {answer}")
            require(answer["reason"] and code in (None, answer["code"]), f"{more}: {answer}")

        # A source that the front end refuses or does not support is no verdict about the bundle.
        # The file has to exist, because hc looks for a wrong path before it starts the front end.
        (work / "program.cairo").write_text("fn main() {}\n")
        for code, status, result in ((1, 2, "error"), (3, 3, "unknown")):
            front = proxy(work / f"front{code}", f"sys.exit({code})\n")
            told = [args.hc, "verify", "--json", good, "--against", work / "program.cairo", "--no-gas"]
            answer = json.loads(run(*told, env=offline | {"HC_HS": str(front)}, status=status).stdout)
            require((answer["result"], answer["exit_code"]) == (result, status), str(answer))
            require("opening " not in answer["reason"], f"the front end did not run: {answer}")
            count += 1

        # A file that the manifest does not list, and a bundle that is not there.
        (good / "notes.txt").write_text("x")
        answer = json.loads(run(*verify, env=offline, status=1).stdout)
        (good / "notes.txt").unlink()
        require(answer["code"] == "refused" and "notes.txt" in answer["reason"], str(answer))
        absent = [args.hc, "verify", "--json", work / "absent", "--against", source, *FLAGS]
        answer = json.loads(run(*absent, env=offline, status=2).stdout)
        require(str(work / "absent") in answer["reason"], str(answer))

        def reject(name, edit, *, status=1):
            nonlocal count
            doc = json.loads(files[name])
            edit(doc)
            data = (json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n").encode()
            require(data != files[name], f"unchanged {name}")
            manifest = json.loads(files["manifest.json"])
            manifest["sha256"][name] = sha256(data).hexdigest()
            (good / name).write_bytes(data)
            (good / "manifest.json").write_text(json.dumps(manifest, sort_keys=True, separators=(",", ":")) + "\n")
            run(*verify, env=offline, status=1)
            if status:
                reason = run(*checked, status=status).stderr
                require(("rejected: " if status == 1 else "unexpected path") in reason, f"no reason: {reason}")
            for f in (name, "manifest.json"):
                (good / f).write_bytes(files[f])
            count += 1

        proof = "optimization.cert.json"
        reject(proof, lambda d: d["steps"].pop())
        reject(proof, lambda d: d["steps"].pop(1))
        reject(proof, lambda d: d["steps"].reverse())
        reject(proof, lambda d: d["steps"][1].update(checker="casm-unroll"))
        reject(proof, lambda d: d["steps"][1].update(checker="comparison"))
        reject(proof, lambda d: d["steps"][1].update(checker="sierra-traces"))
        reject(proof, lambda d: d["steps"][0].pop("sierra"))
        reject(proof, lambda d: d["steps"][1].update(sierra=d["steps"][0]["sierra"]))
        reject(proof, lambda d: d["steps"][1].update(old=d["source"]["program"]))
        reject(proof, lambda d: d["steps"][1]["witness"].update(d["steps"][2]["witness"]))
        reject(proof, lambda d: d.update(result=d["steps"][1]["new"]))
        reject(proof, lambda d: d.update(group="contract"))
        reject(proof, lambda d: d.update(group="metered"))
        reject(proof, lambda d: d.update(format="hc-cert/optimization/v0"))
        reject(proof, lambda d: d.update(extra=True))
        reject(proof, lambda d: d["result"].update(file="../good/output.ir.json"), status=2)
        reject("o2.ir.json", lambda d: d["instructions"][0].update(inc_ap=not d["instructions"][0]["inc_ap"]))
        reject("o2.cert.json", lambda d: d.update(loops=[]))
        reject("output.ir.json", lambda d: d["instructions"].pop(), status=0)
        run(*verify, env=offline)
    print(f"engine: equal results twice, {count} wrong rewrites, refusals, broken tools and changed bundles handled")


if __name__ == "__main__":
    main()
