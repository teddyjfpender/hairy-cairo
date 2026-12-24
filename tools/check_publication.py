"""Replay Quint publication sequences through hc, hc-check and the Lean source reader."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from _common import OTHER_VERSION  # noqa: E402

CORPUS = ROOT / "conformance/publication"
MODEL = CORPUS / "publication.qnt"
QUINT = "0.35.0"
SEED = 2
VERSIONS = {222: "2.22.0"}
# A release that no tool supports. The command line itself refuses to ask for it.
FOREIGN = {221: OTHER_VERSION}
BODIES = ["7_u8 == 7_u8", "8_u8 != 8_u8", "8_u8 == 8_u8", "9_u8 != 9_u8", "256_u8 == 0_u8"]
SOURCES = [f"fn main() -> bool {{ {body} }}\n" for body in BODIES]
RECEIPT = "source-receipt.json"
BASE = {RECEIPT, "program.sierra.json", "program.casm.json", "program.cert.json", "execution.json"}
LIR = {"program.lir.json", "program.lir-cert.json"}
CREATE = {"invalid", "withhold", "publish", "overwrite", "fillPartial"}
PROBES = {"partial", "fillPartial", "wrongBytes", "wrongValue", "wrongProfile",
          "wrongPipeline", "overwrite", "replay"}

# The test withholds a successful final checker verdict from the producer.
# Earlier stages and the final check all execute the real checker.
INTERRUPT = """#!/usr/bin/env python3
import os, subprocess, sys
checker = os.environ["TEST_CHECK"]
if sys.argv[1] != "source-check":
    os.execv(checker, [checker, *sys.argv[1:]])
if os.path.lexists(os.environ["TEST_DESTINATION"]):
    sys.exit("publication before source-check")
real = subprocess.run([checker, *sys.argv[1:]], stdout=subprocess.PIPE, check=True)
if os.path.lexists(os.environ["TEST_DESTINATION"]):
    sys.exit("publication before verdict delivery")
with open(os.environ["TEST_WITHHELD"], "xb") as output:
    output.write(real.stdout)
print("OBL-PUB-INTERRUPT", file=sys.stderr)
sys.exit(1)
"""


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def generate(quint, seed):
    def invoke(*args):
        return subprocess.check_output([quint, *args], text=True, timeout=90)
    check(invoke("--version").strip() == QUINT, "unexpected Quint version")
    invoke("typecheck", MODEL)
    traces = []
    with tempfile.TemporaryDirectory() as tmp:
        invoke("run", MODEL, "--backend", "typescript", f"--seed={seed}", "--invariant=safe",
               "--max-steps=12", "--max-samples=3", "--n-traces=3", "--verbosity=0",
               "--out-itf", Path(tmp) / "out{seq}.json")
        for index in range(3):
            raw = (Path(tmp) / f"out{index}.json").read_text()
            obj = json.loads(raw, object_hook=lambda d: int(d["#bigint"]) if set(d) == {"#bigint"} else d)
            states = obj["states"]
            check(obj["#meta"]["status"] == "ok" and len(states) == 13, "incomplete Quint trace")
            check(all(s["selected"] == states[0]["selected"] for s in states), "requested input changed")
            traces.append([s["obs"] for s in states])
    return dict(format="hc-publication/v1", model_sha256=sha(MODEL), quint=QUINT, seed=seed, traces=traces)


def coverage(data):
    check(data["format"] == "hc-publication/v1" and data["model_sha256"] == sha(MODEL)
          and data["quint"] == QUINT and data["seed"] == SEED, "stale publication model")
    requests = [steps[0]["request"] for steps in data["traces"]]
    check(len(requests) == 3 and {(r["profile"], r["native"]) for r in requests}
          == {(222, True), (222, False)}, "missing producer or profile")
    check({r["source"] for r in requests} == {0, 1}, "missing true or false result")
    check({steps[1]["actionName"] for steps in data["traces"]} == {"invalid", "withhold"},
          "missing alternate refusal order")
    for steps in data["traces"]:
        names = [step["actionName"] for step in steps]
        check(len(steps) == 13 and names[0] == "candidate" and names[3] == "publish"
              and set(names[1:3]) == {"invalid", "withhold"} and set(names[4:-1]) == PROBES
              and names[-1] == "final", "missing publication transition")
        check(all((step["request"]["profile"] in FOREIGN) == (step["actionName"] == "wrongProfile")
                  for step in steps), "foreign release outside its probe")


def snapshot(folder):
    """Detect writes, removals, replacements or additions in previously published evidence."""
    result = {}
    for path in (folder, *folder.rglob("*")):
        check(not path.is_symlink() and (path.is_dir() or path.is_file()), f"irregular entry {path}")
        info = path.stat()
        result[str(path.relative_to(folder))] = (info.st_dev, info.st_ino, info.st_mode, info.st_mtime_ns,
                                                sha(path) if path.is_file() else None)
    return result


def inspect(path, selected, source):
    expected = BASE | (LIR if selected["native"] else set())
    check({p.name for p in path.iterdir()} == expected, "incomplete publication or unexpected file")
    doc = json.loads((path / RECEIPT).read_bytes())
    check(doc["format"] == "hc-check/source-closed/v1" and doc["production"] is False
          and doc["scope"] == "closed-comparisons", "scope promotion")
    check(doc["upstream"] == "cairo-lang-" + VERSIONS[selected["profile"]]
          and doc["source_sha256"] == sha(source), "receipt bound to a different request")
    backend = doc["backend"]
    check(backend["mode"] == "unmetered" and backend["scope"] == "complete"
          and backend["kernel"] is True and backend["proof_scopes"] == {}, "unexpected backend scope")
    check(doc["execution_sha256"] == sha(path / "execution.json"), "wrong execution")
    for name, field in (("sierra", "sierra"), ("casm", "casm"), ("cert", "certificate")):
        check(backend[f"{field}_sha256"] == sha(path / f"program.{name}.json"), "wrong backend evidence")
    if selected["native"]:
        check(doc["lir_sha256"] == sha(path / "program.lir.json")
              and doc["lir_certificate_sha256"] == sha(path / "program.lir-cert.json"), "wrong LIR evidence")
    return doc["result"]


def history(args, steps, directory, archives):
    directory.mkdir()
    pub, tmp = directory / "outputs", directory / "scratch"
    pub.mkdir()
    tmp.mkdir()
    dest, partial = pub / "bundle", pub / "partial"
    shim, marker = directory / "withhold-verdict", directory / "withheld.json"
    shim.write_text(INTERRUPT)
    shim.chmod(0o700)
    origin = steps[0]["request"]
    original = directory / "candidate.cairo"
    original.write_text(SOURCES[origin["source"]])
    references = [directory / f"independent-{i}.cairo" for i in range(len(SOURCES))]
    for path, text in zip(references, SOURCES, strict=True):
        path.write_text(text)
    frozen = {p: sha(p) for p in [original, *references]}
    observations = []
    for index, step in enumerate(steps):
        action = step["actionName"]
        selected = step["request"]
        source = references[selected["source"]]
        profile = (VERSIONS | FOREIGN)[selected["profile"]]
        pipeline = "native" if selected["native"] else "upstream"
        label = f"trace {directory.name} step {index} {action}"
        ok = False
        if action != "candidate":
            target = partial if action in ("partial", "fillPartial") else dest
            env = dict(os.environ, HC_CHECK=str(args.checker), HC_HS=str(args.hs), HC_ORACLE=str(args.oracle),
                       TMPDIR=str(tmp))
            if action in CREATE:
                if action in ("withhold", "publish"):
                    source = original
                cmd = ["compile-closed", source, "-o", target]
                if action == "withhold":
                    env.update(HC_CHECK=str(shim), TEST_CHECK=str(args.checker),
                               TEST_WITHHELD=str(marker), TEST_DESTINATION=str(target))
            else:
                # Verification must work without contacting either producer.
                env.update(HC_HS=str(directory / "absent-hs"), HC_ORACLE=str(directory / "absent-oracle"))
                cmd = ["verify-closed", target, "--against", source]
            proc = subprocess.run([args.hc, *cmd, "--target-cairo", profile, "--pipeline", pipeline],
                                  capture_output=True, text=True, env=env, cwd=ROOT, timeout=90)
            ok = proc.returncode == 0
            # Arguments with an unsupported release never reach a command.
            refused = 2 if action == "wrongProfile" else 1
            check(proc.returncode == (0 if step["ok"] else refused), f"{label} unexpected verdict {proc.stderr}")
            if ok:
                check("production withheld" in proc.stderr, f"{label} missing scope")
            else:
                reason = {
                    "invalid": "OBL-SRC-FRAGMENT", "withhold": "OBL-PUB-INTERRUPT",
                    "overwrite": "destination already exists", "fillPartial": "destination already exists",
                    "partial": "missing closed execution", "wrongBytes": "missing or different source-receipt",
                    "wrongValue": "OBL-SRC-VALUE", "wrongProfile": f"invalid value '{profile}'",
                    "wrongPipeline": ("missing or different source-receipt" if origin["native"]
                                      else "missing program.lir.json"),
                }[action]
                check(reason in proc.stderr, f"{label} incorrect rejection {proc.stderr}")
            if action == "withhold":
                held = json.loads(marker.read_bytes())
                check(held["source_sha256"] == sha(original) and held["production"] is False,
                      f"{label} failed before the final verdict")
            if action == "publish":
                # A second, deliberately incomplete candidate can never acquire
                # the first one's receipt by being replayed or recompiled in place.
                partial.mkdir()
                for item in dest.iterdir():
                    if item.name not in (RECEIPT, "execution.json"):
                        shutil.copyfile(item, partial / item.name)
                archives.update({dest: snapshot(dest), partial: snapshot(partial)})
        exists = dest.is_dir()
        check(exists == (step["state"] == "published"), f"{label} publication mismatch")
        check(set(pub.iterdir()) == ({dest, partial} if exists else set()), f"{label} leaked work")
        check(not list(tmp.glob(".hc-build-*")), f"{label} left replay scratch")
        check(all(sha(path) == expected for path, expected in frozen.items()), f"{label} changed source")
        for folder, expected in archives.items():
            check(snapshot(folder) == expected, f"{label} mutated evidence in {folder}")
        values = inspect(dest, origin, original) if exists else []
        observations.append(dict(expected=step, sourceText=source.read_text(), accepted=ok,
                                 published=exists, result=values))
    return observations


def run(args, data):
    with tempfile.TemporaryDirectory() as folder:
        base = Path(folder)
        archives = {}
        traces = [history(args, steps, base / str(i), archives) for i, steps in enumerate(data["traces"])]
        path = base / "observed.json"
        path.write_text(json.dumps(traces))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                        ROOT / "tools/check_publication.lean", path], cwd=ROOT / "spec", check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hc", type=Path, default=ROOT / "rs/target/release/hc")
    p.add_argument("--checker", type=Path, default=os.getenv("HC_CHECK", str(ROOT / "checker/.lake/build/bin/hc-check")))
    p.add_argument("--hs", type=Path, default=os.getenv("HC_HS"))
    p.add_argument("--oracle", type=Path, default=os.getenv("HC_ORACLE", str(ROOT / "rs/target/release/hc-oracle")))
    p.add_argument("--quint", type=Path, help="regenerate and compare pinned publication traces")
    p.add_argument("--extra-seed", type=int, help="exercise an additional generated batch")
    args = p.parse_args()
    if args.extra_seed is not None and not args.quint:
        p.error("--extra-seed requires --quint")
    if args.hs is None:
        args.hs = Path(subprocess.check_output(["cabal", "list-bin", "--offline", "hc-hs"],
                                               cwd=ROOT / "hs", text=True).strip())
    for key in ("hc", "checker", "hs", "oracle"):
        setattr(args, key, getattr(args, key).resolve(strict=True))
    recorded = CORPUS / "traces.json"
    check(sha(recorded) == "ed4492e0c17f1db84c28ee9bb52270c650f8b504572ad12430c1b9070a4152fe",
          "publication traces changed")
    data = json.loads(recorded.read_bytes())
    coverage(data)
    if args.quint:
        check(generate(args.quint, SEED) == data, "Quint trace drift")
    run(args, data)
    if args.extra_seed is not None:
        run(args, generate(args.quint, args.extra_seed))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, IndexError, subprocess.SubprocessError) as error:
        sys.exit(f"[OBL-PUB-V1] {error}")
