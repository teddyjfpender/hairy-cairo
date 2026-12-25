"""Rolling circular cross-correlation on recorded Ekubo steps and gas."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from check_cyclic import ROOT, HC, call, source, expected, digest  # noqa: E402


def benchmark(tmp, n, batches):
    src = tmp / "program.cairo"
    src.write_text(source(n, "correlation"))
    calls = json.loads((ROOT/"bench/contracts/ekubo-repriced.json").read_bytes())["contracts"]["ekubo"]["calls"]
    rows = []
    for start in range(len(calls)-n+1):
        chunk = calls[start:start+n]
        x, y = ([c[k][0] for c in chunk] for k in ("steps", "gas_consumed"))
        rows.append(" ".join(map(str, x+y+expected(x, y, "correlation"))))
    result = dict(n=n, windows=len(rows), target="2.22.0", source=digest(src), batches=batches)
    order = ("before", "after", "after", "before") * 2
    flags = ["--target-cairo", result["target"], "--no-gas"]
    for index, name in enumerate(order):
        bundle = tmp/f"{name}-{index}"
        env = os.environ.copy()
        if name == "before":
            env.update(HC_CHECK=env["BEFORE_CHECK"], HC_OPT=env["BEFORE_OPT"])
        driver = env["BEFORE_HC"] if name == "before" else HC
        started = perf_counter()
        built, compile_ms = call(driver, "optimize", "--json", src, "-o", bundle, *flags, env=env)
        replay, verify_ms = call(driver, "verify", "--json", bundle, "--against", src, *flags,
                                 env=dict(env, HC_OPT="/disabled/on-replay"))
        if json.loads(replay) != json.loads(built):
            raise RuntimeError("replay mismatch")
        artifact = bundle/"output.casm.json"
        bytecode = json.loads(artifact.read_bytes())["bytecode"]
        steps = len(json.loads((bundle/"output.ir.json").read_bytes())["instructions"])
        body = "\n".join([" ".join(bytecode), *rows, ""])
        subprocess.check_output([sys.argv[1]], input=f"{steps} {n} 1\n"+body, text=True, timeout=180)
        cold = round((perf_counter()-started)*1000, 3)
        row = result.setdefault(name, dict(output=digest(artifact), steps=steps, words=len(bytecode),
                                           compile_ms=[], verify_ms=[], cold_ms=[], vm_ms=[]))
        if digest(artifact) != row["output"]:
            raise RuntimeError("non-deterministic output")
        row["compile_ms"].append(compile_ms)
        row["verify_ms"].append(verify_ms)
        row["cold_ms"].append(cold)
        ms = float(subprocess.check_output([sys.argv[1]], input=f"{steps} {n} {batches}\n"+body,
                                           text=True, timeout=180))
        row["vm_ms"].append(round(ms, 3))
    if result["before"]["steps"] <= result["after"]["steps"]:
        raise RuntimeError("expected automatic speedup")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as root:
        benchmark(Path(root), 32, int(os.environ.get("BATCHES", 64)))
