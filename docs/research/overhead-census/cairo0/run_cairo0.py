"""Compile and run every Cairo 0 counterpart here; print resources as JSON.

Usage: <venv>/bin/python -I run_cairo0.py <dir-with-.cairo> <out.json>
Uses cairo-lang's own compile + run path (cairo-compile / cairo-run, layout starknet_with_keccak)
and reads n_steps / n_memory_holes / builtin instances from the Cairo PIE it writes.
"""
import json, subprocess, sys, zipfile, pathlib, tempfile, os

src = pathlib.Path(sys.argv[1]); out = pathlib.Path(sys.argv[2])
binp = pathlib.Path(sys.executable).parent
results = {}
for f in sorted(src.glob("*.cairo")):
    with tempfile.TemporaryDirectory() as tmp:
        prog = os.path.join(tmp, "p.json"); pie = os.path.join(tmp, "p.zip")
        subprocess.run([str(binp / "cairo-compile"), str(f), "--output", prog], check=True)
        subprocess.run([str(binp / "cairo-run"), "--program", prog, "--layout", "starknet_with_keccak",
                        "--cairo_pie_output", pie], check=True)
        with zipfile.ZipFile(pie) as z:
            res = json.loads(z.read("execution_resources.json"))
    results[f.stem] = {"steps": res["n_steps"], "memory_holes": res["n_memory_holes"],
                       "builtins": {k: v for k, v in res["builtin_instance_counter"].items() if v}}
    print(f.stem, results[f.stem], flush=True)
from importlib.metadata import version
out.write_text(json.dumps({"producer": f"cairo-lang (python) {version('cairo-lang')}",
                           "layout": "starknet_with_keccak", "programs": results}, indent=2) + "\n")
