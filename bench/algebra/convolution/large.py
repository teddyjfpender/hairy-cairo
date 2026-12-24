"""Extra size-boundary tests. Unlike check_cyclic.py these exercise the pass in isolation."""
import json
from pathlib import Path
from random import Random
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from check_cyclic import CHECK, HC, HS, P, POWER, RUNNER, call, digest, expected  # noqa: E402


def program(n):
    params = ", ".join(f"x{i}: felt252" for i in range(2*n))
    ret = ", ".join(["felt252"]*(n+2))
    lines = [f"fn main({params}) -> ({ret}) {{", "    let anchor = x0 + x1;"]
    for k in range(n):
        terms = [f"x{i} * x{n+(k-i)%n}" for i in range(n)]
        lines.append(f"    let z{k} = " + " + ".join(terms) + ";")
    values = ["anchor", *(f"z{i}" for i in range(n)), f"z0 + anchor + z{n-1}"]
    return "\n".join(lines + ["    ("+", ".join(values)+")", "}", ""])


def run(tmp, n):
    src = tmp/f"c{n}.cairo"
    src.write_text(program(n))
    s, ir, out, proof = [tmp/file for file in ("input.sierra.json", "ir", "new", "proof")]
    target = ["--target-cairo", "2.22.0"]
    call(HS, "compile-cairo", src, "-o", s, "--frontend", "native", "--no-gas", *target)
    call(HC, "compile", s, "-o", tmp/"base", "--o2-ir", ir, "--no-gas", *target)
    call(POWER, s, ir, "-o", out, "--cert", proof, "--checker", CHECK, *target)
    witness = json.loads(proof.read_bytes())["witness"]["loops"][0]
    if witness["algorithm"] != "ntt":
        raise RuntimeError("missing transform")
    rng = Random(n)
    x, y = [[rng.randrange(P) for _ in range(n)] for _ in range(2)]
    z = expected(x, y, "cyclic")[1:-1]
    a = x[0]+x[1]
    oracle = [a % P] + z + [(z[0]+z[-1]+a) % P]
    args = [s for v in x+y for s in ("--arg", str(v))]
    report = dict(n=n, source=digest(src), results=len(oracle))
    for name, file in (("base", ir), ("selected", out)):
        raw, _ = call(RUNNER, "run", s, "--casm", file, *args)
        data = json.loads(raw)
        if data["status"] != "success" or list(map(int, data["values"])) != oracle:
            raise RuntimeError("incorrect return")
        report[name] = {k: data[k] for k in ("steps", "bytecode_len", "memory_holes", "builtins")}
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    for size in (64, 128):
        with TemporaryDirectory() as root:
            run(Path(root), size)
