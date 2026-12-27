"""Optional public scenarios for the independently checked counter class.

The request is data. The adapter builds its only Lean consumer from the
reviewed imports and a fixed entry point after checking the complete class.
"""
from pathlib import Path
import subprocess

from check_class_binding import canonical, decode, digest, require, same

BOUND = 2**251
COUNT = 2**128
GAS = 2**64
METHODS = {"constructor": (COUNT, BOUND), "get_counter": (),
           "increase_counter": (COUNT,), "decrease_counter": (COUNT,)}
DRIVER = b"""import CheckedClass
def main (args : List String) : IO Unit :=
  MeteredCounter.Session.evalFile CheckedClass.compiled CheckedClass.table args
"""


def decimal(x, bound):
    require(type(x) is str and x.isascii() and x.isdecimal() and len(x) <= 76
            and str(int(x)) == x and int(x) < bound, "invalid counter word")


def scenarios(raw):
    require(0 < len(raw) <= 65536, "counter requests must fit 64 KiB")
    jobs = decode(raw)
    require(type(jobs) is list and 1 <= len(jobs) <= 8, "expected 1 to 8 independent scenarios")
    for job in jobs:
        require(type(job) is dict and set(job) == {"address", "counter", "other", "calls"},
                "unexpected counter scenario fields")
        decimal(job["counter"], COUNT)
        decimal(job["address"], BOUND)
        decimal(job["other"], BOUND)
        actions = job["calls"]
        require(type(actions) is list and 1 <= len(actions) <= 32, "expected 1 to 32 calls")
        for action in actions:
            require(type(action) is dict and set(action) ==
                    {"entry", "caller", "calldata", "budget", "step_limit"}, "wrong counter input fields")
            name = action["entry"]
            require(type(name) is str and name in METHODS, "unsupported counter method")
            decimal(action["caller"], BOUND)
            decimal(action["budget"], GAS)
            require(type(action["step_limit"]) is int and 0 <= action["step_limit"] < GAS, "bad step limit")
            data = action["calldata"]
            require(type(data) is list and len(data) == len(METHODS[name]), "wrong counter arity")
            for value, bound in zip(data, METHODS[name], strict=True):
                decimal(value, bound)
    require(sum(len(job["calls"]) for job in jobs) <= 32, "at most 32 calls across all scenarios")
    return jobs


def read(path):
    f = Path(path)
    require(f.is_file() and f.stat().st_size <= 65536, "invalid counter input file")
    raw = f.read_bytes()
    return raw, scenarios(raw)


def evaluate(lean, env, work, path, inputs):
    raw, jobs = inputs
    code = work / "CounterSession.lean"
    data = work / "requests.json"
    code.write_bytes(DRIVER)
    data.write_bytes(canonical(jobs))
    result = subprocess.run([lean, "-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false",
                             "--run", code.name, data.name], env=env, cwd=work, capture_output=True, timeout=240)
    require(result.returncode == 0 and not result.stderr,
            "counter session failed: " + (result.stderr + result.stdout)[:512].decode(errors="replace"))
    rows = decode(result.stdout)
    require(type(rows) is list and len(rows) == len(jobs), "missing counter scenario")
    same([code.read_bytes() == DRIVER, data.read_bytes() == canonical(jobs), Path(path).read_bytes() == raw],
         [True, True, True], "counter scenario changed during check")
    return {"format": "hc-counter-session/v1", "input_sha256": digest(raw), "driver_sha256": digest(DRIVER),
            "model": "CheckedClass.history", "checked_by": "MeteredHistory.run",
            "registry": "empty", "requests": jobs, "results": rows}
