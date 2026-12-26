"""Check `hc bound`: no run of an entry point may use more gas than its limit.

Usage: python3 -I tools/test_bound.py HC_ORACLE HC HC_CHECK [--only GROUP,...] [--list] [--calls COUNT] [CLASS ...]

tools/gen_bound_fixture.py wrote the classes and the gas that Starknet Foundry reports. The same
classes run here with random input on the official Cairo runner, which has its own prices
(conformance/bound/runner-prices.json). With CLASS files, only those get random input.

A run says how often each loop repeated, so a limit with parameters is tested too.

HC_CHECK_JOBS programs run at the same time (2 if it is not set). `--only` is for work on one part. The gate runs all.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import itertools
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import ERROR, FINDING, FINE, REPO, UNKNOWN, envelope  # noqa: E402
from _groups import Pool, Selection  # noqa: E402
from test_gas import unpack  # noqa: E402

BASE = REPO / "conformance/bound"
PRIME = 2**251 + 17 * 2**192 + 1
RUNNER = str(BASE / "runner-prices.json")
FOUNDRY = "0.14.3"  # The prices of Starknet Foundry 0.62.1.
LIMITS = "target/dev/limits_integrationtest_Limits.test.contract_class.json"
COUNTS = "target/dev/limits_integrationtest_Counts.test.contract_class.json"

# Repetitions of the loops in the calls of conformance/bound/tests/calls.cairo, by a part of the
# parameter name. The gas of called contracts comes from the same report.
OPEN = {
    "fixed_branch_high": {"serialize_array_helper": 1, "to_byte_array": 6},
    "open_count_12": {"loop@src": 12}, "open_nested_9": {"loop@src": 9},
    "open_words_11": {"deserialize": 11, "poseidon": 6},
    "open_event_5": {"event-data": 6, "array_helper": 5},
    "open_keccak_17": {"keccak": 1, "deserialize": 17}, "open_power_15": {"loop@src": 15},
    "open_text_70": {"deserialize": 2, "read_byte_array": 2, "write_byte_array": 2},
    "open_calls_3": {"loop@src": 3}, "open_dict_8": {"loop@src": 8, "deserialize": 8},
}
# The looseness of the computed limit for calls on the dearest path.
CLOSE = ("fixed_events", "fixed_while", "fixed_keccak", "fixed_range", "fixed_event",
         "fixed_message", "fixed_break_late", "fixed_sha", "fixed_span", "fixed_choice_high",
         "fixed_curve")

# Entry points without a loop and without a system call that has another price for other arguments. The
# theorem covers the program, and the rest are constants of the Starknet version.
SURE = {"fixed_read", "fixed_curve", "fixed_pair", "constructor"}
# A message to L1 has a price for each felt from Starknet 0.14.4 on.
SURE_BEFORE = SURE | {"fixed_message"}

# Why `hc-check gas-limit` refuses a forged proposal.
TOO_LOW = "OBL-GAS-LIMIT: statement "
REASONS = {
    "a repetition with two prices": "OBL-GAS-LIMIT: a statement is counted twice",
    "a system call with two prices": "OBL-GAS-LIMIT: a system call has two prices",
    "six builtins": "OBL-GAS-LIMIT: expected seven builtin prices",
    "another program": "OBL-GAS-LIMIT: the limits belong to another program",
    "other costs": "OBL-GAS-LIMIT: the limits belong to another program",
    "another format": "OBL-GAS-LIMIT: unsupported format",
    "an unknown field": "unexpected or missing gas limit field",
}


def require(condition: bool, message: str) -> None:
    if not condition:
        sys.exit(f"test_bound: {message}")


class Values:
    """Random calldata for a type of the interface, with many values at the ends of a range."""

    def __init__(self, abi: list, seed: str) -> None:
        self.random, self.types, self.inputs = random.Random(seed), {}, {}
        self.visit(abi)

    def visit(self, items: list) -> None:
        for item in items:
            if item["type"] in ("struct", "enum"):
                self.types[item["name"]] = item
            elif item["type"] in ("function", "constructor", "l1_handler"):
                self.inputs[item["name"]] = [each["type"] for each in item["inputs"]]
            self.visit(item.get("items", []))

    def number(self, bits: int) -> int:
        top, pick = 2**bits - 1, self.random
        return min(top, pick.choice([0, 1, 2, 3, 5, 10, 31, 32, 100, top, top - 1, top // 2,
                                     pick.randrange(top + 1), 1 << pick.randrange(bits),
                                     10 ** pick.randrange(30)]))

    @staticmethod
    def arguments(text: str) -> list[str]:
        out, depth = [""], 0
        for char in text:
            depth += (char in "<(") - (char in ">)")
            if char == "," and depth == 0:
                out.append("")
            else:
                out[-1] += char
        return [part.strip() for part in out if part.strip()]

    def value(self, name: str, depth: int = 0) -> list[int]:
        pick, name = self.random, name.strip().lstrip("@")
        if name.startswith("("):
            return [cell for part in self.arguments(name[1:-1]) for cell in self.value(part, depth)]
        short = name.split("<")[0].rstrip(":").split("::")[-1]
        inner = self.arguments(name[name.index("<") + 1:-1]) if "<" in name else []
        if short in ("Array", "Span"):
            count = pick.choice([0, 1, 1, 2, 3, 17, 34] if depth == 0 else [0, 1, 2, 3])
            return [count] + [x for _ in range(count) for x in self.value(inner[0], depth + 1)]
        if short == "ByteArray":
            count, rest = pick.choice([0, 0, 1, 2, 4]), pick.randrange(31)
            return [count, *(pick.randrange(2**248) for _ in range(count)),
                    pick.randrange(256**rest) if rest else 0, rest]
        if short == "Option":
            return [0, *self.value(inner[0], depth)] if pick.random() < 0.6 else [1]
        if short == "u256":
            return [self.number(128), pick.choice([0, 0, 0, self.number(128)])]
        if match := re.fullmatch(r"([ui])(\d+)", short):
            value = self.number(int(match[2]) - (match[1] == "i"))
            return [-value % PRIME if match[1] == "i" and pick.random() < 0.4 else value]
        if short == "bool":
            return [pick.randrange(2)]
        if short == "felt252":
            return [pick.choice([0, 1, 2, PRIME - 1, self.number(128), pick.randrange(PRIME)])]
        known = self.types.get(name)
        if known is None:
            # Addresses and other types with one felt.
            return [pick.choice([0, 1, 2, 3, 0x1234, pick.randrange(2**250)])]
        if known["type"] == "struct":
            return [x for each in known["members"] for x in self.value(each["type"], depth)]
        index = pick.randrange(len(known["variants"]))
        return [index, *self.value(known["variants"][index]["type"], depth)]

    def call(self, entry: dict) -> dict:
        pick = self.random
        cells = [x for each in self.inputs.get(entry["entry"], []) for x in self.value(each)]
        if pick.random() < 0.08:
            cells = cells[:pick.randrange(len(cells) + 1)]
        elif pick.random() < 0.05:
            cells.append(pick.randrange(9))
        # Little gas gives a panic at some place in the program.
        gas = pick.choice([10**8] * 6 + [10**7, 10**6, pick.randrange(10**4, 3 * 10**5)])
        return {"selector": entry["selector"], "calldata": list(map(str, cells)), "gas": gas}


class Tests:
    def __init__(self, oracle: str, hc: str, checker: str, scratch: Path) -> None:
        self.oracle, self.hc, self.checker = (str(Path(x).resolve()) for x in (oracle, hc, checker))
        # The groups run at the same time, and next() gives no number twice.
        self.scratch, self.numbers = scratch, itertools.count(1)

    def run(self, *args: object, code: int, says: str = "", **env: str) -> str:
        command = [self.hc, "bound", *map(str, args)]
        tools = {"HC_ORACLE": self.oracle, "HC_CHECK": self.checker, **env}
        done = subprocess.run(command, capture_output=True, text=True, timeout=600,
                              env=dict(os.environ, **tools))
        where = f"{' '.join(command)}: exit code {done.returncode}\n{done.stdout}{done.stderr}"
        require(done.returncode == code, f"expected {code}. {where}")
        require(says in done.stdout + done.stderr, f"no text {says!r}. {where}")
        require(code != ERROR or not done.stdout, f"an error printed a report. {where}")
        return done.stdout

    def json(self, *args: object, code: int = FINE, **env: str) -> dict:
        file = self.path("report.json")
        printed = self.run(*args, "--json", "--report", file, code=code, **env)
        report = envelope(printed, "bound", code, file)
        for each in (each for row in report["entries"] for each in row["counted"]):
            require(each["gas"] == each["count"] * each["gas_each"], f"a row with two prices: {each}")
        return report

    def failed(self, *args: object, code: str, says: str) -> None:
        """An error with `--json` is JSON too, with a code and a next step."""
        command = [self.hc, "bound", *map(str, args), "--json"]
        done = subprocess.run(command, capture_output=True, text=True, timeout=600,
                              env=dict(os.environ, HC_ORACLE=self.oracle, HC_CHECK=self.checker))
        error = json.loads(done.stdout)
        require(done.returncode == error["exit_code"] == ERROR and not done.stderr, f"{command}: {done}")
        require(error["code"] == code and says in error["reason"] and error["next"], f"{command}: {error}")

    def path(self, name: str) -> Path:
        return self.scratch / f"{next(self.numbers)}-{name}"


def with_parameters(row: dict, calls: dict[int, int], cells: list[str]) -> tuple[int, int] | None:
    """The limit and the computed limit for a run that made these calls.

    The runner has no other contracts, and its table has no price for the felts of an event."""
    more = 0
    for each in row["parameters"]:
        if each["unit"] == "times":
            more += each["gas_each"] * sum(calls.get(at, 0) for at in each["statements"])
        elif each["unit"] == "rounds" or each["unit"] == "felts" and each["gas_each"]:
            if row["entry"] != "open_keccak":
                return None
            # The words are its only input, and a panic comes before the system call.
            more += each["gas_each"] * (int(cells[0]) // 17 if cells else 0)
    return row["fixed"] + more, row["estimated_fixed"] + more


def check_random(t: Tests, path: Path, count: int) -> list[float]:
    """Run each entry point with random input. Return how near each came to its computed limit."""
    abi = json.loads(path.read_text()).get("abi") or []
    abi = json.loads(abi) if isinstance(abi, str) else abi
    report = t.json(path, "--prices", RUNNER, "--allow-unknown", "--no-check")
    rows = {row["selector"]: row for row in report["entries"]}
    first = [row for row in rows.values() if row["kind"] == "constructor"]
    later = [row for row in rows.values() if row["kind"] != "constructor"]
    values = Values(abi, hashlib.sha256(json.dumps(abi).encode()).hexdigest())
    sequences = []
    for start in range(0, count, 4):
        chosen = [later[(start + i) % len(later)] for i in range(4)] if later else []
        chosen += [values.random.choice(later) for _ in range(2)] if later else []
        sequences.append([values.call(row) for row in first + chosen])
    calls, output = t.path("calls.json"), t.path("runs.json")
    calls.write_text(json.dumps(sequences))
    done = subprocess.run([t.oracle, "class-run", str(path), str(calls), "-o", str(output)],
                          capture_output=True, text=True, timeout=1800)
    require(done.returncode == 0, f"{path.name}: the runner failed: {done.stderr}")
    near: dict[str, float] = {}
    good = total = skipped = 0
    for sequence, results in zip(sequences, json.loads(output.read_text())["sequences"],
                                 strict=True):
        for call, result in zip(sequence, results, strict=True):
            row = rows[call["selector"]]
            made = {int(at): times for at, times in result["calls"].items()}
            total += 1
            good += result["status"] == "success"
            found = with_parameters(row, made, call["calldata"])
            if found is None:
                skipped += 1
                continue
            limit, computed = found
            where = f"{path.name}: {row['entry']} with {call['calldata']} and {call['gas']} gas"
            require(result["gas"] <= limit, f"{where} used {result['gas']} gas, above {limit}")
            require(result["gas"] <= computed,
                    f"{where} used {result['gas']} gas, above the computed {computed}")
            if not any(each["unit"] == "times" for each in row["parameters"]):
                repeated = sum(each["gas_each"] * sum(made.get(at, 0) for at in each["statements"])
                               for each in row["counted"])
                counted = sum(each["gas"] for each in row["counted"])
                require(repeated <= counted, f"{where}: repetitions of {repeated} gas")
            near[call["selector"]] = max(near.get(call["selector"], 0), result["gas"] / computed)
    if skipped:
        print(f"test_bound: {path.name}: {skipped} calls were not compared, because the length of a "
              f"payload is not known")
    ratios = sorted(near.values())
    if not ratios:
        return ratios
    print(f"test_bound: {path.name}: {total} random calls ({good} without a panic) are below the "
          f"limits. The dearest call of each of {len(ratios)} entry points used "
          f"{100 * ratios[0]:.0f}% to {100 * ratios[-1]:.0f}% of the computed limit, and half of "
          f"them {100 * ratios[len(ratios) // 2]:.0f}% or more", flush=True)
    return ratios


def check_foundry(t: Tests, root: Path, report: str) -> None:
    """The gas of blockifier, which Foundry reports for each test."""
    rows = {}
    for name in (LIMITS, COUNTS):
        found = t.json(root / name, "--prices", FOUNDRY, "--allow-unknown")
        rows |= {row["entry"]: row for row in found["entries"]}
        if name == LIMITS:
            require(found["proof"]["status"] == "proved", f"no proof: {found['proof']}")
            require(found["proof"]["receipt"]["model"] == "sierra", "model")
        else:
            require(found["proof"]["status"] == "refused", "a loop with a dictionary was proved")
            at = found["proof"]["refused_at"]
            require(f"statement {at['statement']}:" in found["proof"]["reason"] and "lib.cairo:" in at["place"]
                    and at["function"] and 0 < len(at["entries"]) < len(found["entries"]), f"no place: {at}")
            basis = {part["basis"] for row in found["entries"] for part in row["parts"]}
            require("proved" not in basis, "a refused class has a proved number")
    tests: dict[str, dict[str, tuple[int, int]]] = {}
    for line in report.splitlines():
        if match := re.match(r"\[PASS\] \S+::(\w+) ", line):
            calls = tests.setdefault(match[1], {})
        elif match := re.match(r"\| (\w+)\s*\|\s*\d+\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*\d+\s*\|\s*(\d+)",
                               line):
            calls[match[1]] = int(match[2]), int(match[3]) * int(match[4])
    require(len(tests) == 36, f"{len(tests)} tests")
    for test, calls in tests.items():
        name = next(name for name in rows if test.startswith(name))
        row, used = rows[name], calls[name][0]
        # Every other call of the test is below this one, except for the first deployments.
        inner = sum(sum_ for other, (_, sum_) in calls.items() if other not in (name, "constructor"))
        if name == "open_deploy":
            inner = calls["constructor"][0]
        limit, computed = row["fixed"], row["estimated_fixed"]
        for each in row["parameters"]:
            values = [value for key, value in OPEN.get(test, {}).items() if key in each["name"]]
            more = inner if each["unit"] == "gas" else max(values, default=0) * each["gas_each"]
            limit, computed = limit + more, computed + more
        require(used <= computed <= limit, f"{test}: {used} gas is above {computed} or {limit}")
        if test in CLOSE:
            require(used >= 0.99 * computed, f"{test}: {used} gas is far below {computed}")
        require(name.startswith("open_") or name == "fixed_branch" or row["limit"] is not None,
                f"{name} has no limit: {row['parameters']}")
        require(not name.startswith("open_") or row["parameters"], f"{name} has no parameter")
    print(f"test_bound: {len(tests)} calls that Starknet Foundry measured are below the limits")


def check_command(t: Tests, root: Path) -> None:
    path = root / LIMITS
    prices = ("--prices", FOUNDRY)
    text = t.run(path, "--entry", "fixed_while", *prices, code=FINE)
    for part in ("proved", "estimated", "at most", "src/lib.cairo:", "storage slot"):
        require(part in text, f"no {part!r} in {text}")
    require("nothing shows that" not in text, f"a class in the directory of its project: {text}")
    loose = t.path("loose.contract_class.json")
    loose.write_bytes(path.read_bytes())
    t.run(loose, "--entry", "fixed_while", *prices, code=FINE, says="nothing shows that")
    report = t.json(path, "--entry", "fixed_while", *prices)
    made = subprocess.run([t.oracle, "class-hash", str(path)], capture_output=True, text=True, check=True).stdout.strip()
    require(len(made) == 66 and report["class"]["class_hash"] == made and f"class hash {made}" in text, f"class hash: {made}")
    row = report["entries"][0]
    require(sum(part["gas"] for part in row["parts"]) == row["limit"], "the parts do not add up")
    lines = sum(line["gas"] for line in row["path"]) + row["path_not_run"]
    require(lines == row["estimated_limit"], "the path does not add up")
    require(row["new_slots"]["at_most"] == 12, f"new slots: {row['new_slots']}")
    require(row["limit_basis"] == "estimated" and "for all inputs, if the call returns (estimated)" in text, text)
    same = t.json(path, "--entry", row["selector"], *prices)["entries"][0]
    require(same == row, "the selector gives another report")
    t.run(path, "--entry", "fixed_while", *prices, "--max", row["limit"], code=FINE)
    t.run(path, "--entry", "fixed_while", *prices, "--max", row["limit"] - 1, code=FINDING)
    # A parameter without a value is unknown, and with a value there is a limit.
    row = t.json(path, "--entry", "open_count", code=UNKNOWN)["entries"][0]
    require(row["limit"] is None and row["new_slots"]["at_most"] is None, "open_count has a limit")
    t.run(path, "--entry", "open_count", "--allow-unknown", code=FINE, says="no limit yet")
    (each,) = row["parameters"]
    # The part without parameters has one run of the loop that does not repeat.
    require(0 < each["last_run"] <= row["fixed"], f"the last run of a loop: {each}")
    t.run(path, "--entry", "open_count", code=UNKNOWN, says="one run without a repetition")
    value = ("--entry", "open_count", "--set", f"{each['name']}=40")
    whole = t.json(path, *value)
    (done,) = whole["entries"]
    require(done["limit"] == row["fixed"] + 40 * each["gas_each"], "a set value")
    require(done["new_slots"]["at_most"] == 40 + 1, f"new slots: {done['new_slots']}")
    # That limit holds only below the value, and nothing checks it. A limit without values says the
    # opposite.
    require(whole["conditional"] is done["conditional"] is True, "a limit with --set is conditional")
    text = t.run(path, *value, code=FINE, says="only for calls that stay within the values set below")
    require("for all inputs" not in text and "under the values of --set" in text, text)
    free = t.json(path, "--entry", "fixed_while")
    require(free["conditional"] is free["entries"][0]["conditional"] is False, "nothing was set")
    t.run(path, "--entry", "fixed_while", code=FINE, says="for all inputs")
    # A name with a function and without a line means the same parameter.
    (steady,) = each["steady_names"]
    asks = t.json(path, "--entry", "open_count", code=UNKNOWN)["next"]
    require("--set" in asks and steady in asks and steady in whole["next"], f"next step: {asks}")
    require(free["next"] is None, f"next step for a limit without conditions: {free['next']}")
    require("open_count" in steady and ".cairo" not in steady, f"a name with a place: {steady}")
    again = t.json(path, "--entry", "open_count", "--set", f"{steady}=40")["entries"][0]
    require(again["limit"] == done["limit"], "another limit with the other name")
    # More runs than allowed give a parameter, and never a wrong number.
    row = t.json(path, "--entry", "fixed_while", "--runs", "5", code=UNKNOWN)["entries"][0]
    require([each["unit"] for each in row["parameters"]] == ["times"], "a loop that was cut")
    for version, want in ((FOUNDRY, SURE_BEFORE), ("0.14.4", SURE)):
        rows = t.json(path, "--prices", version, "--allow-unknown")["entries"]
        rows = [row for row in rows if row["limit_basis"] == "reported"]
        sure = {row["entry"] for row in rows}
        require(sure == want and not any(row["counted"] or row["parameters"] for row in rows), f"{version}: {sure}")
    says = "for all inputs, if the call returns (proved, if the prices are right)"
    t.run(path, "--entry", "fixed_read", *prices, code=FINE, says=says)
    rows = t.json(path, *prices, "--allow-unknown", "--no-check")["entries"]
    require({row["limit_basis"] for row in rows} == {"estimated"}, "a limit without a check")
    # Without the checker nothing is proved.
    found = t.json(path, "--entry", "fixed_read", HC_CHECK="/nowhere/hc-check")
    require(found["proof"]["status"] == "not_run", "a proof without a checker")
    require(all(part["basis"] != "proved" for part in found["entries"][0]["parts"]), "basis")
    t.run(path, "--entry", "fixed_read", code=FINE, says="nothing is proved", HC_CHECK="/nowhere/x")
    print("test_bound: the command gives a limit, a parameter or a finding")


def check_compare(t: Tests, root: Path) -> None:
    """`--compare` puts the limits of two classes side by side, by selector."""
    whole = json.loads((root / LIMITS).read_text())
    path, old = root / LIMITS, t.path("old.contract_class.json")
    # The old class has one entry point less, and another one runs the code of a dearer one.
    points = {row["entry"]: row["selector"] for row in t.json(path, "--allow-unknown")["entries"]}
    rows = whole["entry_points_by_type"]["EXTERNAL"]
    by_name = {name: next(row for row in rows if int(row["selector"], 16) == int(selector, 16))
               for name, selector in points.items() if name != "constructor"}
    cheap, dear = by_name["fixed_read"], by_name["fixed_while"]
    changed = [dict(row, function_idx=dear["function_idx"]) if row is cheap else row
               for row in rows if row is not by_name["open_count"]]
    old.write_text(json.dumps(dict(whole, entry_points_by_type=dict(whole["entry_points_by_type"],
                                                                    EXTERNAL=changed))))
    report = t.json(path, "--compare", old, "--allow-unknown", "--prices", FOUNDRY)
    found = {row["entry"]: row for row in report["compared"]["entries"]}
    require(report["compared"]["proof"]["status"] == "proved" and set(found) == set(points), "all entry points")
    for name, row in found.items():
        limit = next(one["fixed"] for one in report["entries"] if one["entry"] == name)
        require(row["new"] == limit, f"{name}: {row}")
        if name == "open_count":
            require(row["old"] is row["change"] is None and row["new_parameters"], f"{name}: {row}")
        elif name == "fixed_read":
            require(row["change"] == row["new"] - row["old"] < 0, f"{name}: {row}")
            require(row["old"] == found["fixed_while"]["old"], f"{name}: {row}")
        else:
            require(row["change"] == 0 and row["old"] == limit, f"{name}: {row}")
    # The price of one repetition has a row of its own, connected by the name without a line.
    text = t.run(path, "--compare", old, "--entry", "open_nested", code=UNKNOWN, says="each of the repetitions of loop@")
    require(".cairo" not in text.split("repetitions of")[1].split()[0], text)
    for row in found["open_nested"]["repetitions"]:
        require(row["old"] == row["new"] > 0 == row["change"], f"open_nested: {row}")
    require(found["open_count"]["repetitions"] is None and not found["fixed_while"]["repetitions"], "repetitions")
    # In the other direction, that entry point is gone.
    gone = {row["entry"]: row for row in t.json(old, "--compare", path, "--allow-unknown")["compared"]["entries"]}
    row = gone["open_count"]
    require(set(gone) == set(points) and row["new"] is row["change"] is row["new_parameters"] is None
            and row["old"] and row["old_parameters"], f"an entry point that is gone: {row}")
    t.run(old, "--compare", path, "--allow-unknown", code=FINE, says="open_count, only in the old class")
    require("open_count" not in t.run(old, "--compare", path, "--entry", "fixed_read", code=FINE), "--entry")
    require(row["repetitions"] is None and gone["open_nested"]["repetitions"], f"repetitions: {gone}")
    text = t.run(path, "--compare", old, "--entry", "fixed_read", code=FINE, says="old           new")
    require("fixed_while" not in text and "dearest path" not in text, text)
    t.run(path, "--entry", "fixed_read", "--compare", old, "--max", "1", code=FINDING)
    t.run(path, "--compare", old, "--set", "loop@x=1", code=ERROR, says="cannot be used with")
    t.run(path, "--compare", root / "absent.json", code=ERROR, says="absent.json")
    print("test_bound: limits of two classes are compared by entry point")


def check_one_line(t: Tests, root: Path) -> None:
    """Loops at one source line share a name, and each price has a row of its own."""
    data = json.loads((root / LIMITS).read_text())
    places = data["sierra_program_debug_info"]["annotations"]["github.com/software-mansion/cairo-coverage"]
    for row in places["statements_code_locations"].values():
        row[:] = [[row[0][0], {"start": {"line": 7, "col": 0}, "end": {"line": 7, "col": 1}}, *row[0][2:]]]
    path = t.path("one-line.contract_class.json")
    path.write_text(json.dumps(data))
    [row] = t.json(path, "--entry", "fixed_nested", "--no-check", "--allow-unknown")["entries"]
    names, prices = {each["name"] for each in row["counted"]}, [each["gas_each"] for each in row["counted"]]
    require(len(names) == 1 and len(set(prices)) == len(prices) > 1, f"rows of one name: {row['counted']}")
    print("test_bound: two loops at one line have a row for each price")


def check_names(t: Tests, root: Path) -> None:
    """A loop has a name that an edit of its body does not change, and one without a name has a place."""
    whole = json.loads((root / LIMITS).read_text())
    debug = whole["sierra_program_debug_info"]
    path = t.path("names.contract_class.json")

    def loops(rows: list, entry: str = "open_count") -> list[dict]:
        path.write_text(json.dumps(dict(whole, sierra_program_debug_info=dict(debug, user_func_names=rows))))
        found = t.json(path, "--entry", entry, "--no-check", code=UNKNOWN)
        # The first one says that the class has no known source.
        source, *warnings = found["warnings"]
        require(source.startswith("nothing shows that"), f"{found['warnings']}")
        return found["entries"][0]["parameters"] + warnings

    names = debug["user_func_names"]
    (at,) = (i for i, row in enumerate(names) if row[1].endswith("::open_count::{loop#0}"))
    base = names[at][1].split("::{")[0]
    # The form of older compilers has the place in the text.
    for spot in ("150-989", "150-973"):
        (loop,) = loops([[row[0], f"{base}[{spot}]"] if i == at else row for i, row in enumerate(names)])
        require(loop["steady_names"] == [f"loop@{base}.loop1"] and not loop["called_from"], f"{spot}: {loop}")
    # Without any names there is a hint, and a loop of the core library has its file and its callers.
    for entry in ("open_count", "open_words"):
        *found, warning = loops([], entry)
        require("sierra-replace-ids = true" in warning, f"no hint: {warning}")
        require(found and not any("function-" in one["name"] or one["steady_names"] for one in found), f"{entry}: {found}")
        inner = [one for one in found if one["name"].startswith("loop@core:src/")]
        require(bool(inner) == (entry == "open_words"), f"{entry}: {found}")
        require(all(".cairo:" in line for one in inner for line in one["called_from"] or ["none"]), f"callers: {inner}")
    print("test_bound: names of loops stay, and loops without a name have a place")


def check_prices(t: Tests) -> None:
    """A package with a saved test run says which prices that run has."""
    base = REPO / "conformance/gas"
    root = unpack(base / "old", json.loads(gzip.decompress((base / "saved.json.gz").read_bytes()))["old"],
                  t.path("till"))
    (path,) = root.glob("target/dev/*.contract_class.json")
    warnings = t.json(path, "--allow-unknown", "--no-check")["warnings"]
    require(any(f"--prices {FOUNDRY}" in text for text in warnings), f"no hint about the prices: {warnings}")
    for prices in (FOUNDRY, "0.14.5"):
        found = t.json(path, "--allow-unknown", "--no-check", "--prices", prices)
        require(found["prices"]["starknet"] == prices
                and not any("--prices" in text for text in found["warnings"]), f"{found['warnings']}")
    (root / "snfoundry_trace/gas-report.txt").write_text("damaged")
    warnings = t.json(path, "--allow-unknown", "--no-check")["warnings"]
    require(not any("--prices" in text for text in warnings), "a damaged run")
    print("test_bound: other prices than those of the saved test run are named")


def check_damage(t: Tests, root: Path) -> None:
    path = root / LIMITS
    t.run(path, "--entry", "absent", code=ERROR, says="fixed_while")
    t.failed(path, "--entry", "absent", code="unknown-entry-point", says="fixed_while")
    t.run(path, "--entry", "fixed_read", "--set", "loop@x=1", code=ERROR, says="loop@x")
    # The error lists the names that the report has.
    (each,) = t.json(path, "--entry", "open_count", code=UNKNOWN)["entries"][0]["parameters"]
    for name in (each["name"], *each["steady_names"]):
        t.failed(path, "--entry", "open_count", "--set", "loop@x=1", code="unknown-parameter", says=name)
    t.failed(path, "--runs", "many", code="usage", says="many")
    t.run(path, "--set", "loop@x=-1", code=ERROR)
    t.run(path, "--prices", "0.1.0", code=ERROR, says="0.14.5")
    t.run(root / "absent.json", code=ERROR)
    t.failed(root / "src/lib.cairo", code="usage", says="is not a contract class")
    bad = t.path("class.json")
    whole = json.loads(path.read_text())
    bad.write_text(json.dumps(dict(whole, sierra_program=whole["sierra_program"][:-9])))
    t.run(bad, code=UNKNOWN)
    fake = t.path("hc-check")
    # A checker that says yes to everything, and one that also reports a broken rule.
    for script in ("echo '{}'", "echo '{\"format\": \"hc-check/gas-limit/v1\"}'",
                   "echo PANIC >&2; echo '{}'"):
        fake.write_text(f"#!/bin/sh\n{script}\n")
        fake.chmod(0o755)
        t.run(path, "--entry", "fixed_read", code=ERROR, HC_CHECK=str(fake))
    print("test_bound: damaged input is unknown or an error")


def check_forged(t: Tests, root: Path, pool: Pool) -> None:
    """`hc-check gas-limit` must refuse every proposal with a limit that is too low."""
    # The command deletes its files, so a stand-in for the checker keeps them.
    kept, fake = t.path("kept"), t.path("hc-check")
    kept.mkdir()
    fake.write_text(f"#!/bin/sh\ncp \"$2\" {kept}/sierra.json\ncp \"$3\" {kept}/costs.json\n"
                    f"cp \"$4\" {kept}/limits.json\nexec {t.checker} \"$@\"\n")
    fake.chmod(0o755)
    found = t.json(root / LIMITS, "--allow-unknown", HC_CHECK=str(fake))
    require(found["proof"]["status"] == "proved", "no proof")
    limits = json.loads((kept / "limits.json").read_text())
    entries = dict(found["proof"]["receipt"]["limits"])

    def check(value: dict) -> tuple[int, str]:
        proposal = t.path("limits.json")
        proposal.write_text(json.dumps(value))
        files = [str(kept / "sierra.json"), str(kept / "costs.json"), str(proposal)]
        done = subprocess.run([t.checker, "gas-limit", *files, "--json"], capture_output=True,
                              text=True, timeout=600)
        return done.returncode, done.stdout + done.stderr

    require(check(limits)[0] == 0, "the honest proposal was refused")
    paid = [at for at, gas in entries.items() if gas > 0]
    forged = {}
    for at in random.Random(1).sample(paid, 4):
        forged[f"limit {at} one lower"] = dict(limits, cap=[
            gas - (i == at) for i, gas in enumerate(limits["cap"])])
    (site, price), *rest = limits["counted"]
    require(price > 0, "a repetition without a price")
    forged["a cheaper repetition"] = dict(limits, counted=[[site, price - 1], *rest])
    forged["a repetition without a price"] = dict(limits, counted=rest)
    forged["a repetition with two prices"] = dict(
        limits, counted=[[site, price], *limits["counted"]])
    forged["cheaper builtins"] = dict(limits, prices=[0] * 7)
    forged["six builtins"] = dict(limits, prices=limits["prices"][:6])
    forged["a system call with two prices"] = dict(
        limits, syscalls=limits["syscalls"] + limits["syscalls"][:1])
    dearer = [[name, gas + 1] for name, gas in limits["syscalls"]]
    forged["dearer system calls"] = dict(limits, syscalls=dearer)
    forged["another program"] = dict(limits, sierra_sha256="0" * 64)
    forged["other costs"] = dict(limits, costs_sha256="0" * 64)
    forged["no limits"] = dict(limits, cap=[])
    forged["another format"] = dict(limits, format="hc-cert/gas-limit/v0")
    forged["an unknown field"] = dict(limits, note="x")
    for what, (code, says) in zip(forged, pool.map(check, forged.values()), strict=True):
        reason = next((text for start, text in REASONS.items() if what.startswith(start)), TOO_LOW)
        require(code == 1 and f"rejected: {reason}" in says, f"{what}: exit code {code}, {says}")
    print(f"test_bound: hc-check refuses {len(forged)} forged proposals")


GROUPS = {
    "foundry": lambda t, root, saved, calls, pool: check_foundry(t, root, saved["report"]),
    "random-limits": lambda t, root, saved, calls, pool: check_random(t, root / LIMITS, calls),
    "random-counts": lambda t, root, saved, calls, pool: check_random(t, root / COUNTS, calls),
    "command": lambda t, root, saved, calls, pool: check_command(t, root),
    "compare": lambda t, root, saved, calls, pool: check_compare(t, root),
    "one-line": lambda t, root, saved, calls, pool: check_one_line(t, root),
    "names": lambda t, root, saved, calls, pool: check_names(t, root),
    "prices": lambda t, root, saved, calls, pool: check_prices(t),
    "damage": lambda t, root, saved, calls, pool: check_damage(t, root),
    "forged": lambda t, root, saved, calls, pool: check_forged(t, root, pool),
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", maxsplit=1)[0])
    selection = Selection(parser, list(GROUPS))
    parser.add_argument("tools", nargs=3, metavar=("HC_ORACLE", "HC", "HC_CHECK"))
    parser.add_argument("classes", nargs="*", type=Path)
    parser.add_argument("--calls", type=int, default=240)
    options = parser.parse_args()
    selection.read(options.only)
    if options.classes and options.only:
        parser.error("--only names groups of the saved classes, and CLASS files are no part of them")
    with tempfile.TemporaryDirectory() as scratch:
        t = Tests(*options.tools, Path(scratch))
        if options.classes:
            for path in options.classes:
                check_random(t, path, options.calls)
            return
        saved = json.loads(gzip.decompress((BASE / "saved.json.gz").read_bytes()))
        root = Path(scratch).resolve() / "limits"
        for name in ("Scarb.toml", "src/lib.cairo"):
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes((BASE / name).read_bytes())
        for name, value in saved["classes"].items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(json.dumps(value).replace("@ROOT@", str(root)))
        pool = Pool()
        for group in selection.chosen:
            pool.submit(group, GROUPS[group], t, root, saved, options.calls, pool)
        pool.finish()
    selection.summary("test_bound: all groups passed")


if __name__ == "__main__":
    main()
