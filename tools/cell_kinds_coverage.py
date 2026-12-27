"""Count the compiled programs and contract entry points that the check of cell kinds accepts.

Usage: python3 -I tools/cell_kinds_coverage.py HC_ORACLE HC HC_HS HC_CHECK [--write]

For accepted code, `Cells.realizable` says that every run is a run of typed cells, and so a run of cairo-vm-lean
(docs/spec/23-machine-models.md, section 23.7). `tools/cell_kinds.py` proposes a certificate, and Lean checks it. A refusal
means that our tool found no certificate. It does not mean that a run differs. `--write` replaces
conformance/cell-kinds.json and the Lean file with the example programs. Without it, any difference is an error.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402
from cell_kinds import PRIME, Refusal, functions, propose  # noqa: E402

RECORD = REPO / "conformance/cell-kinds.json"
PROGRAMS = REPO / "checker/HairyCairoChecker/EndToEnd/CellsPrograms.lean"
EXAMPLES = ("recursion_fib", "range_iterator", "array_ops")
RET = 0x208B7FFF7FFF7FFE


def run(env, *command):
    done = subprocess.run([str(c) for c in command], env=env, capture_output=True, text=True, timeout=600)
    return done.returncode, done.stderr.strip()


def compiled(env, hc, path, work, flags):
    """The words of a program and its entry points, or the reason why the compiler refuses it."""
    out = work / f"{path.parent.name}{'-'.join(flags)}"
    code, error = run(env, hc, "compile-cairo", "--allow-warnings", *flags, "-o", f"{out}.sierra", "--casm", f"{out}.casm",
                      "--cert-v1", f"{out}.cert", path)
    if code:
        return None, error.splitlines()[-1].split(f"{path}: ")[-1]
    words = [int(w) for w in json.loads(Path(f"{out}.casm").read_text())["bytecode"]]
    return words, functions(json.loads(Path(f"{out}.cert").read_text()))


def contract(env, oracle, hc, path, work):
    """The words of a class as our compiler emits them, and the entry points from the official compiler."""
    out = work / path.name
    for command in ((oracle, "class-inputs", path, "-o", out), (oracle, "class-casm", path, "-o", out / "class.json"),
                    (hc, "compile", "--entry-costs", out / "input.entries.json", "-o", out / "casm.json",
                     out / "input.sierra.json")):
        code, error = run(env, *command)
        if code:
            raise ValueError(f"{path.name}: {error}")
    words = [int(w) for w in json.loads((out / "casm.json").read_text())["bytecode"]]
    official = json.loads((out / "class.json").read_text())
    if [w % PRIME for w in words] != [int(w, 16) for w in official["bytecode"]][:len(words)]:
        raise ValueError(f"{path.name}: our words are not those of the official compiler")
    return words, {f"{kind.lower()} {e['selector']}": e["offset"] for kind, es in official["entry_points_by_type"].items() for e in es}


def attempt(words, entries, system):
    """A proposal, for the code alone or as Starknet and the runner load it: a `ret` and an address behind the code."""
    try:
        return words, propose(words, entries).certificate, False
    except Refusal as why:
        if not system:
            raise
        try:
            return words + [RET], propose(words + [RET], entries, None, len(words) + 1).certificate, True
        except Refusal as other:
            raise (other if "out of the code" in str(why.args[0]) else why) from None


class Proposals:
    """All proposals, with one verdict of Lean for each."""

    def __init__(self):
        self.lines, self.rows = [], []

    def add(self, place, name, words, entries):
        try:
            image, certificate, system = attempt(words, entries, True)
        except Refusal as e:
            at = f" at {e.args[1]}" if len(e.args) > 1 and e.args[1] is not None else ""
            place[name] = f"{e.args[0]}{at}"
            return None
        self.lines.append(json.dumps(dict(certificate, words=[str(w) for w in image]), separators=(",", ":")))
        self.rows.append((place, name, system, bool(certificate["given"])))
        return certificate

    def check(self, work):
        file = work / "proposals.jsonl"
        file.write_text("\n".join(self.lines) + "\n")
        done = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", "../tools/check_cell_kinds.lean", file],
                              cwd=REPO / "checker", capture_output=True, text=True, timeout=600)
        verdicts = done.stdout.splitlines()
        if done.returncode or len(verdicts) != len(self.rows):
            raise ValueError(f"check_cell_kinds.lean: {done.stdout[-500:]}{done.stderr[-500:]}")
        for (place, name, system, given), verdict in zip(self.rows, verdicts):
            if verdict != "accepted":
                place[name] = "the proposal is " + verdict
                continue
            place[name] = "accepted" + (" with the system cells" if system else "") + (", given addresses" if given else "")


KINDS = (".number", ".code", ".frame", ".halt")


def kind(k):
    return KINDS[k] if k < 4 else f"(.region {k - 4})"


def value(v):
    return "none" if v is None else f"(some (.{v[0]} {v[1]}))"


def key(r, x):
    return f".{'ap' if r else 'fp'} {x if x >= 0 else f'({x})'}"


def lean_nodes(cert):
    for n in cert["nodes"]:
        cells = ", ".join(f"({key(r, x)}, " + (".free" if k is None else f".held {kind(k)} {value(v)}") + ")"
                          for r, x, k, v in n["cells"])
        dist = "none" if n["dist"] is None else f"some {n['dist']}"
        after = ", ".join("none" if q is None else f"some {q}" for q in n["next"])
        yield f"⟨{n['at']}, {n['owner']}, ⟨{dist}, [{cells}]⟩, [{after}], {n.get('callee', 0)}⟩"


def lean_file(examples):
    """The words and the certificates of the example programs, as Lean definitions."""
    out = ["import HairyCairoSpec.EndToEnd.Cells", "", "/-!", "# Three compiled programs with their certificates", "",
           "Generated by `tools/cell_kinds_coverage.py --write`, which compiles the programs of `conformance/corpus` without gas and",
           "compares this file. `EndToEnd/CellsExamples` checks the certificates in the kernel.", "-/", "",
           "namespace HairyCairoChecker.EndToEnd.Cells", "", "open HairyCairoSpec.EndToEnd.Cells"]
    for name, (words, cert) in examples.items():
        title = "".join(part.capitalize() for part in name.split("_"))
        title = title[0].lower() + title[1:]
        if cert["tail"] is not None:
            raise ValueError(f"{name} needs the system cells")
        out += ["", f"/-- The words of `{name}`. -/", f"def {title}Words : List Int :=", "  [" + ",\n    ".join(
            ", ".join(map(str, words[i:i + 6])) for i in range(0, len(words), 6)) + "]"]
        fns = ",\n    ".join("⟨{}, {}, [{}]⟩".format(
            f["entry"], "none" if f["growth"] is None else f"some {f['growth']}",
            ", ".join("[" + ", ".join(f"({y}, {kind(k)}, {value(v)})" for y, k, v in case) + "]" for case in f["cases"]))
            for f in cert["functions"])
        out += ["", f"/-- What the cells of `{name}` hold. -/", f"def {title}Cells : Cert where", "  nodes := #[",
                "    " + ",\n    ".join(lean_nodes(cert)) + "]", f"  fns := #[\n    {fns}]",
                f"  regions := #[{', '.join(kind(k) for k in cert['regions'])}]", f"  low := {cert['low']}",
                f"  step := {cert['step']}", "  tail := none",
                f"  given := [{', '.join(f'({o}, {key(r, x)})' for o, r, x in cert['given'])}]"]
    return "\n".join([*out, "", "end HairyCairoChecker.EndToEnd.Cells", ""])


def measure(args, work):
    from check_class_binding import fixture_root

    env = {k: v for k, v in os.environ.items() if not k.startswith("HC_") or k == "HC_CORELIB"}
    env |= {"HC_HS": args.hs, "HC_CHECK": args.checker, "HC_ORACLE": args.oracle}
    pins = json.loads((REPO / "docs/spec/class-binding-fixtures.json").read_text())[UPSTREAM_VERSION]
    classes = [fixture_root(UPSTREAM_VERSION) / f"{name}.contract_class.json" for name in sorted(pins)]
    for path in classes:
        if sha256_file(path) != pins[path.name.split(".")[0]]["original_sha256"]:
            raise ValueError(f"{path.name} is not the pinned class")
    paths = sorted((REPO / "conformance/corpus").glob("*/program.cairo"))
    modes = {"without-gas": ["--no-gas"], "with-gas": []}
    with ThreadPoolExecutor(max_workers=max(1, int(os.environ.get("HC_CHECK_JOBS", "2")))) as pool:
        programs = {(mode, p.parent.name): pool.submit(compiled, env, args.hc, p, work, flags)
                    for mode, flags in modes.items() for p in paths}
        contracts = {p.name.split(".")[0]: pool.submit(contract, env, args.oracle, args.hc, p, work) for p in classes}
    todo, record, examples = Proposals(), {"cairo": UPSTREAM_VERSION, "format": "hc-cell-kinds/v1"}, {}
    for (mode, name), job in programs.items():
        words, entries = job.result()
        group = record.setdefault(mode, {"programs": {}, "functions": {}, "not-compiled": {}})
        if words is None:
            group["not-compiled"][name] = entries
            continue
        cert = todo.add(group["programs"], name, words, entries)
        if mode == "without-gas" and name in EXAMPLES:
            examples[name] = words, cert
        for e in entries:
            todo.add(group["functions"], f"{name} {e}", words, [e])
    record["entry-points"] = {}
    for name, job in contracts.items():
        words, entries = job.result()
        for label, offset in entries.items():
            todo.add(record["entry-points"], f"{name} {label}", words, [offset])
    todo.check(work)
    record["counts"] = {}
    for title, rows in [(f"{x} {mode}", record[mode][x]) for mode in modes for x in ("programs", "functions")] + [
            ("entry points", record["entry-points"])]:
        count = Counter("refused: " + v.split(" at ")[0] if not v.startswith("accepted") else v for v in rows.values())
        accepted = sum(n for v, n in count.items() if v.startswith("accepted"))
        record["counts"][title] = {"accepted": accepted, "of": len(rows), "detail": dict(sorted(count.items()))}
    return record, lean_file({name: examples[name] for name in EXAMPLES})


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    for name in ("oracle", "hc", "hs", "checker"):
        parser.add_argument(name, type=lambda text: str(Path(text).resolve()))
    parser.add_argument("--write", action="store_true", help="replace the committed files")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-cell-kinds-") as tmp:
        record, programs = measure(args, Path(tmp))
    text = json.dumps(record, indent=1, sort_keys=True) + "\n"
    if args.write:
        RECORD.write_text(text)
        PROGRAMS.write_text(programs)
    for file, new in ((RECORD, text), (PROGRAMS, programs)):
        if not file.exists() or file.read_text() != new:
            print(f"error: {file.relative_to(REPO)} is out of date. Review the change, then run this tool with --write.")
            return 1
    print("; ".join(f"{title}: {c['accepted']} of {c['of']}" for title, c in record["counts"].items()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
