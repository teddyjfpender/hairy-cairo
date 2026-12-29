"""Write entry points of a contract class as one tree each, and keep those that the checker accepts.

    python3 -I tools/unfold_class.py ORACLE CHECKER OPT CLASS -o NEW

`hc-opt unfold` proposes and `hc-check sierra-improves` compares the whole new class with the old one. If the checker
refuses, the search splits the set of functions. If the code gets longer than `--words`, the function that grew most
goes back first. The report says what was unfolded and why the other functions stayed. Neither this script nor
`hc-opt` is trusted: run `hc certify NEW --original OLD` on the result.
"""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

CLAIM = "never costs more in value-level Sierra"
# The limit of the network for the code of a class, in felts (docs/spec/25-improvement.md, section 25.5).
WORDS = 81_920


class Unfolder:
    def __init__(self, oracle, checker, opt, path, work):
        self.oracle, self.checker, self.opt, self.path, self.work = oracle, checker, opt, path, work
        self.refusals = {}
        self.tries = 0
        self.call(oracle, "class-inputs", path, "-o", work / "old")
        self.old = work / "old/input.sierra.json", work / "old/input.entries.json"
        self.signatures = work / "signatures.json"
        self.signatures.write_bytes(self.call(oracle, "signatures", self.old[0]).stdout)
        self.costs = self.price(*self.old, "old")

    @staticmethod
    def call(*command, fails=False):
        done = subprocess.run([str(c) for c in command], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if done.returncode and not fails:
            raise SystemExit(f"{command[0]} {command[1]}: {done.stderr.decode()[-2000:]}")
        return done

    def price(self, sierra, entries, name):
        out = self.work / f"{name}.costs.json"
        self.call(self.oracle, "gas-costs", sierra, "--entry-costs", entries, "-o", out)
        return out

    def make(self, only):
        """The class with these functions unfolded (all for None), and the report of `hc-opt`."""
        sierra, new = self.work / "new.sierra.json", self.work / "new.contract_class.json"
        new.unlink(missing_ok=True)
        chosen = [] if only is None else ["--only", json.dumps(sorted(only))]
        report = json.loads(self.call(self.opt, "unfold", self.old[0], "--signatures", self.signatures, "--costs",
                                      self.costs, "-o", sierra, *chosen).stdout)
        self.call(self.oracle, "class-repack", self.path, sierra, "-o", new, "--pass-gas", "--compute")
        shutil.rmtree(self.work / "new", ignore_errors=True)
        self.call(self.oracle, "class-inputs", new, "-o", self.work / "new")
        return report

    def refusal(self, only):
        """Why the checker refuses these functions, or None."""
        self.tries += 1
        self.make(only)
        new = self.work / "new/input.sierra.json"
        costs = self.price(new, self.work / "new/input.entries.json", "new")
        done = self.call(self.checker, "sierra-improves", self.old[0], new, self.costs, costs, fails=True)
        if done.returncode == 0 and CLAIM in done.stdout.decode():
            return None
        return (done.stderr or done.stdout).decode().strip().split("rejected: ")[-1][:300] or "no verdict"

    def select(self, ids):
        """Functions of the list that the checker accepts together."""
        why = self.refusal(ids)
        if why is None:
            return ids
        if len(ids) == 1:
            self.refusals[ids[0]] = why
            return []
        left, right = self.select(ids[:len(ids) // 2]), self.select(ids[len(ids) // 2:])
        if not left or not right or self.refusal(left + right) is None:
            return left + right
        for f in right:
            why = self.refusal(left + [f])
            if why is None:
                left = left + [f]
            else:
                self.refusals[f] = why
        return left

    def run(self, words):
        first = self.make(None)
        grew = {r["function"]: r["statements"] for r in first["unfolded"]}
        kept = {r["function"]: r["reason"] for r in first["kept"]}
        chosen = self.select(sorted(grew)) if grew else []
        while True:
            self.make(chosen)
            stock = self.work / "new.compiled_contract_class.json"
            stock.unlink(missing_ok=True)
            self.call(self.oracle, "class-casm", self.work / "new.contract_class.json", "-o", stock)
            size = len(json.loads(stock.read_bytes())["bytecode"])
            if size <= words or not chosen:
                break
            largest = max(chosen, key=lambda f: grew[f][1] - grew[f][0])
            kept[largest] = f"the code would have {size} felts"
            chosen = [f for f in chosen if f != largest]
        if chosen and (why := self.refusal(chosen)):
            raise SystemExit(f"the checker refuses the final class: {why}")
        kept |= {f: f"the checker refuses it: {why}" for f, why in self.refusals.items()}
        return {"format": "hc-unfold-class/v1", "claim": CLAIM if chosen else None, "words": size, "checks": self.tries,
                "unfolded": [{"function": f, "statements": grew[f]} for f in chosen],
                "kept": [{"function": f, "reason": kept[f]} for f in sorted(kept)]}


def unfold(oracle, checker, opt, path, work, words=WORDS):
    """The report. `work/new.contract_class.json` is the new class and `work/new` has its Sierra and entry prices."""
    work.mkdir(parents=True, exist_ok=True)
    return Unfolder(oracle, checker, opt, path, work).run(words)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("oracle", "checker", "opt"):
        parser.add_argument(name, type=lambda p: Path(p).resolve(strict=True))
    parser.add_argument("path", type=Path, metavar="CLASS")
    parser.add_argument("-o", "--output", type=Path, required=True)
    parser.add_argument("--words", type=int, default=WORDS, help="the longest code, in felts")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-unfold-") as temp:
        report = unfold(args.oracle, args.checker, args.opt, args.path, Path(temp), args.words)
        shutil.copyfile(Path(temp) / "new.contract_class.json", args.output)
    json.dump(report, sys.stdout, indent=2)
    print()


if __name__ == "__main__":
    main()
