"""Build what changed, run the tests that fit, and say what did not run. `make quick` starts this.

Usage: make quick [BASE=COMMIT] [PLAN=1]

It looks at the files that differ from the point where this branch left BASE (origin/main or main if there is no BASE),
also at those that are not committed. A test never runs on an old program, because everything that it needs is
built first. The first steps are the short ones. After a failure the other steps still run, except for those that need
the part that failed. The output of each step is in build/quick.

This is no gate. It never replaces `make check`, and the lint refuses a rule that depends on it. The commands of
the scripts come from the Makefile, so a script runs here as it does there, only with fewer groups.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterator
from dataclasses import dataclass, field
from fnmatch import fnmatchcase
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import textwrap
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO  # noqa: E402
from test_docs import PATH, path_pages  # noqa: E402

LOGS = REPO / "build/quick"
CLI, CHECKER, SPEC = "rs/hc-cli/src", "checker/HairyCairoChecker", "spec/HairyCairoSpec"
# Files, and the scripts that test them. `:` names the groups of a script (tools/_groups.py). `*` also matches `/`.
RULES = [
    (f"{CLI}/certify/names.rs {CLI}/certify/adapters.rs", "test_certify.py:source"),
    (f"{CLI}/certify/calls.rs {CHECKER}/Starknet/*", "test_certify.py:class"),
    (f"{CLI}/certify/original.rs {CHECKER}/Improve/Optimized.lean {CHECKER}/Improve/Join*", "test_certify.py:original"),
    (f"{CLI}/certify/unit.rs {CLI}/certify/tree.rs {CLI}/certify/place.rs {CLI}/places.rs {CLI}/project/*",
     "test_certify.py:input"),
    (f"{CLI}/certify/claims.rs {CLI}/certify/report.rs {CLI}/certify/mod.rs {CLI}/problem.rs {CLI}/output.rs",
     "test_certify.py:report"),
    (f"{CLI}/certify/checks.rs {CLI}/checked.rs {CLI}/process.rs {CLI}/lir.rs", "test_certify.py:backend,source"),
    (f"{CLI}/certify/premises.rs {CLI}/calls.rs {CHECKER}/SierraCasm/Discharge.lean",
     "test_certify.py:premises,forged-sierra-casm-complete"),
    (f"{CLI}/certify/compiled.rs rs/hc-oracle/src/class_hash.rs rs/hc-oracle/src/compiled_hash.rs",
     "check_class_files.py"),
    (f"{CLI}/same/* {CLI}/calls.rs rs/hc-oracle/src/differ/*", "check_same_command.py"),
    (f"{CLI}/certify/compiled.rs {CLI}/class.rs {CLI}/identity.rs {CLI}/engine/deploy.rs rs/hc-oracle/src/class_hash.rs",
     "check_class_files.py"),
    (f"{CLI}/names.rs {CLI}/class.rs", "check_same_command.py:names,identity"),
    (f"{CLI}/diff/* {CLI}/lines.rs", "check_diff_command.py"),
    (f"{CLI}/facts/* {CLI}/words.rs rs/hc-oracle/src/differ/*", "check_facts_command.py"),
    (f"{CLI}/upgrade/* rs/hc-oracle/src/layout/* tools/upgrade_cases.py", "check_upgrade_command.py"),
    (f"{CLI}/review/* {CLI}/upgrade/expected.rs {CLI}/upgrade/code.rs", "check_review_command.py"),
    (f"{CHECKER}/Effects.lean {SPEC}/Improve/Reach.lean", "check_facts_command.py:effects,checker"),
    (f"{CLI}/fresh.rs", "check_same_command.py:stale"),
    (f"{CLI}/run.rs rs/hc-oracle/src/call.rs", "test_run.py"),
    (f"{CLI}/op/* conformance/operations/*", "test_operation_workbench.py"),
    (f"{CLI}/engine/lab/* {CLI}/engine/pattern/* conformance/rules/* {SPEC}/Improve/Rules.lean {SPEC}/Improve/Equations.lean",
     "test_optimization_lab.py"),
    (f"{CLI}/gas/*", "test_gas.py"),
    (f"{CLI}/gas/advise/*", "test_advise.py"),
    (f"{CLI}/gas/bound/* {CLI}/gas/class.rs {CLI}/gas/prices.* conformance/bound/*", "test_bound.py"),
    ("conformance/gas/*", "test_gas.py"),
    ("conformance/advice/*", "test_advise.py"),
    (f"{CLI}/engine/*", "check_improvement.py check_sierra_traces.py"),
    (f"{CHECKER}/Improve/* {SPEC}/Improve/* {CHECKER}/Opt/Sierra*", "check_improvement.py check_sierra_traces.py"),
    (f"{SPEC}/Calls/*", "test_calls.py test_lean_project.py"),
    (f"docs/guide/examples/lean-project/* docs/guide/lean-project.md {CHECKER}/Contract/Calls.lean {CHECKER}/Improve/OpenZeppelin/*",
     "test_lean_project.py"),
    ("docs/reference/lean-map.md docs/reference/proofs.md checker/* spec/*", "check_lean_map.py"),
    (f"{CHECKER}/Same/* {SPEC}/Same/*", "check_same.py check_same_command.py"),
    (f"{CHECKER}/Gas/*", "test_bound.py:command,forged"),
    (f"{CHECKER}/Source/* {CHECKER}/SourceSierra/* {SPEC}/Source/* {SPEC}/SourceSierra/* {SPEC}/Cairo/*",
     "test_certify.py:source"),
    ("checker/* spec/*", "run_checker_tests.py test_certify.py:backend"),
    ("hs/hc-front/*", "test_certify.py:input,source"),
    ("hs/hc-compile/* hs/hc-cert/* rs/hc-compile/* rs/hc-sierra/* rs/hc-casm/*", "test_certify.py:backend"),
    ("tools/storage_layout.py tools/storage_observations.py rs/hc-oracle/src/bin/hc-oracle.rs",
     "test_storage_layout.py test_oz_multisig.py"),
    ("tools/oz_multisig.py tools/registry_history.py", "test_oz_multisig.py"),
    ("tools/_payment_fees.py", "test_certify.py:fee-split,fee-surcharge"),
    ("tools/_storage_safe.py", "test_certify.py:storage-safe"),
    ("tools/_groups.py", "test_quick.py"),
    ("tools/check_os_snapshot.py conformance/starknet-host/os-words.json conformance/starknet-host/os-snapshot.json "
     "spec/HairyCairoSpec/Trust/Os*.lean", "test_os_snapshot.py"),
    ("tools/check_os_batch.py tools/check_os_batch.lean spec/HairyCairoSpec/Trust/OsBatch*.lean", "test_os_batch.py"),
    ("tools/check_os_circuits.* tools/check_os_batch.* tools/check_os_replay.py tools/os_corpus.py "
     "tools/os_class_identity.py tools/check_contract_class.py spec/HairyCairoSpec/Trust/OsBatch*.lean "
     "checker/HairyCairoChecker/Starknet/OsCircuitVisit.lean checker/HairyCairoChecker/Starknet/OsDispatchCalls.lean",
     "test_os_circuits.py"),
    ("tools/os_corpus.py tools/os_dispatch.py tools/check_os_replay.py conformance/starknet-host/os-dispatch.json "
     "conformance/starknet-host/os-corpus.json conformance/starknet-host/os-corpus-history.json", "test_os_corpus.py"),
    ("tools/os_class_identity.py tools/os_corpus.py rs/hc-oracle/src/class_hash.rs rs/hc-oracle/src/compiled_hash.rs", "test_os_class_identity.py"),
    ("tools/os_class_rebuild.py tools/os_class_identity.py tools/os_corpus.py tools/check_contract_class.py", "test_os_class_rebuild.py"),
    ("tools/os_class_*.py tools/os_corpus.py conformance/starknet-host/os-class-proof.json "
     "conformance/starknet-host/os-binding.json rs/hc-oracle/src/compiled_hash.rs", "test_os_class_state.py"),
    ("tools/os_block_commitments.py tools/os_class_state.py tools/os_corpus.py "
     "conformance/starknet-host/os-block-commitments.json", "test_os_block_commitments.py"),
    ("tools/os_state_updates.py tools/os_class_state.py tools/os_block_commitments.py "
     "conformance/starknet-host/os-state-update.json", "test_os_state_updates.py"),
    ("tools/os_qualify.py tools/os_state_updates.py tools/os_dispatch.py tools/os_class_*.py tools/os_block_commitments.py "
     "tools/os_corpus.py tools/os_evidence.py conformance/starknet-host/os-*.json", "test_os_qualify.py"),
    ("tools/os_snos.py tools/snos_sierra_110.rs.inc tools/os_generate.py tools/os_corpus.py tools/os_evidence.py conformance/starknet-host/os-corpus.json", "test_os_generate.py"),
    ("tools/check_os_records.py tools/check_os_batch.py tools/check_os_completion.py", "test_os_records.py"),
    ("tools/os_upgrade.py tools/os_evidence.py tools/check_os_binding.py tools/check_os_snapshot.py "
     "conformance/starknet-host/os-binding.json conformance/starknet-host/os-snapshot.json", "test_os_upgrade.py"),
    ("tools/os_evidence.py tools/check_os_*.py rs/hc-cli/src/os.rs", "test_os_evidence.py"),
    ("tools/check_os_replay.py tools/os_evidence.py tools/check_os_trace.lean checker/lakefile.toml "
     "conformance/starknet-host/os-20*.json conformance/starknet-host/os-20*.zip*", "test_os_december.py"),
    ("tools/os_qualify.py tools/os_block_commitments.py tools/os_class_state.py tools/os_dispatch.py tools/check_os_replay.py "
     "conformance/starknet-host/os-tx-info*.json conformance/starknet-host/os-20*.json conformance/starknet-host/os-20*.zip*", "test_os_tx_info.py"),
    ("tools/check_os_replay.py tools/check_os_snapshot.py bench/host/runner/src/bin/os-replay.rs conformance/starknet-host/os-words.json", "test_os_replay.py"),
    ("tools/check_os_receipts.py conformance/starknet-host/os-receipts.json "
     "tools/check_os_inclusion.py conformance/starknet-host/os-inclusion.json "
     "tools/check_os_binding.py tools/check_os_loader_cut.py tools/check_os_replay.py tools/check_os_columns.py tools/check_os_snapshot.py conformance/starknet-host/os-binding.json "
     "conformance/starknet-host/os-loader-joined.json conformance/starknet-host/os-loader-paired.json conformance/starknet-host/os-20217068.json conformance/starknet-host/os-20217068.zip "
     "spec/HairyCairoSpec/Trust/OsLoader*.lean spec/HairyCairoSpec/Trust/OsValidate*.lean", "test_os_binding.py"),
    ("tools/check_vm_agreement.py", "test_vm_agreement.py"),
    ("tools/_stand_in.py", "test_certify.py:mismatches,lying-projects,forged-lir-sierra"),
]
# Seconds for a whole run with HC_CHECK_JOBS=4, measured on 24 December 2026 on a Mac with 18 cores and much other work
# (a load of 90 to 160). They only give the order. A changed script without a time does not run, because it could take hours.
SECONDS = {"lint_structure.py": 4, "test_lint_structure.py": 7, "test_quick.py": 2, "test_package.py": 1, "test_install.py": 4,
           "test_lean_policy.py": 1, "test_docs.py": 1, "test_claims.py": 2, "run_checker_tests.py": 13, "check_class_files.py": 25,
           "test_docs.py --run": 32, "test_advise.py": 37, "test_gas.py": 43, "check_facts_command.py": 53, "check_same.py": 115,
           "check_same_command.py": 156, "check_improvement.py": 173, "test_bound.py": 207, "test_certify.py": 366,
           # Storage tests measured separately on 26 December 2026, one job.
           "test_oz_multisig.py": 1, "test_storage_layout.py": 41, "test_calls.py": 3,
           # Measured on 28 December 2026 with 3 threads. The second one took 7 seconds after `make lean`, and 10 puts it after that build.
           "check_lean_map.py": 2, "test_lean_project.py": 10,
           # Source pin selection only, measured separately on 27 December 2026.
           "test_vm_agreement.py": 1, "test_os_snapshot.py": 1, "test_os_replay.py": 1, "test_os_binding.py": 1,
           "test_os_batch.py": 1, "test_os_circuits.py": 1, "test_os_corpus.py": 1, "test_os_generate.py": 1,
           "test_os_class_identity.py": 1, "test_os_class_rebuild.py": 1, "test_os_class_state.py": 1,
           "test_os_block_commitments.py": 1, "test_os_qualify.py": 1, "test_os_state_updates.py": 1, "test_os_december.py": 1, "test_os_tx_info.py": 1,
           "test_os_records.py": 1, "test_os_evidence.py": 1, "test_os_upgrade.py": 1}
# A changed script that takes longer does not run either.
LONG = 240
# What a script needs built, from the variables in its command.
BUILDS = {"HC": "rs", "HC_ORACLE": "rs", "HC_CONFORM": "rs", "RS_BIN": "rs", "HC_HS": "hs", "HC_OPT": "hs", "HC_SYNTAX": "hs",
          "HC_CHECK": "lean", "RUNNERS": "runners", "USER_TOOLS": "rs hs lean runners", "CORPUS": "corpus"}
# A target of the Makefile, and the files that go into it.
SOURCES = {"rs": "rs/* libfuncs/*", "hs": "hs/*", "lean": "checker/* spec/*", "runners": "bench/o1/runner/* bench/o2/runner/*"}
# `make corpus` compiles all programs again, which tests these files. For other changes the digests of the old result are enough.
CORPUS_SOURCES = "rs/hc-oracle/* rs/hc-conform/* rs/hc-core/* rs/Cargo.* conformance/corpus/* conformance/profiles/* tools/release_corpus.py"


@dataclass
class Step:
    name: str
    command: list[str]
    needs: set[str] = field(default_factory=set)
    groups: list[str] | None = None
    cwd: Path = REPO
    note: str = ""

    def title(self) -> str:
        return f"{self.name} --only {','.join(self.groups)}" if self.groups else self.name + self.note


def fits(file: str, patterns: str) -> bool:
    return any(fnmatchcase(file, pattern) for pattern in patterns.split())


def git(*args: str) -> list[str]:
    done = subprocess.run(["git", *args], cwd=REPO, capture_output=True, text=True, check=True)
    return [line for line in done.stdout.split("\0" if "-z" in args else "\n") if line]


def changed(base: str | None) -> tuple[str, list[str]]:
    """The point of comparison, and every file that differs from it."""
    if base is None:
        names = ("origin/main", "main")
        found = [name for name in names if subprocess.run(["git", "rev-parse", "-q", "--verify", name], cwd=REPO,
                                                          capture_output=True).returncode == 0]
        base = found[0] if found else "HEAD"
    (start,) = git("merge-base", base, "HEAD")
    files = set(git("diff", "--name-only", "--no-renames", "-z", start))
    files |= set(git("ls-files", "--others", "--exclude-standard", "-z"))
    return f"{base} ({start[:10]})", sorted(files)


def recipes(makefile: str) -> Iterator[tuple[str, str, str]]:
    """The target, the name and the command of each script of tools/ in the Makefile. `test_docs.py --run` is a
    script of its own."""
    target = ""
    for line in makefile.replace("\\\n", " ").splitlines():
        if not line.startswith("\t"):
            target = line.split(":")[0]
        elif target != "quick" and " --write" not in line and (
                match := re.match(r"\t@?((?:\w+=\S+ +)*\$\(PYTHON\) tools/(\w+\.py)\b([^;|&]*))$", line)):
            yield target, match[2] + (" --run" if " --run " in match[3] else ""), " ".join(match[1].split())


def targets(makefile: str, goal: str) -> set[str]:
    """The target `goal` and all that it needs, by name or with $(MAKE)."""
    needs: dict[str, set[str]] = {}
    target = ""
    for line in makefile.replace("\\\n", " ").splitlines():
        if line.startswith("\t"):
            needs.setdefault(target, set()).update(re.findall(r"\$\(MAKE\) ([\w-]+)", line))
        elif rule := re.match(r"([\w-]+):(?!=)([^=]*)$", line):
            target = rule[1]
            needs.setdefault(target, set()).update(rule[2].split())
    found, left = set(), [goal]
    while left:
        if (name := left.pop()) in needs and name not in found:
            found.add(name)
            left += needs[name]
    return found


def left_out(makefile: str, whole: set[str], goal: str = "check") -> dict[str, list[str]]:
    """The scripts of `make check` that did not run whole, for each target."""
    left: dict[str, list[str]] = {}
    inside = targets(makefile, goal)
    for target, name, _ in recipes(makefile):
        names = left.setdefault(target, [])
        if target in inside and name not in whole and name not in names:
            names.append(name)
    return {target: names for target, names in left.items() if names}


def expand(command: str, values: dict[str, str]) -> list[str]:
    """Put the values of the variables into a command of the Makefile."""
    text = re.sub(r"\$\(or \$\((\w+)\),(\w+)\)", lambda m: values.get(m[1]) or m[2], command)
    text = re.sub(r"\$\((\w+)\)", lambda m: values.get(m[1], m[0]), text)
    if "$(" in text:
        raise ValueError(f"cannot read the command {command}")
    words = shlex.split(text)
    return ["env", *words] if "=" in words[0] else words


def script(name: str, groups: set[str], known: dict[str, str], values: dict[str, str]) -> Step:
    command = known[name]
    needs = {"check-corelib"} if "$(HC" in command else set()
    needs |= {build for variable, builds in BUILDS.items() if f"$({variable})" in command for build in builds.split()}
    words = expand(command, values)
    chosen = sorted(groups)
    return Step(name, words + (["--only", ",".join(chosen)] if chosen else []), needs, chosen or None)


def plan(files: list[str], known: dict[str, str], values: dict[str, str]) -> tuple[list[Step], list[str], list[str], list[str]]:
    """The steps in order, the files that no test here knows, the changed scripts that do not run, and the files that
    only the unit tests of their package know."""
    wanted: dict[str, set[str] | None] = {}

    def want(name: str, groups: str = "") -> None:
        # Without groups the whole script runs, and that includes every group.
        before = wanted.get(name, set())
        wanted[name] = None if not groups or before is None else before | set(groups.split(","))

    unknown, untimed, units = [], [], []
    tests: list[Step] = []
    for file in files:
        found = False
        for patterns, names in RULES:
            if fits(file, patterns):
                found = True
                for name in names.split():
                    want(*name.split(":", 1))
        if match := re.fullmatch(r"tools/(\w+\.py)", file):
            twin = [name for name in (match[1], f"test_{match[1]}") if name in known and (REPO / "tools" / name).is_file()]
            for name in twin:
                if SECONDS.get(name, LONG) < LONG:
                    want(name)
                else:
                    untimed.append(name)
            found |= bool(twin)
        if file.endswith(".md"):
            found = True  # The lint reads every page.
            if file in pages():
                want("test_docs.py --run", file)
                if file in path_pages():
                    want("test_docs.py --run", PATH)  # The pages of the path must also work one after another.
        if match := re.match(r"rs/(hc-\w+)/", file):
            if not found:
                units.append(file)
            found = True
            tests += [Step(f"cargo clippy {match[1]}", ["cargo", "clippy", "--offline", "--locked", "-p", match[1], "--all-targets",
                                                       "--", "-D", "warnings"], cwd=REPO / "rs"),
                      Step(f"cargo test {match[1]}", ["cargo", "test", "--offline", "--locked", "-p", match[1]], {"rs", "check-corelib"},
                           cwd=REPO / "rs")]
        if fits(file, "rs/Cargo.* rs/*.toml") and file.count("/") == 1:
            found = True
            tests += [Step("make lint-rs", ["make", "lint-rs"]), Step("make test-rs", ["make", "test-rs"], {"rs", "check-corelib"})]
        if match := re.match(r"hs/(hc-\w+)/", file):
            if not found:
                units.append(file)
            found = True
            tests.append(Step(f"cabal test {match[1]}", ["env", *values.get("HS_ENV", "").split(), f"HC_CHECK={REPO / values['HC_CHECK']}",
                                                          "cabal", "test", "--offline", match[1]],
                              {"hs", "rs", "lean", "check-corelib"}, cwd=REPO / "hs"))
        if fits(file, "checker/*.lean spec/*.lean"):
            tests.append(Step("make audit-axioms", ["make", "audit-axioms"], {"lean"}))
        if not found and not fits(file, "Makefile .gitignore LICENSE* THIRD_PARTY.md"):
            unknown.append(file)

    lint = [script(name, set(), known, values) for name in ("lint_structure.py", "test_docs.py", "test_claims.py")]
    if any(fits(file, "rs/*.rs") for file in files):
        lint.append(Step("cargo fmt --check", ["cargo", "fmt", "--all", "--", "--check"], cwd=REPO / "rs"))
    for name, groups in wanted.items():
        if name not in {step.name for step in lint}:
            tests.append(script(name, groups or set(), known, values))
    # One step for each name, the short ones first. Without a time a step comes last.
    tests = sorted({step.name: step for step in tests}.values(), key=lambda step: SECONDS.get(step.name, 10**4))
    lint += [step for step in tests if not step.needs and SECONDS.get(step.name, LONG) < 10]
    tests = [step for step in tests if step not in lint]
    needs = {build for build, patterns in SOURCES.items() if any(fits(file, patterns) for file in files)}
    needs |= {build for step in tests for build in step.needs}
    builds = [Step(f"make {name}", ["make", name], {"rs"} if name == "corpus" else set())
              for name in ("check-corelib", "rs", "hs", "runners", "lean", "corpus") if name in needs]
    for step in builds:
        if step.name == "make corpus" and not any(fits(file, CORPUS_SOURCES) for file in files):
            step.command = ["sh", "-c", "python3 -I tools/release_corpus.py --verify-only || make corpus"]
            step.note = ", or only its digests if it exists"
    return [*lint, *builds, *tests], unknown, sorted(set(untimed)), units


def pages() -> set[str]:
    done = subprocess.run([sys.executable, "-I", REPO / "tools/test_docs.py", "--list"], capture_output=True, text=True, check=True)
    return set(done.stdout.split())


def run(step: Step, number: int) -> bool:
    log = LOGS / f"{number:02}-{re.sub(r'[^\w.]+', '-', step.name)}.log"
    start = time.monotonic()
    with log.open("wb") as out:
        done = subprocess.run(step.command, cwd=step.cwd, stdout=out, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    print(f"{'ok    ' if done.returncode == 0 else 'FAILED'} {time.monotonic() - start:5.0f} s  {step.title()}", flush=True)
    if done.returncode:
        lines = log.read_text(errors="replace").splitlines()
        print(textwrap.indent("\n".join(lines[-25:]), "    "))
        print(f"    all of it: {log.relative_to(REPO)}", flush=True)
    return done.returncode == 0


def show(title: str, names: list[str]) -> None:
    if names:
        print(textwrap.fill(f"{title}: {', '.join(names)}", 118, subsequent_indent="  ", break_on_hyphens=False,
                            break_long_words=False))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--base", help="compare with the point where this branch left COMMIT")
    parser.add_argument("--plan", action="store_true", help="only print the steps")
    parser.add_argument("--set", action="append", default=[], metavar="NAME=VALUE", help="a variable of the Makefile")
    args = parser.parse_args()
    values = dict(row.split("=", 1) for row in args.set)
    count = os.environ.setdefault("HC_CHECK_JOBS", str(max(2, (os.cpu_count() or 2) // 4)))
    for name in ("CARGO_BUILD_JOBS", "RUST_TEST_THREADS", "LEAN_NUM_THREADS"):
        os.environ.setdefault(name, count)
    makefile = (REPO / "Makefile").read_text()
    known: dict[str, str] = {}
    for _, name, command in recipes(makefile):
        known.setdefault(name, command)
    base, files = changed(args.base)
    if not files:
        print(f"make quick: no file differs from {base}, so there is nothing to test")
        return 0
    steps, unknown, untimed, units = plan(files, known, values)
    print(f"{len(files)} files differ from {base}. {len(steps)} steps, {os.environ['HC_CHECK_JOBS']} programs at the same time:")
    for step in steps:
        print(f"  {step.title()}")
    results: dict[str, bool | None] = {}
    if not args.plan:
        LOGS.mkdir(parents=True, exist_ok=True)
        for old in LOGS.glob("*.log"):
            old.unlink()
        for number, step in enumerate(steps, 1):
            broken = [name for name in sorted(step.needs) if results.get(f"make {name}", True) is not True]
            results[step.name] = None if broken else run(step, number)
            if broken:
                print(f"not run          {step.title()}, because make {broken[0]} failed", flush=True)
    failed = [name for name, good in results.items() if good is False]
    skipped = [name for name, good in results.items() if good is None]
    whole = {step.name for step in steps if not step.groups and results.get(step.name)}
    print("\nmake quick: " + ("only a plan, nothing ran" if args.plan else "FAILED" if failed or skipped else "ok") +
          ". This is a PARTIAL test and not make check.")
    show("Failed", failed)
    show("Not run after a failure", skipped)
    show("Only some groups", [step.title() for step in steps if step.groups and results.get(step.name)])
    show("No quick test knows these files", unknown)
    show("Only the unit tests of their package know these files", units)
    show("Changed scripts that take long. Run them yourself", untimed)
    left = left_out(makefile, whole)
    LOGS.mkdir(parents=True, exist_ok=True)
    (LOGS / "not-run.txt").write_text("".join(f"make {target}: {name}\n" for target, names in left.items() for name in names))
    show("Scripts of make check that did not run whole", [f"{len(names)} of make {target}" for target, names in left.items()])
    print(f"  Their names are in {(LOGS / 'not-run.txt').relative_to(REPO)}.")
    show("Of make check, this also never runs", ["the .lean scripts of make test-lean and make test-assurance",
         "hc-conform on the corpus and the forged certificates", "hlint", "ormolu", "the tests of the parts that did not change"])
    return 1 if failed or skipped else 0


if __name__ == "__main__":
    sys.exit(main())
