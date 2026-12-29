"""Check the documentation against the tools and the records.

Usage: python3 -I tools/test_docs.py [--write]
       python3 -I tools/test_docs.py [--write] [--only PAGE,...] --run TOOL...

Without `--run`, which needs no build:
  * every link between files of this repository leads to a file and to a heading that exists
  * the README stays short, and the coverage numbers in it and in docs/reference/coverage.md are the ones that the records give
  * no other page of the user documentation states a coverage number
  * the pages explain every claim, strength, state, assumption and refusal that `hc certify` can print, and
    docs/errors.md every code of an error

With `--run`, each page of the guide is one shell session in a new directory that looks like a
checkout, with TOOL... as its build/bin. A block of commands must exit with 0 and print exactly the
`text` block that follows it, or nothing if there is none. A line `...` stands for any lines. In
docs/reference, a block without a `text` block may print anything. The pages of the path for a contract, which the first table of
docs/guide/README.md lists, also run one after another in one shell, as a reader follows them. These comments change one block:

  <!-- not run: REASON -->     only for the reasons in NOT_RUN
  <!-- needs: hc optimize --contract -->
                              the block runs only if this build has the option. Until then, the page
                              must say so. Afterwards it must not.

A block that starts with ```cairo file=NAME is saved under that name, which the text must mention.
`--write` replaces the coverage numbers and the printed output. Review the change.
HC_CHECK_JOBS pages run at the same time (2 if it is not set). `--only` is for work on some pages. The gate runs all.
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from urllib.parse import unquote

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION  # noqa: E402
from _groups import Pool, Selection  # noqa: E402

RECORD = REPO / "conformance/certify-coverage.json"
CONTRACTS = REPO / "conformance/contract-source/coverage.json"
ORIGINAL = REPO / "bench/contracts/original.json"
README_LINES = 120
GUIDE = ["README.md", "docs/certify.md", *sorted(str(p.relative_to(REPO)) for p in (REPO / "docs/guide").glob("*.md"))]
REFERENCE = sorted(str(p.relative_to(REPO)) for p in (REPO / "docs/reference").glob("*.md"))
EXAMPLES = "docs/guide/examples"
# The CI examples: the step that uses hc, what its other steps make, its report, and the result that it must have.
WORKFLOWS = {
    f"{EXAMPLES}/certify.yml": ("Certify", {"project": "library"}, "certify.json", "certified"),
    f"{EXAMPLES}/contract.yml": ("Certify", {"project": "vault"}, "cheaper.json", "certified"),
    f"{EXAMPLES}/review.yml": ("Review", {"old": "vault", "new": "vault"}, "review.json", "clear"),
}
# Its first table is the path for a contract: the pages that a reader follows in one terminal.
PATH = "docs/guide/README.md"
USER_PAGES = GUIDE + ["docs/README.md", "docs/how-it-works.md", "docs/assumptions.md", "docs/honest-runs.md",
                      "CHANGELOG.md", "CONTRIBUTING.md"]
NOT_RUN = {
    "tools/test_install.py tests this command",
    "tools/check_dist.py tests this command",
    "tools/test_lean_project.py tests this project",
    "it needs a published release",
    "it names a file of yours",
    "it changes your toolchains",
}
MISSING = "This build does not have this option."
COMMENT = re.compile(r"<!-- (not run|needs): (.*?) -->")
# Codes of checks that `hc certify` does not run: optimizers, experiments and other commands.
OTHER_COMMANDS = re.compile(
    r"OBL-(AREA|AUTO-(BYTE|VERSION)|CONTROLS|ENTRY-RUN|FRONTEND|FUNDED|GAS-(COMPOSE|LIMIT)|MANHATTAN|MOVE"
    r"|O[12]|OPT|OUTCOME|QUALIFY|REPR|SAME|SIGNED-MIX|SIM|SRC-(BIND|COMPAT|INVOCATION|POLICY|RESOURCES)|TYPED-RUN)\b")
NUMBER = re.compile(r"\b\d[\d,]* (?:of (?:the )?\d|(?:corpus |test |example )?(?:programs|contracts|classes|entry points)\b)"
                    r"|\b\d+(?:\.\d+)? ?%")

errors: list[str] = []


def fail(where, text) -> None:
    errors.append(f"{where}: {text}")


def read(name: str) -> str:
    return (REPO / name).read_text(encoding="utf-8")


# --- links ----------------------------------------------------------------------------------------

def prose(text: str) -> str:
    """The text without code, which can contain anything that looks like a link."""
    return re.sub(r"`[^`\n]*`", "", re.sub(r"^```.*?^```", "", text, flags=re.S | re.M))


def anchors(text: str) -> set[str]:
    """The names that GitHub gives to the headings."""
    seen: Counter = Counter()
    found = set(re.findall(r'<a (?:id|name)="([^"]+)"', text))
    for heading in re.findall(r"^#{1,6}\s+(.*?)\s*#*$", re.sub(r"^```.*?^```", "", text, flags=re.S | re.M), re.M):
        plain = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", heading).replace("`", "").replace("*", "")
        name = re.sub(r"[^\w\- ]", "", plain.lower()).replace(" ", "-")
        found.add(f"{name}-{seen[name]}" if seen[name] else name)
        seen[name] += 1
    return found


def links() -> int:
    listed = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "*.md"], cwd=REPO,
                            capture_output=True, text=True, check=True).stdout.splitlines()
    names = {name: anchors(read(name)) for name in listed if (REPO / name).is_file()}
    count = 0
    for name in names:
        for target in re.findall(r"\]\(\s*<?([^)\s>]+)", prose(read(name))):
            if re.match(r"[a-z]+:", target):
                continue
            count += 1
            path, _, anchor = target.partition("#")
            file = Path(os.path.normpath((REPO / name).parent / unquote(path))) if path else REPO / name
            if not file.is_relative_to(REPO) or not file.exists():
                fail(name, f"the link {target} leads to no file")
            elif anchor and file.suffix == ".md" and anchor not in names[str(file.relative_to(REPO))]:
                fail(name, f"the link {target} leads to no heading")
    index = read("docs/README.md")
    for page in USER_PAGES + REFERENCE:
        if page not in ("README.md", "docs/README.md") and Path(os.path.relpath(page, "docs")).as_posix() not in index:
            fail("docs/README.md", f"the index does not list {page}")
    return count


# --- coverage -------------------------------------------------------------------------------------

# Each program counts in the first column that fits. The first two columns cover every accepted run that
# returns. A proof that does not say that a run exists never counts in the first one. A proof by
# reading the source comes before one that holds only for a file with this exact text, so the last
# column has the programs without any other proof.
SOURCE = {"read": {"exact", "exact, one run", "exact-words"},
          "open": {"exact, no run shown", "exact-words, no run shown"},
          "gas": {"sound-only-words", "sound-only"},
          "stored": {"exact, stored file"}}
CLAIMS = {"read": "source-to-casm-exact", "open": "source-to-casm", "gas": "source-to-casm",
          "stored": "source-to-casm-exact"}


def kind(row: dict) -> str:
    strengths = row.get("source", [])
    if not strengths or not set(strengths) <= set().union(*SOURCE.values()):
        raise ValueError(f"the record does not say how the checker read a source, or no column fits: {strengths}")
    name = next(name for name, words in SOURCE.items() if words & set(strengths))
    exact = bool({"read", "stored"} & {k for k, words in SOURCE.items() if words & set(strengths)})
    if CLAIMS[name] not in row["claims"] or exact != ("source-to-casm-exact" in row["claims"]):
        raise ValueError(f"the claims {row['claims']} do not fit the strengths {strengths}")
    return name


def records() -> tuple[dict, list[dict], list[dict]]:
    """The records of `hc certify`, of the entry points as written in Cairo, and of the optimized contracts."""
    return (json.loads(RECORD.read_text()), list(json.loads(CONTRACTS.read_text())["examples"].values()),
            list(json.loads(ORIGINAL.read_text())["classes"].values()))


def counts(group: dict) -> tuple[Counter, Counter]:
    """How many inputs have each claim, and how many programs have each kind of proof from the source to CASM."""
    has = Counter(claim for row in group.values() for claim in row["claims"])
    return has, Counter(kind(row) for row in group.values() if any(c.startswith("source-to-casm") for c in row["claims"]))


def calls(record: dict) -> tuple[list[int], list[int]]:
    """For each example contract, the entry points whose calls are covered, and all entry points."""
    answers = [row["entry_points"].values() for row in record["classes"].values()]
    return [sum(answer == "accepted" for answer in row) for row in answers], [len(row) for row in answers]


def summary() -> str:
    """The few numbers of the README. The page about coverage has all of them, with their limits."""
    record, _, classes = records()
    (gas, gas_source), (free, free_source), (contracts, _) = (counts(record[g]) for g in ("with-gas", "without-gas", "classes"))
    total, without = len(record["with-gas"]), len(record["without-gas"])
    covered, entries = calls(record)
    accepted, same = sum(row["accepted"] for row in classes), sum(row["accepted"] and not row["changed"] for row in classes)
    return "\n".join([
        "| What we checked | Result |",
        "| --- | --- |",
        f"| Test programs, from Sierra to CASM | {gas['sierra-to-casm']} of {total} certified with gas, and"
        f" {free['sierra-to-casm']} of {without} without gas |",
        f"| The same programs, from the Cairo source to CASM | {gas_source['read']} of {total} have the strongest claim with gas, and"
        f" {free_source['read']} of {without} without gas. Some others have a weaker one. |",
        f"| Starknet example contracts, from Sierra to CASM | {contracts['sierra-to-casm']} of {len(record['classes'])} certified."
        " The report covers nothing of their Cairo source. |",
        f"| Calls of these contracts that end | Covered for {sum(covered)} of {sum(entries)} entry points, only on request and under"
        " [assumptions about Starknet](docs/assumptions.md#calls-of-a-contract) |",
        f"| Optimized contracts, against the original | {accepted} of {len(classes)} have the claim, under"
        f" [more assumptions](docs/assumptions.md#original). In {same} of them the optimizer had changed nothing. |"])


def details() -> str:
    """Every number, for docs/reference/coverage.md."""
    record, known, classes = records()
    rows = [("Test programs, compiled with gas (the default)", record["with-gas"]),
            ("The same programs, compiled without gas", record["without-gas"]),
            ("Starknet example contracts", record["classes"])]
    out = ["| Input | Total | Certified (Sierra to CASM) | Also a proof about the possible results | "
           "Source to CASM: same results in every accepted run that returns | "
           "Source to CASM: the same, but the proof does not show that a run exists | "
           "Source to CASM: the same if the run starts with enough gas | Source to CASM: only for this exact file |",
           "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    for title, group in rows:
        has, proofs = counts(group)
        # A class has no source, and nothing compares the official front end with the source.
        own = group in (record["with-gas"], record["without-gas"])
        source = " | ".join(str(proofs[k]) for k in SOURCE) if own else " | ".join("-" * len(SOURCE))
        out.append(f"| {title} | {len(group)} | {has['sierra-to-casm']} | {has['typed-family']} | {source} |")
    refused = [text for _, group in rows for row in group.values() if (text := row.get("compiler"))]
    if not all("is unavailable with gas disabled" in text for text in refused):
        raise ValueError("the text under the coverage table does not explain every refused program")
    note = f"All inputs are for Cairo {record['cairo']}."
    if refused:
        note += f" The compiler refuses {len(refused)} of them without gas, because the program asks for its gas."
    covered, entries = calls(record)
    whole = counts(record["classes"])[0]["contract-class"]
    written = [len(row["accepted"]) for row in known]
    big, small = (list(record[group].values()) for group in ("official-front-end", "official-small"))
    good = [sum("sierra-to-casm" in row["claims"] for row in rows) for rows in (big, small)]
    out += ["", note, "",
            "**Calls of the example contracts.**", "",
            f"- Calls that end are covered for {sum(covered)} of {sum(entries)} entry points: all of them in"
            f" {sum(n == total for n, total in zip(covered, entries))} contracts, and none in {covered.count(0)}.",
            "- This holds under the [assumptions about Starknet](../assumptions.md#calls-of-a-contract), and only with"
            " `--require finished-calls-listed`.",
            f"- The claim `contract-class`, which needs a prover of its own, holds for {whole} of these contracts.", "",
            "**Entry points as written in Cairo. This check is experimental. `hc certify` runs it only with `--source`, and it gives no claim.**", "",
            f"- For {sum(written)} of the {sum(row['entry_points'] for row in known)} entry points, `hc-check contract-source` also compares"
            " finished calls with [the entry point as written in Cairo](../spec/24-source-to-sierra.md#248-entry-points-of-contracts):"
            f" all of them in {sum(n == row['entry_points'] for n, row in zip(written, known))} contracts, and none in {written.count(0)}.",
            "- Four reviews found thirteen sources that it accepted wrongly before the release, and we found two more. The fourth review"
            " also found a way round the tool for the cross-check.",
            "- Its reading of Cairo is tested and not proved. It is no defence against someone who writes the source to deceive you.", "",
            "**The official front end.**", "",
            "- With `--frontend upstream`, the official Cairo compiler makes the Sierra, and nothing is claimed about the source.",
            f"- {good[0]} of {len(big)} test programs with gas are certified, and {good[1]} of {len(small)} small programs. Our own front"
            f" end compiles {sum(row['native'] is None for row in small)} of these small ones.", "",
            *compared(classes)]
    return "\n".join(out)


def compared(rows: list[dict]) -> list[str]:
    """Optimized contracts against their originals, from the record of bench/contracts/original.py."""
    entries = [entry for row in rows if row["accepted"] for entry in row["entries"].values()]
    examples = sum(row["example"] for row in rows)
    same = sum(row["accepted"] and not row["changed"] for row in rows)
    return ["**Optimized contracts.** `hc certify NEW --original OLD` compares an optimized contract with the original.", "",
            f"- {sum(r['accepted'] for r in rows)} of {len(rows)} classes have the claim `optimized-to-original`: {len(rows) - examples}"
            f" public ones and {examples} examples, with {len(entries)} entry points.",
            f"- In {same} of these classes the optimizer changed nothing, so the claim compares equal programs there."
            f" {sum(entry['changed'] for entry in entries)} of the entry points can reach code that it changed.",
            "- All of the entry points need [assumptions about Starknet and the caller](../assumptions.md#original)."
            f" {sum(not entry['types'] for entry in entries)} need no assumption about types inside the contract."]


def coverage(write: bool) -> None:
    for page, make in (("README.md", summary), ("docs/reference/coverage.md", details)):
        parts = re.split(r"(<!-- coverage: .*? -->\n|\n<!-- end of coverage -->)", read(page))
        if len(parts) != 5:
            fail(page, "the marks around the coverage numbers are missing")
        elif parts[2] != make():
            if write:
                parts[2] = make()
                (REPO / page).write_text("".join(parts), encoding="utf-8")
            else:
                fail(page, "the coverage numbers are not the ones that the records in conformance/ and bench/contracts/ give."
                     " Run tools/test_docs.py --write")
    length = len(read("README.md").splitlines())
    if length > README_LINES:
        fail("README.md", f"{length} lines, the limit is {README_LINES}")
    for page in USER_PAGES:
        body = read(page)
        if page == "README.md":
            body = re.sub(r"<!-- coverage: .*?<!-- end of coverage -->", "", body, flags=re.S)
        for found in NUMBER.finditer(re.sub(r"^```.*?^```", "", body, flags=re.S | re.M)):
            fail(page, f"states the number \"{found[0]}\". Coverage numbers belong between the marks in the README and in"
                 " docs/reference/coverage.md")


# --- words of the report --------------------------------------------------------------------------

def spans(name: str, columns: int = 1) -> set[str]:
    """Code in the first columns of the tables of a page."""
    found = set()
    for line in read(name).splitlines():
        if line.startswith("| "):
            found.update(re.findall(r"`([^`]+)`", "|".join(line.split("|")[1:columns + 1])))
    return found


def explained(reason: str, keys: set[str]) -> bool:
    return any(key.rstrip("*") in reason for key in keys)


def words() -> None:
    report, assumptions = spans("docs/guide/read-a-report.md"), spans("docs/assumptions.md", 2)
    claims = read("rs/hc-cli/src/certify/claims.rs")
    names = set(re.findall(r'Self::\w+ => "([a-z-]+)"', claims)) | set(re.findall(r'strength: "([^"]+)"', claims))
    names |= set(re.findall(r'Self::\w+ => "([a-z ]+)"', read("rs/hc-cli/src/certify/checks.rs")))
    if len(names) < 20:
        fail("tools/test_docs.py", "cannot read the words of the report from claims.rs and checks.rs")
    for name in sorted(names - report):
        fail("docs/guide/read-a-report.md", f"no table explains `{name}`")

    codes = set(re.findall(r'Self::\w+ => "([a-z-]+)"', read("rs/hc-cli/src/problem.rs")))
    listed = spans("docs/errors.md")
    if not {"usage", "stale-class", "other"} <= codes:
        fail("tools/test_docs.py", "cannot read the codes of errors from problem.rs")
    for name in sorted(codes - listed):
        fail("docs/errors.md", f"no table explains the code `{name}`")

    scopes = set(re.findall(r'^        "([a-z0-9_]+)" => ', claims, re.M))
    fixed = set(re.findall(r'Assumption::fixed\(\s*"(\w+)"', claims)) | set(re.findall(r'const \w+: &str = "(\w+)";', claims))
    # The premises of the claims about calls. Some of them have the name of the policy.
    premises = set(re.findall(r'^\s+\(?\s*"([a-z0-9_.]+)",', re.search(r"const PREMISES.*?\n\];", claims, re.S)[0], re.M))
    if not {"class_start", "class_replies", "starknet_os.program_tail", "air.range_check"} <= premises:
        fail("tools/test_docs.py", "cannot read the premises of a call from claims.rs")
    fixed |= premises
    if not {"run", "checker", "costs", "class", "gas_headroom"} <= fixed:
        fail("tools/test_docs.py", "cannot read the fixed assumptions from claims.rs")
    scopes |= fixed
    policy = json.loads(read("tools/trust-policy.json"))
    ids = {row["id"] for row in policy["contracts"]}
    if len(scopes) < 15 or policy["enabled"]:
        fail("tools/test_docs.py", "cannot read the assumptions, or one is enabled by default")
    for name in sorted((scopes | ids) - assumptions):
        fail("docs/assumptions.md", f"no table explains `{name}`")

    texts = re.search(r"const TEXTS.*?\];", claims, re.S)[0]
    reasons = set(re.findall(r'\(\s*"([^"]+)",\s*"', texts))
    if len(reasons) < 10:
        fail("tools/test_docs.py", "cannot read the known refusals from claims.rs")
    record = json.loads(RECORD.read_text())
    for group in (value for value in record.values() if isinstance(value, dict)):
        for row in group.values():
            calls = [answer for answer in row.get("entry_points", {}).values() if answer != "accepted"]
            compiler = [row[key] for key in ("compiler", "native") if row.get(key)]
            for text in [*row["refused"].values(), *calls, *compiler]:
                reasons.update(text.removeprefix("OBL-SEMANTIC: ").split(" / "))
    listed = subprocess.run(["git", "ls-files", "checker", "rs/hc-cli/src", "hs"], cwd=REPO, capture_output=True,
                            text=True, check=True).stdout.splitlines()
    for name in listed:
        if name.endswith((".lean", ".rs", ".hs")) and "test" not in name:
            reasons.update(re.findall(r"\b(?:OBL(?:-[A-Z0-9]+)+|FE-[A-Z]+-\d)(?![\w-])", read(name)))
    unknown = {re.sub(r"\d+", "N", text) for text in reasons
               if not OTHER_COMMANDS.match(text) and text != "OBL-X" and not explained(text, report)}
    for text in sorted(unknown):
        fail("docs/guide/read-a-report.md", f"no table explains the refusal \"{text}\"")


# --- commands -------------------------------------------------------------------------------------

BLOCK = re.compile(r"^```(\w*)([^\n]*)\n(.*?)^```$", re.S | re.M)


class Block:
    def __init__(self, page: str, text: str, match: re.Match, following: re.Match | None):
        self.where = f"{page}:{text.count(chr(10), 0, match.start()) + 1}"
        self.body = match[3]
        before = text[:match.start()].rstrip().rsplit("\n", 1)[-1]
        mark = COMMENT.fullmatch(before)
        self.mark = mark.groups() if mark else None
        joined = following and following[1] == "text" and not re.search(
            r"^(#|\|)", text[match.end():following.start()], re.M)
        self.expected = following[3] if joined else None
        self.span = following.span(3) if joined else None


def blocks(page: str) -> list[Block]:
    """The commands of a page. Files that the reader has to save become commands too."""
    text, found = read(page), []
    matches = list(BLOCK.finditer(text))
    for match, following in zip(matches, [*matches[1:], None]):
        if match[1] == "cairo" and (name := re.fullmatch(r" file=([\w.]+)", match[2])):
            if f"`{name[1]}`" not in text[:match.start()].rsplit("\n\n", 2)[-2]:
                fail(page, f"the text before the program does not say to save it as `{name[1]}`")
            block = Block(page, text, match, None)
            block.body = f"cat > {name[1]} <<'END_OF_FILE'\n{match[3]}END_OF_FILE\n"
            found.append(block)
        elif match[1] in ("sh", "bash", "console"):
            found.append(Block(page, text, match, following))
    return found


def matches(expected: str, printed: str) -> bool:
    parts = re.split(r"^ *\.\.\.\n", expected, flags=re.M)
    return re.fullmatch(r"(?:[^\n]*\n)*?".join(map(re.escape, parts)), printed) is not None


def checkout(root: Path, tools: list[Path]) -> None:
    """A directory with the files that the guide uses. Commands may write to it."""
    shutil.copytree(REPO / "docs", root / "docs")
    for name in ("bench", "conformance", "tools"):
        (root / name).symlink_to(REPO / name)
    (root / "build/bin").mkdir(parents=True)
    for tool in tools:
        # `hc` looks for the other programs next to itself, so a symbolic link is not enough.
        try:
            os.link(tool, root / "build/bin" / tool.name)
        except OSError:
            shutil.copy2(tool, root / "build/bin" / tool.name)


def session(root: Path, steps: list[Block], env: dict[str, str] | None = None, cwd: Path | None = None,
            prefix: tuple[str, ...] = ()) -> list[tuple[int, str]]:
    """Run blocks in one shell. Each one starts with the variables and directory of the one before."""
    env = env or {k: v for k, v in os.environ.items() if not k.startswith("HC_")}
    script = root / "session.sh"
    done = [root / f"out.{n}" for n in range(len(steps))]
    script.write_text("".join(f"{{ {step.body}}} > {file} 2>&1 < /dev/null\necho $? > {file}.code\n"
                              for step, file in zip(steps, done)))
    subprocess.run([*prefix, "bash", script], cwd=cwd or root, env=env, check=False, stdout=subprocess.DEVNULL)
    return [(int(code.read_text()) if (code := Path(f"{f}.code")).exists() else -1,
             f.read_text(errors="replace") if f.exists() else "the session ended before this block") for f in done]


def wrong(block: Block, code: int, printed: str, quiet: bool = True) -> str | None:
    """What is wrong with the result of a block. With quiet, a block without a `text` block prints nothing."""
    if code:
        return f"exit code {code}:\n{printed[-1500:]}"
    if block.expected is None:
        return f"no `text` block shows this output:\n{printed[-1500:]}" if printed and quiet else None
    if not matches(block.expected, printed):
        return f"the page shows another output than this one:\n{printed[-6000:]}"
    return None


def has(root: Path, option: str) -> bool:
    *command, flag = option.split()
    command[0] = str(root / "build/bin" / command[0])
    text = subprocess.run([*command, "--help"], capture_output=True, text=True, check=True).stdout
    return re.search(rf"(?<![\w-]){re.escape(flag)}(?![\w-])", text) is not None


def not_run(block: Block) -> bool:
    """The page says that nobody runs this block, for a reason that we accept."""
    kind, value = block.mark or (None, None)
    if kind == "not run" and value not in NOT_RUN:
        fail(block.where, f"unknown reason not to run a block: {value}")
    return kind == "not run"


def run_page(page: str, tools: list[Path], write: bool) -> int:
    with tempfile.TemporaryDirectory(prefix="hc-docs-") as work:
        root = Path(work).resolve()
        checkout(root, tools)
        steps = []
        for block in blocks(page):
            if not_run(block):
                continue
            kind, value = block.mark or (None, None)
            if kind == "needs" and not has(root, value):
                if MISSING not in read(page):
                    fail(block.where, f"this build has no {value}, and the page does not say \"{MISSING}\"")
            else:
                if kind == "needs" and MISSING in read(page):
                    fail(block.where, f"this build has {value}. Remove \"{MISSING}\" and show the output")
                steps.append(block)
        text = read(page)
        for block, (code, printed) in reversed(list(zip(steps, session(root, steps)))):
            printed = printed.replace(str(root), "/path/to/hairy-cairo")
            problem = wrong(block, code, printed, quiet=page not in REFERENCE)
            if write and not code and problem and block.expected is not None and "...\n" not in block.expected:
                text = text[:block.span[0]] + printed + text[block.span[1]:]
            elif problem:
                fail(block.where, problem)
        if write:
            (REPO / page).write_text(text, encoding="utf-8")
        return len(steps)


def path_pages() -> list[str]:
    """The pages in the numbered rows of the first table of docs/guide/README.md, in their order."""
    rows = re.findall(r"^\| \d+ \| (.*?) \|", read(PATH), re.M)
    return [f"docs/guide/{name}" for row in rows for name in re.findall(r"\]\(([\w-]+\.md)\)", row)]


def run_path(tools: list[Path]) -> int:
    """Each page works alone. Here they share one shell, so a page also has to lead back to where the next one starts."""
    pages = path_pages()
    if not {"docs/guide/certify-a-contract.md", "docs/guide/optimize.md", "docs/guide/ci.md"} <= set(pages):
        fail(PATH, "the first table does not list the pages of the path for a contract")
    steps = [block for page in pages for block in blocks(page) if not not_run(block)]
    with tempfile.TemporaryDirectory(prefix="hc-docs-") as work:
        root = Path(work).resolve()
        checkout(root, tools)
        for block, (code, printed) in zip(steps, session(root, steps)):
            if problem := wrong(block, code, printed.replace(str(root), "/path/to/hairy-cairo")):
                fail(PATH, f"after the pages before it, {block.where} fails. {problem}")
                break
    return len(steps)


def run_workflow(page: str, tools: list[Path]) -> int:
    """The step of a CI example that uses hc, with the directories that its other steps make."""
    name, projects, report, result = WORKFLOWS[page]
    step = re.search(rf"- name: {name}\n.*?run: \|\n((?: {{10}}[^\n]*\n)+)", read(page), re.S)
    with tempfile.TemporaryDirectory(prefix="hc-docs-") as work:
        root = Path(work).resolve()
        checkout(root / "hairy-cairo", tools)
        for directory, example in projects.items():
            shutil.copytree(REPO / EXAMPLES / example, root / directory)
            # The file that the page tells the reader to add.
            (root / directory / "reviewed.txt").touch()
        script = "set -e\n" + re.sub(r"^ {10}", "", step[1], flags=re.M)
        env = {k: v for k, v in os.environ.items() if not k.startswith("HC_")} | {"GITHUB_STEP_SUMMARY": str(root / "summary.md")}
        done = subprocess.run(["bash", "-c", script], cwd=root, env=env, capture_output=True, text=True)
        if done.returncode or not (root / report).exists() or json.loads((root / report).read_text())["result"] != result:
            fail(page, f"exit code {done.returncode}:\n{done.stdout}{done.stderr}")
    return 1


def commands() -> None:
    """Every command of the help has one row on the page about their state."""
    page, source = "docs/reference/command-status.md", read("rs/hc-cli/src/help.rs")
    groups = re.search(r"const GROUPS.*?\n\];", source, re.S)[0]
    known = re.findall(r'"([a-z-]+)"', groups)
    if not {"certify", "same", "version"} <= set(known):
        fail("tools/test_docs.py", "cannot read the commands from help.rs")
    rows = [line.split("|")[1:3] for line in read(page).splitlines() if re.match(r"\| \[?`hc ", line)]
    listed = [name for first, _ in rows for name in re.findall(r"`hc ([a-z-]+)`", first)]
    for name in sorted(set(known) ^ set(listed)):
        fail(page, f"hc {name} is " + ("missing" if name in known else "no command"))
    for first, state in rows:
        if not re.search(r"`(usable|partial|internal)`", state):
            fail(page, f"{first.strip()} has no state")


def versions() -> None:
    """The CI example installs the toolchains that the installation page names."""
    for page in WORKFLOWS:
        for version in re.findall(r"(?:toolchain install|install ghc|install cabal) (?:[\w/-]+:)?v?(\d[\d.]+)", read(page)):
            if version not in read("docs/guide/install.md"):
                fail(page, f"docs/guide/install.md does not name the version {version}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    selection = Selection(parser, [*GUIDE, *REFERENCE, *WORKFLOWS])
    parser.add_argument("--write", action="store_true", help="replace the coverage numbers and the printed output")
    parser.add_argument("--run", nargs="+", type=lambda text: Path(text).resolve(), metavar="TOOL")
    args = parser.parse_args()
    selection.read(args.only)
    if args.only and not args.run:
        parser.error("--only names pages for --run. The other tests are quick and always check everything")
    if json.loads(RECORD.read_text())["cairo"] != UPSTREAM_VERSION:
        fail(RECORD.relative_to(REPO), "the record is for another version of Cairo")
    if args.run:
        def run(page: str) -> int:
            if page == PATH:
                # With --write, the pages can change while this runs. Their own test then shows what is left.
                return 0 if args.write else run_path(args.run)
            return run_workflow(page, args.run) if page in WORKFLOWS else run_page(page, args.run, args.write)

        # Each page has a directory of its own. The errors are printed in the order of the pages.
        count = sum(Pool().map(run, selection.chosen))
        errors.sort(key=lambda text: selection.groups.index(text.split(":")[0]) if text.split(":")[0] in selection.groups else -1)
        summary = f"docs: {count} blocks of commands on {len(GUIDE + REFERENCE)} pages gave the output shown"
    else:
        coverage(args.write)
        words()
        commands()
        versions()
        for page in GUIDE + REFERENCE:
            for block in blocks(page):
                not_run(block)
        summary = f"docs: {links()} links, the coverage numbers and the words of the report are correct"
    for text in errors:
        print(f"error: {text}", file=sys.stderr)
    if not errors:
        selection.summary(summary)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
