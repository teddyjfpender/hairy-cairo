"""Check that docs/spec/30-claims-of-commands.md explains every claim of these commands.

Usage: python3 -I tools/test_claims.py [--list COMMAND]

The commands are `hc gas`, `advise`, `bound`, `op`, `rule`, `same`, `diff`, `upgrade-check`, `review`, `optimize`, `verify` and `run`. This
needs no build. It reads the text in their source code, and the words that the pages of a command share:

  * each word of CLAIM in a printed text is part of code in the first column of the command's table, or of
    the table for all commands. So a new claim, or a claim word more in an old sentence, fails here
  * a field or a word of the JSON report that has a claim word in its name stands there as it is, and each
    other field stands there or in the list of the fields without a claim
  * code in the first column that no command prints any more fails too
  * the files, functions and theorems in the third column exist, and a row with `proved` names a theorem
  * the table of the exit codes has a code exactly if the source of the command uses it
  * each command that writes a report in the common form has a table
  * an option in a printed text is one of `hc` or of FOREIGN, and one in a row is one of the command

`…` stands for a value in a sentence. The text of an error is not checked: it comes in place of a report.
`--list` prints what the command can print with a claim word, and marks what no table explains.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO  # noqa: E402

PAGE = "docs/spec/30-claims-of-commands.md"
SOURCE = REPO / "rs/hc-cli/src"
ALL = "All commands"
PLAIN = "Fields without a claim"
# The words of docs/reference/conventions.md, and `-` for a text that is no result.
BASIS = {"proved", "measured", "compared", "estimated", "reported", "unknown", "-"}
# The heading of a table, and the code that prints what it explains.
COMMANDS = {
    "hc gas and hc gas diff": ["gas/*.rs"],
    "hc advise": ["gas/advise/*.rs"],
    "hc bound": ["gas/bound/*.rs"],
    "hc op": ["op/*.rs", "engine/lab/worth.rs"],
    "hc rule": ["engine/lab/[!w]*.rs", "smt.rs"],
    "hc same": ["same/*.rs"],
    "hc diff": ["diff/*.rs", "lines.rs"],
    "hc upgrade-check": ["upgrade/*.rs"],
    "hc review": ["review/*.rs"],
    "hc facts and hc panics": ["facts/*.rs"],
    "hc run": ["run.rs"],
    "hc optimize and hc verify": ["engine/*.rs"],
}
SHARED = ["report.rs", "exit.rs", "fresh.rs", "summary.rs"]
# Options of clap, Starknet Foundry and Scarb in the texts.
FOREIGN = {"--help", "--tracked-resource", "--save-trace-data", "--gas-report"}
# The receipt of `hc-check gas-limit`, which `hc bound` prints.
RECEIPT = "checker/HairyCairoChecker/Gas/Limit.lean"

CLAIM = re.compile(
    r"prov(?:e|ed|es|en|ing|ably)|proofs?|theorems?|certif\w*|verif\w*|guarantee\w*|sound\w*|correct"
    r"|measure[ds]?|measurements?|compared?|estimate[ds]?|reported|unknown|assum\w*|checked"
    r"|equal|same|identical|differs?|different|difference|agree[ds]?|unchanged"
    r"|limits?|most|least|never|always|every|all|nothing|none|cannot"
    r"|sav(?:e|es|ed|ing|ings)|less|fewer|cheaper|cheapest|dearer|dearest|smallest|largest"
    r"|no (?:changes?|path|input|honest|class|program|entry point|gas|shipped|counterpart)|fits?|costs? (?:no|several)|harmless|as before"
    r"|safe|safety|unsafe|wrong|dishonest|accept(?:s|ed)?|refused|complete|finding|decided", re.I)
WORD = re.compile(rf"(?<![A-Za-z])(?:{CLAIM.pattern})(?![A-Za-z])", re.I)
# Formats, and names of programs, files, options and operations.
NAMES = re.compile(r"[\w/-]+/v\d|sierra-same|class-differ|gas-limit|limits\.json|--save-trace-data"
                   r"|withdraw_gas_all|safe_divmod|Quot\.sound|into try_into .*")
# Calls whose text is an error or a panic.
ERRORS = {"bail!", "ensure!", "anyhow!", "context", "with_context", "expect", "panic!", "assert!", "debug_assert!",
          "Unsupported", "Problem::new", "No::new", "No::because"}
TOKEN = re.compile(r"""(?P<help>///[^\n]*)|//[^\n]*|/\*.*?\*/|\bpub\b(?:\([^)]*\))?"""
                   r"""|\#!?\[(?:[^\[\]]|\[[^\[\]]*\])*\]|b?r(?P<hash>\#*)"(?P<raw>.*?)"(?P=hash)"""
                   r"""|b?"(?P<text>(?:\\.|[^"\\])*)"|b?'(?:\\[^\n]{1,9}?|[^\\'])'"""
                   r"""|(?P<open>[(\[{])|(?P<close>[)\]}])|(?P<name>[A-Za-z_][\w:]*!?)|\s+|(?P<other>.)""", re.S)

errors: list[str] = []


def fail(where, text) -> None:
    errors.append(f"{where}: {text}")


def plain(text: str) -> str:
    """A text as a reader sees it, with `…` for each value."""
    text = re.sub(r"\\\n\s*", "", text)
    text = text.replace("\\n", " ").replace('\\"', '"').replace("\\\\", "\\").replace("{{", "\0").replace("}}", "\1")
    text = re.sub(r"\{[^{}]*\}", "…", text).replace("\0", "{").replace("\1", "}")
    # Code and columns, which the table here cannot show.
    text = text.replace("`", "").replace("|", " ")
    return " ".join(text.split())


def tested(text: str) -> str:
    """The code without its unit tests, which stand at the end of a file."""
    return re.split(r"^#\[cfg\(test\)\]\s*(?:pub(?:\([^)]*\))? )?mod \w+ \{", text, maxsplit=1, flags=re.M)[0]


def texts(source: str) -> set[str]:
    """The texts in Rust code that a report or `--help` can print."""
    found, stack, last = set(), [], ""
    lines: list[str] = []
    for token in TOKEN.finditer(tested(source)):
        kind = token.lastgroup
        if token["help"] is not None:
            lines.append(token["help"][3:].strip())
            continue
        text = token["raw"] if token["raw"] is not None else token["text"]
        if text is not None:
            if not ERRORS.intersection(stack):
                found.add(plain(text))
            last = ""
        elif kind == "open":
            stack.append(last)
            last = ""
        elif kind == "close":
            if stack:
                stack.pop()
            last = ""
        elif kind == "name":
            # Comments on the options of a command are its help, and those on its functions are not.
            if lines and stack and stack[-1] == "Options":
                found.add(plain(" ".join(lines)))
            lines = []
            last = token["name"] if last != "impl" else "impl"
        elif token["other"]:
            last = last if token["other"] in "!." else ""
    return {text for text in found if text and not NAMES.fullmatch(text)}


def fields(source: str) -> set[str]:
    """The names of JSON fields that Rust code writes."""
    code = tested(source)
    return {*re.findall(r'"([a-z]\w*)":', code), *re.findall(r'\["([a-z]\w*)"\] = ', code)}


def named(text: str) -> bool:
    """A field or a word of a report, and no sentence."""
    return re.fullmatch(r"[A-Za-z0-9_-]+", text) is not None


def claims(text: str) -> list[re.Match]:
    return list(WORD.finditer(text))


def rest(text: str, known: set[str]) -> list[str]:
    """The claim words of a text that nothing in `known` explains."""
    if named(text):
        return [] if text in known or not claims(text) else [text]
    covered: set[int] = set()
    for part in known:
        if named(part):
            continue
        at = text.find(part)
        while at >= 0:
            covered.update(range(at, at + len(part)))
            at = text.find(part, at + 1)
    return [word[0] for word in claims(text) if not covered.issuperset(range(*word.span()))]


def tables(page: str) -> dict[str, list[list[str]]]:
    """The rows of each table, by the heading above it."""
    out: dict[str, list[list[str]]] = {}
    title = ""
    for line in page.splitlines():
        if line.startswith("## "):
            title = line[3:].replace("`", "").strip()
        elif line.startswith("| ") and not re.match(r"\| (?:---|Text \|)", line):
            out.setdefault(title, []).append([cell.strip() for cell in line.strip("| ").split(" | ")])
    return out


def codes(cell: str) -> list[str]:
    return [" ".join(code.split()) for code in re.findall(r"`([^`]+)`", cell)]


def inline(title: str) -> str:
    """The options of these commands that stand in main.rs, as the source of a struct."""
    source = (SOURCE / "main.rs").read_text()
    found = [re.search(rf"^    {part.split()[1].capitalize()} {{\n(.*?)^    }},", source, re.M | re.S)
             for part in title.split(" and ")]
    return "".join(f"struct Options {{\n{block[1]}}}\n" for block in found if block)


def printed() -> dict[str, set[str]]:
    """What each command can print. `hc gas diff` is a part of `hc gas`."""
    found = {}
    # Between the help and the name of a command there can be an attribute.
    helps = dict(re.findall(r"((?:^ *///[^\n]*\n)+)(?:^ *#\[command\([^\]]*\)\]\n)? *(\w+) ?[({]", (SOURCE / "main.rs").read_text(), re.M))
    helps = {re.sub(r"\B(?=[A-Z])", "-", name).lower(): " ".join(re.sub(r"^ *///", "", text, flags=re.M).split()) for text, name in helps.items()}
    for title, patterns in COMMANDS.items():
        files = [file for pattern in patterns for file in sorted(SOURCE.glob(pattern))]
        found[title] = set().union(texts(inline(title)), *(texts(file.read_text()) for file in files))
        for name in {part.split()[1] for part in title.split(" and ")}:
            if not files or name not in helps:
                fail(PAGE, f"cannot find the source or the help of hc {name}")
            found[title].add(plain(helps.get(name, "")))
    lean = (REPO / RECEIPT).read_text()
    receipt = re.findall(r'"([^"\n]+)"', lean[lean.index("let assumptions := ["):])
    found["hc bound"] |= {text for text in receipt if not named(text) and "/v1" not in text}
    found[ALL] = set().union(*(texts((SOURCE / name).read_text()) for name in SHARED))
    return found


def theorem(code: str) -> bool:
    """Whether a Lean file declares a name. Nested namespaces count as one."""
    last = code.rsplit(".", 1)[1]
    for file in [*(REPO / "spec").glob("HairyCairoSpec/**/*.lean"), *(REPO / "checker").glob("HairyCairoChecker/**/*.lean")]:
        text = file.read_text(encoding="utf-8")
        if last not in text:
            continue
        for name in re.findall(rf"^(?:theorem|def|structure) ((?:\w+\.)*{re.escape(last)})\b", text, re.M):
            spaces = re.findall(r"^namespace ([\w.]+)", text, re.M)
            if any(code in (f"{space}.{name}", f"{spaces[0]}.{space}.{name}") for space in spaces):
                return True
    return False


def evidence(cell: str) -> None:
    """Every file, function and theorem that a row names must exist."""
    for code in codes(cell):
        if re.fullmatch(r"[\w./-]+/[\w.-]+\.\w+(?: \w+)?", code):
            name, _, function = code.partition(" ")
            file = REPO / name if (REPO / name).exists() else SOURCE / name
            if not file.is_file():
                fail(PAGE, f"no file {name}")
            elif function and not re.search(rf"\b(?:fn|def|const|struct|enum) {function}\b", file.read_text()):
                fail(PAGE, f"{name} has no {function}")
        elif code.startswith("HairyCairo") and not theorem(code):
            fail(PAGE, f"Lean has no {code}")


def check(page: str, found: dict[str, set[str]]) -> int:
    rows = tables(page)
    known = {title: {code for row in rows.get(title, []) for code in codes(row[0])} for title in found}
    for title, list_ in found.items():
        for text in sorted(list_):
            if missing := rest(text, known[title] | known[ALL]):
                fail(PAGE, f"no table explains {', '.join(sorted(set(missing)))} under \"{title}\" in \"{text}\"")
        for code in sorted(known[title]):
            some = set().union(*found.values()) if title == ALL else list_
            if not any(code == text or not named(code) and code in text for text in some):
                fail(PAGE, f"\"{title}\" explains \"{code}\", and nothing prints it")
    for title, list_ in rows.items():
        for row in list_:
            if title in found and len(row) != 4:
                fail(PAGE, f"a row of \"{title}\" has {len(row)} columns: {row[0]}")
            elif title in found:
                evidence(row[2])
                if row[1] not in BASIS:
                    fail(PAGE, f"no basis has the name {row[1]}: {row[0]}")
                if title != ALL and row[1] == "proved" and not any(code.startswith("HairyCairo") for code in codes(row[2])):
                    fail(PAGE, f"a proved row of \"{title}\" names no theorem: {row[0]}")
    return sum(map(len, known.values()))


def options(sources: list[str]) -> set[str]:
    """The long options that this code declares."""
    out = set()
    for source in sources:
        for args, field in re.findall(r"#\[arg\(([^\]]*)\)\]\s*(?:pub(?:\([^)]*\))?\s+)?(\w+):", tested(source)):
            if long := re.search(r"\blong\b(?:\s*=\s*\"([\w-]+)\")?", args):
                out.add("--" + (long[1] or field.replace("_", "-")))
    return out


def named_options(page: str, found: dict[str, set[str]]) -> None:
    """A text or a row must not name an option that has another name now."""
    known = options([file.read_text() for file in SOURCE.rglob("*.rs")])
    for title, texts_ in found.items():
        # A text without a space is an argument for another program.
        for text in sorted(text for text in texts_ if " " in text):
            for name in sorted({*re.findall(r"(?<![\w-])--[a-z][a-z-]+", text)} - known - FOREIGN):
                fail("rs/hc-cli/src", f"{title} prints {name}, which is no option: \"{text}\"")
    rows = tables(page)
    for title, patterns in COMMANDS.items():
        files = [file for pattern in patterns for file in SOURCE.glob(pattern)]
        files += [*(SOURCE / name for name in SHARED), SOURCE / "gas/mod.rs"]
        own = options([inline(title), *(file.read_text() for file in files)])
        cells = [cell for row in rows.get(title, []) for cell in row[1:]]
        cells += [cell for row in rows.get("Exit codes", []) if row[0].strip("`") in title.split(" and ") for cell in row]
        for name in sorted({name for cell in cells for name in re.findall(r"`(--[a-z][a-z-]+)", cell)} - own):
            if not any(f"hc compile {name}" in cell for cell in cells):
                fail(PAGE, f"{title} has no option {name}")


def json_fields(page: str) -> None:
    """Each field is in a table, or in the list of the fields that state no result."""
    text = page.partition(f"\n## {PLAIN}\n")[2].partition("\n## ")[0]
    neutral = {code for code in codes(text) if named(code)}
    rows, every = tables(page), set()
    for title, patterns in COMMANDS.items():
        files = [SOURCE / name for name in SHARED] + [file for pattern in patterns for file in SOURCE.glob(pattern)]
        found = set().union(*(fields(file.read_text()) for file in files))
        known = {code for name in (title, ALL) for row in rows.get(name, []) for code in codes(row[0])}
        every |= found
        if missing := sorted(found - known - neutral):
            fail(PAGE, f"no table explains the fields of \"{title}\": {', '.join(missing)}")
    if gone := sorted(neutral - every):
        fail(PAGE, f"no command writes {', '.join(gone)}")
    if wrong := sorted(name for name in neutral if claims(name.replace("_", " "))):
        fail(PAGE, f"these fields state a claim, and need a row: {', '.join(wrong)}")


def exits(page: str) -> None:
    """The table of the exit codes has every command, and `-` for a code that its source does not use."""
    rows = {row[0].strip("`"): row[1:] for row in tables(page).get("Exit codes", []) if row[0].startswith("`")}
    for title, patterns in COMMANDS.items():
        code = "".join(tested(file.read_text()) for pattern in patterns for file in SOURCE.glob(pattern))
        both = ("FINDING|Verdict::Finding|No::because", "UNKNOWN|Verdict::Unknown|Failure::error|Code::Unsupported")
        uses = [re.search(rf"\b(?:{name})\b", code) is not None for name in both]
        names = title.split(" and ")
        if missing := [name for name in names if len(rows.get(name, [])) != 3]:
            fail(PAGE, f"the table of the exit codes has no row with four columns for {', '.join(missing)}")
            continue
        for number, column, used in zip((1, 3), (1, 2), uses):
            if used != any(rows[name][column] != "-" for name in names):
                fail(PAGE, f"{title} {'uses' if used else 'does not use'} the exit code {number}, and the table says otherwise")


def every_command() -> None:
    """A new command with a report needs a table. The report type of all these commands is `Sink`."""
    known = {file for patterns in COMMANDS.values() for pattern in patterns for file in SOURCE.glob(pattern)}
    for file in sorted(SOURCE.rglob("*.rs")):
        if file not in known and re.search(r"= Sink \{", tested(file.read_text())):
            fail("tools/test_claims.py", f"COMMANDS lacks the command of {file.relative_to(REPO)}")


def own_test() -> None:
    """The check must see a new claim."""
    source = """
        /// This comment is not printed, so it can say proved.
        fn f(out: &mut String) -> Result<()> {
            ensure!(ok, "an error is not checked, although it says never");
            let _ = writeln!(out, "  at most {} gas \\
                 for all inputs", number);
            row["later"] = json!({"gas_limit":1, "name": "x"})
        }
        #[derive(clap::Args)]
        struct Options {
            /// Nothing is then
            /// proved.
            #[arg(long)]
            pub(crate) no_check: bool,
        }
        impl Options {
            /// Never printed.
            fn f(&self) {}
        }
        #[cfg(test)]
        mod tests { fn t() { let x = "always safe"; } }
    """
    source = "\n".join(line.removeprefix("        ") for line in source.splitlines())
    if fields(source) != {"later", "gas_limit", "name"}:
        fail("tools/test_claims.py", f"reads the fields {fields(source)}")
    want = {"at most … gas for all inputs", "later", "gas_limit", "name", "x", "Nothing is then proved."}
    if (got := texts(source)) != want:
        fail("tools/test_claims.py", f"reads {got} and not {want}")
    known = {"at most … gas", "gas_limit"}
    for text, missing in [("at most … gas for all inputs", ["all"]), ("at most … gas", []), ("gas_limit", []),
                          ("new_gas_limit", ["new_gas_limit"]), ("at most … gas, and it is safe", ["safe"]),
                          ("the name", []), ("small", [])]:
        if rest(text, known) != missing:
            fail("tools/test_claims.py", f"finds {rest(text, known)} and not {missing} in \"{text}\"")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--list", metavar="COMMAND", help="print the claims of a command, such as `gas`")
    args = parser.parse_args()
    found = printed()
    page = (REPO / PAGE).read_text(encoding="utf-8") if (REPO / PAGE).exists() else ""
    if args.list:
        title = next((title for title in found if args.list in title.split()), ALL)
        rows = tables(page)
        known = {code for name in (title, ALL) for row in rows.get(name, []) for code in codes(row[0])}
        for text in sorted(found[title]):
            if claims(text):
                print("  " if not rest(text, known) else "? ", text, sep="")
        return 0
    own_test()
    every_command()
    count = check(page, found)
    exits(page)
    named_options(page, found)
    json_fields(page)
    for text in errors:
        print(f"error: {text}", file=sys.stderr)
    if not errors:
        print(f"claims: {count} texts of {len(COMMANDS)} commands are explained, and each one is still printed")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
