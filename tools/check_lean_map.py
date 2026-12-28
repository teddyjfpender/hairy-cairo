#!/usr/bin/env python3
"""Check docs/reference/lean-map.md and docs/reference/proofs.md against the Lean code.

    tools/check_lean_map.py          folders, files, names and imports, from the text of the files (part of `make lint`)
    tools/check_lean_map.py --lean   Lean also looks up each name, and it has to be a theorem (part of `make test-lean`)

The page has one section `### PACKAGE: FOLDER` for each folder of spec/HairyCairoSpec and checker/HairyCairoChecker, a
line "Rests on:" with folders that it imports, and a list of theorems with their files. On the page about proofs, each block of
Lean is a part of a file, and each name in the table of lemmas is in a file of its row. Nothing checks the sentences.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO  # noqa: E402

PAGE, PROOFS = "docs/reference/lean-map.md", "docs/reference/proofs.md"
ROOTS = {"spec": "HairyCairoSpec", "checker": "HairyCairoChecker"}
NAME = r"HairyCairo(?:Spec|Checker)(?:\.\w+)+"
LISTED = re.compile(rf"^- `({NAME})` in \[[^\]]+\]\(\.\./\.\./([\w./]+\.lean)\)", re.M)
COMMENT = re.compile(r"/-.*?-/", re.S)


def theorems(text: str) -> set[str]:
    """The full names of the theorems in a file, from its namespaces. Private theorems have no name that others can use."""
    found, scopes = set(), []
    for line in COMMENT.sub(lambda m: "\n" * m[0].count("\n"), text).splitlines():
        if opened := re.match(r"(?:noncomputable )?(namespace|section)\b *(\S*)", line):
            scopes.append(opened[2] if opened[1] == "namespace" else "")
        elif re.match(r"end\b", line) and scopes:
            scopes.pop()
        elif named := re.match(r"(?:@\[[^\]]*\] *)?(?:protected )?theorem (\S+)", line):
            whole = named[1].startswith("_root_.")
            found.add(named[1].removeprefix("_root_.") if whole else ".".join([*filter(None, scopes), named[1]]))
    return found


def folder(module: str) -> str | None:
    parts = module.split(".")
    return parts[1] if len(parts) > 2 else None


def check(page: str) -> list[str]:
    wrong = []
    parts = re.split(r"^### (\w+): (\w+)\n", page, flags=re.M)
    sections = {(parts[i], parts[i + 1]): parts[i + 2] for i in range(1, len(parts), 3)}
    if len(sections) != (len(parts) - 1) // 3:
        wrong.append("a folder has two sections")
    present = {(package, path.name) for package, root in ROOTS.items()
               for path in (REPO / package / root).iterdir() if path.is_dir()}
    wrong += [f"no section for the folder {package}/{ROOTS[package]}/{name}" for package, name in sorted(present - set(sections))]
    wrong += [f"there is no folder {name} in {package}" for package, name in sorted(set(sections) - present)]
    for package, name in sorted(present & set(sections)):
        text = sections[package, name]
        rests = re.search(r"^Rests on: (.*?)\. Used by: \S", text, re.M | re.S)
        if not rests:
            wrong.append(f"{package}: {name} does not say what it rests on and what uses it")
            continue
        imports = {folder(module) for path in (REPO / package / ROOTS[package] / name).rglob("*.lean")
                   for module in re.findall(r"^import (HairyCairo\S+)", path.read_text(encoding="utf-8"), re.M)}
        wrong += [f"{package}: {name} does not import {other}" for other in re.findall(r"`(\w+)`", rests[1]) if other not in imports]
    listed = LISTED.findall(page)
    if len(listed) < len(present):
        wrong.append(f"cannot read the list of theorems: only {len(listed)} found")
    for name, file in listed:
        path = REPO / file
        if not path.is_file() or name not in theorems(path.read_text(encoding="utf-8")):
            wrong.append(f"{file} has no theorem {name}")
    known = {name for name, _ in listed}
    for name in sorted(set(re.findall(rf"`({NAME})`", page)) - known):
        package = "spec" if name.startswith(ROOTS["spec"]) else "checker"
        if not any(name in theorems(path.read_text(encoding="utf-8")) for path in (REPO / package / ROOTS[package]).rglob("*.lean")):
            wrong.append(f"there is no theorem {name}")
    return wrong


def check_proofs(page: str) -> list[str]:
    """The example is the code, and the lemmas are where the page says."""
    files = [path.read_text(encoding="utf-8") for package, root in ROOTS.items() for path in (REPO / package / root).rglob("*.lean")]
    blocks = re.findall(r"^```lean\n(.*?)^```$", page, re.S | re.M)
    wrong = [f"no Lean file has this block:\n{block}" for block in blocks if not any(block in text for text in files)]
    table = re.search(r"^## Lemmas that exist already\n(.*?)^## ", page, re.S | re.M)
    rows = [line for line in table[1].splitlines() if ".lean)" in line] if table else []
    if len(blocks) < 2 or len(rows) < 5:
        wrong.append("cannot read the example or the table of lemmas")
    for row in rows:
        text = "\n".join((REPO / path).read_text(encoding="utf-8") for path in re.findall(r"\]\(\.\./\.\./([\w./]+\.lean)\)", row))
        for name in re.findall(r"`([\w.']+)`", row.split("|")[3]):
            if not re.search(rf"(?:theorem|def|macro) \"?(?:\w+\.)*{re.escape(name)}(?![\w'])", text):
                wrong.append(f"{name} is in no file of its row")
    return wrong


def lean(page: str) -> list[str]:
    names = sorted(set(re.findall(rf"`({NAME})`", page)))
    source = ("import HairyCairoSpec\nimport HairyCairoChecker\nimport Lean\nopen Lean Elab Command\n"
              "run_cmd do\n  for name in [" + ", ".join(f"`{name}" for name in names) + "] do\n"
              "    match (← getEnv).find? name with\n    | some (.thmInfo _) => pure ()\n"
              "    | _ => logError m!\"Lean knows no theorem {name}\"\n")
    done = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], cwd=REPO / "checker", input=source,
                          capture_output=True, text=True, env=os.environ)
    return [] if done.returncode == 0 else (done.stdout + done.stderr).splitlines()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--lean", action="store_true", help="also ask Lean for each name. Needs `make lean`")
    args = parser.parse_args()
    page = (REPO / PAGE).read_text(encoding="utf-8")
    wrong = [f"{PAGE}: {text}" for text in check(page) or (lean(page) if args.lean else [])]
    wrong += [f"{PROOFS}: {text}" for text in check_proofs((REPO / PROOFS).read_text(encoding="utf-8"))]
    for text in wrong:
        print(f"error: {text}", file=sys.stderr)
    if not wrong:
        count = len(set(re.findall(rf"`({NAME})`", page)))
        print(f"lean map: every folder is there, and {count} theorems exist" + (" for Lean" if args.lean else ""))
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
