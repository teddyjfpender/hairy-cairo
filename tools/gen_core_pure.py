"""Write rs/hc-cli/src/gas/advise/core_pure.txt: core functions that cannot touch storage.

Usage: python3 -I tools/gen_core_pure.py HC_ORACLE [--check]

`hc advise` finds functions by name. It has the source of the project and not of the core library, so it
needs a list of names that are safe. A name is in the list if this holds for every function of the core
library with that name:

  * It has no generic parameters, and neither has its impl or trait. A generic function can call code of
    the project through an impl.
  * No function that it can reach, by name, makes a system call that reads or writes storage, that runs
    other code, or that emits an event or sends a message. It calls no `read` and no `write`.

Names such as `len` and `next` also belong to vectors in storage. A file that never says "storage" cannot have
one of these, so there the name means the other functions.

`--check` compares the file with the pinned core library and writes nothing.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION  # noqa: E402

LIST = REPO / "rs/hc-cli/src/gas/advise/core_pure.txt"
FUNCTIONS = ("FunctionWithBody", "TraitItemFunction", "ItemExternFunction")
GENERIC = "WrappedGenericParamList"
# `system` in effects.rs treats the same ones as an effect. An event or a message is one, because a call that
# makes one cannot be left out.
SYSTEM = {f"{name}_syscall" for name in ("storage_read", "storage_write", "call_contract", "library_call", "deploy",
                                         "meta_tx_v0", "replace_class", "emit_event", "send_message_to_l1")}


class Tree:
    """One file of the output of `hc-oracle syntax`."""

    def __init__(self, path: Path, rows: list, kinds: list[str]) -> None:
        self.text, self.rows, self.kinds = path.read_bytes(), rows, kinds
        self.of_storage = path.stem.startswith("storage") or "storage" in path.parent.parts
        self.sees_storage = b"storage" in self.text.lower()
        self.children: list[list[int]] = [[] for _ in rows]
        self.parent: list[int | None] = [None] * len(rows)
        open_: list[list[int]] = []
        for at, (_, _, _, count) in enumerate(rows):
            while open_ and open_[-1][1] == 0:
                open_.pop()
            if open_:
                self.parent[at] = open_[-1][0]
                self.children[open_[-1][0]].append(at)
                open_[-1][1] -= 1
            open_.append([at, count])

    def kind(self, at: int) -> str:
        return self.kinds[self.rows[at][0]]

    def part(self, at: int) -> str:
        _, start, end, _ = self.rows[at]
        return self.text[start:end].decode()

    def child(self, at: int, kind: str) -> int | None:
        return next((one for one in self.children[at] if self.kind(one) == kind), None)

    def inside(self, at: int):
        todo = [at]
        while todo:
            one = todo.pop()
            yield one
            todo.extend(reversed(self.children[one]))

    def around(self, at: int):
        while (at := self.parent[at]) is not None:
            yield at


def calls(tree: Tree, function: int) -> set[str]:
    """Names of all functions that a function calls. In a macro, every name before a bracket counts."""
    found = set()
    leaves = [at for at in tree.inside(function) if not tree.children[at]]
    for at, after in zip(leaves, leaves[1:]):
        if tree.kind(at) == "TerminalIdentifier" and tree.part(after) in ("(", "::<"):
            found.add(tree.part(at))
    for at in tree.inside(function):
        if tree.kind(at) == "ExprFunctionCall":
            path = tree.child(at, "ExprPath")
            names = [tree.part(one) for one in tree.inside(path) if tree.kind(one) == "PathSegmentSimple"]
            generic = [one for one in tree.inside(path) if tree.kind(one) == "PathSegmentWithGenericArgs"]
            names += [tree.part(tree.child(one, "TerminalIdentifier")) for one in generic]
            found.update(names)
    return found


def read(oracle: str, source: Path) -> list[Tree]:
    files = sorted(path for path in source.rglob("*.cairo") if "test" not in path.stem.split("_"))
    with tempfile.TemporaryDirectory() as scratch:
        names, out = Path(scratch, "files.json"), Path(scratch, "syntax.json")
        names.write_text(json.dumps([str(path) for path in files]))
        subprocess.run([oracle, "syntax", str(names), "-o", str(out)], check=True)
        parsed = json.loads(out.read_text())
    if any(one["broken"] for one in parsed["files"]):
        sys.exit("gen_core_pure: a file of the core library cannot be read")
    return [Tree(path, one["nodes"], parsed["kinds"]) for path, one in zip(files, parsed["files"])]


def pure(trees: list[Tree]) -> list[str]:
    functions: list[tuple[Tree, str, set[str]]] = []
    generic: set[str] = set()
    for tree in trees:
        for at in range(len(tree.rows)):
            if tree.kind(at) not in FUNCTIONS:
                continue
            declaration = tree.child(at, "FunctionDeclaration") or at
            name = tree.part(tree.child(declaration, "TerminalIdentifier"))
            functions.append((tree, name, calls(tree, at) - {name}))
            if any(tree.child(one, GENERIC) is not None for one in [at, declaration, *tree.around(at)]):
                generic.add(name)
    names = {name for _, name, _ in functions}
    elsewhere = {name for tree, name, _ in functions if not tree.of_storage}
    if missing := SYSTEM - names:
        sys.exit(f"gen_core_pure: the core library has no {', '.join(sorted(missing))}")
    # The second set is what a file without storage can reach.
    impure, reached = {"read", "write", *SYSTEM}, {"read", "write", *SYSTEM}
    done = False
    while not done:
        done = True
        for tree, name, called in functions:
            if name in impure and (name in reached or tree.of_storage):
                continue
            if called & (impure if tree.sees_storage else reached):
                done = False
                impure.add(name)
                if not tree.of_storage or name not in elsewhere:
                    reached.add(name)
    return sorted(names - impure - generic)


def main() -> None:
    oracle = str(Path(sys.argv[1]).resolve())
    default = Path.home() / f".cache/hairy-cairo/cairo-{UPSTREAM_VERSION}/corelib/src"
    source = Path(os.environ.get("HC_CORELIB", default))
    text = "\n".join(pure(read(oracle, source))) + "\n"
    if "--check" not in sys.argv[2:]:
        LIST.write_text(text)
        print(f"wrote {len(text.split())} names")
    elif LIST.read_text() != text:
        sys.exit("gen_core_pure: the list is not the one that the core library gives. Run the tool")
    else:
        print(f"gen_core_pure: {len(text.split())} core functions cannot touch storage")


if __name__ == "__main__":
    main()
