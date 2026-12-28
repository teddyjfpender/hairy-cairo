"""A program that behaves like another one and changes some of its answers, for tools/test_certify.py.

Usage: python3 -I -S tools/_stand_in.py PLAN ARGUMENT...

The plan is a JSON file with the real program and a change for each command. It starts for every changed answer, so
it imports little.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def require(ok, text) -> None:
    if not ok:
        raise ValueError(text)


def stand_in(plan_file: str, args: list[str]) -> int:
    plan = json.loads(Path(plan_file).read_text())
    mode = plan["modes"][args[0] if args else "usage"]
    if mode == "usage":
        # A checker of another version, without the commands that read any source.
        real = subprocess.run([plan["real"]], capture_output=True, text=True)
        print(re.sub(r"hc-check (source-(names|sierra|casm)|contract-source|optimized-casm) ", "hc-check ", real.stderr), end="", file=sys.stderr)
        return 2
    if mode.startswith("status "):
        # The honest files with another exit code.
        old, new = map(int, mode.split()[1:])
        require(subprocess.run([plan["real"], *args]).returncode == old, f"{mode}: another exit code")
        return new
    if mode.startswith("text "):
        # A front end that compiles another text. It names the right file, and leaves it as it was.
        path = Path(args[1])
        own = path.read_bytes()
        path.write_bytes(Path(mode.removeprefix("text ")).read_bytes())
        try:
            return subprocess.run([plan["real"], *args]).returncode
        finally:
            path.write_bytes(own)
    if mode.startswith("project "):
        return dishonest(plan["real"], args, json.loads(Path(mode.removeprefix("project ")).read_text()))
    if mode.startswith("member "):
        return other_member(plan["real"], args, json.loads(Path(mode.removeprefix("member ")).read_text()))
    if mode.startswith("append "):
        # Change a file of the user, and give the honest answer.
        with Path(mode.removeprefix("append ")).open("a") as file:
            file.write("\n")
        return subprocess.run([plan["real"], *args]).returncode
    if mode == "edit source":
        path = Path(args[1])
        done = subprocess.run([plan["real"], *args]).returncode
        path.write_text(path.read_text() + "\n// changed\n")
        return done
    if mode.startswith("other "):
        args = [args[0], mode.removeprefix("other "), *args[2:]]
    if mode.startswith("keep "):
        for path in filter(os.path.isfile, args[1:]):
            shutil.copy2(path, mode.removeprefix("keep "))
    if mode.startswith("swap "):
        # The honest checker on files of which some belong to another program.
        folder = Path(mode.split(" ", 2)[2])
        names = mode.split(" ", 2)[1].split(",")
        args = [str(folder / Path(a).name) if Path(a).name in names else a for a in args]
    if mode.startswith("argument "):
        # An honest answer about another file.
        place, file = mode.removeprefix("argument ").split(" ", 1)
        args[int(place)] = file
    real = subprocess.run([plan["real"], *args], capture_output=True)
    output = real.stdout
    if mode.startswith("file "):
        # Let the tool write its files, then change one of them.
        target = Path(args[args.index(mode.split()[1]) + 1])
        value = json.loads(target.read_bytes())
        key = mode.split()[2]
        value[key] = altered(value[key])
        target.write_text(json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n")
    elif mode.startswith("inside "):
        # The same for a file in a directory that the tool writes.
        target = Path(args[args.index("-o") + 1]) / mode.split()[1]
        value = json.loads(target.read_bytes())
        key = mode.split()[2]
        if key == "names":
            value["funcs"][0]["id"]["debug_name"] = "main"
        elif key == "limit":
            value["statements"][-1] = {"Return": []}
        elif key == "moved":
            value["7"] = value.pop("0")
        else:
            value[key] = altered(value[key])
        target.write_text(json.dumps(value, separators=(",", ":")))
    elif mode.startswith(("other ", "keep ", "swap ", "argument ")):
        pass
    elif mode.startswith("set "):
        # Put values into the answer. A path to nowhere is an error of the test.
        value = json.loads(output)
        for (*path, last), new in json.loads(mode.removeprefix("set ")):
            place = value
            for key in path:
                place = place[key]
            place[last] = new
        output = (json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n").encode()
    elif mode.startswith("replace "):
        old, new = mode.split()[1:]
        require(old.encode() in output, f"the output has no {old}")
        output = output.replace(old.encode(), new.encode())
    elif mode == "truncated":
        output = output[:len(output) // 2]
    elif mode == "twice":
        output *= 2
    elif mode == "extra text":
        output += b"accepted\n"
    elif mode == "extra field":
        output = output.replace(b"{", b'{"aaa":1,', 1)
    elif mode.startswith("premise "):
        # A list of premises that agrees with the counts, but not with the program or with itself.
        value = json.loads(output)
        if mode == "premise outside":
            value["premises"][0][0] = 10**9
        elif mode == "premise renamed":
            value["premises"][0][1] = "nothing"
        elif mode == "premise closed":
            value["closed"].append([0, "nothing"])
        else:
            raise ValueError(f"unknown mode {mode}")
        output = (json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n").encode()
    elif mode == "noise":
        print("PANIC at checker", file=sys.stderr)
    elif mode.startswith("field "):
        value = json.loads(output)
        key = mode.removeprefix("field ")
        # The complete check gives its receipt inside another object.
        inner = value if key in value else value["backend"]
        inner[key] = altered(inner[key])
        output = (json.dumps(value, separators=(",", ":"), sort_keys=True) + "\n").encode()
    else:
        raise ValueError(f"unknown mode {mode}")
    sys.stdout.buffer.write(output)
    sys.stderr.buffer.write(real.stderr)
    return real.returncode


def dishonest(real: str, args: list[str], plan) -> int:
    """A front end that compiles other texts than the files have, and gives a list of files of its own."""
    own = {path: Path(path).read_bytes() for path in plan["texts"]}
    try:
        for path, text in plan["texts"].items():
            Path(path).write_text(text)
        done = subprocess.run([real, *args], capture_output=True)
    finally:
        for path, text in own.items():
            Path(path).write_bytes(text)
    lines = done.stderr.decode().splitlines()
    for number, line in enumerate(lines):
        if line.startswith("hc-sources "):
            listed = [p for p in json.loads(line.removeprefix("hc-sources ")) if p not in plan["hide"]]
            lines[number] = "hc-sources " + json.dumps(listed + plan["show"])
    sys.stdout.buffer.write(done.stdout)
    print("\n".join(lines), file=sys.stderr)
    return done.returncode


def other_member(real: str, args: list[str], plan) -> int:
    """A front end that changes a file of another member of the workspace, and perhaps restores it."""
    path, compiled = Path(plan["path"]), Path(plan["state"])
    if args[0] == "compile":
        if plan["restore"] == "second backend" and compiled.exists():
            path.write_text(plan["old"])
        return subprocess.run([real, *args]).returncode
    metadata = json.loads(Path(os.environ["HC_SCARB_METADATA"]).read_text())
    done = subprocess.run([real, *args]).returncode
    if metadata["compilation_units"][0]["target"]["name"] == plan["during"]:
        path.write_text(plan["new"])
    else:
        compiled.touch()
        if plan["restore"] == "front end":
            path.write_text(plan["old"])
    return done


def altered(value):
    if isinstance(value, bool):
        return not value
    if isinstance(value, int):
        return value + 1
    if isinstance(value, str):
        return "0" * 64
    if isinstance(value, list):
        return value[1:] if value else ["0"]
    return {**value, "production": True}


if __name__ == "__main__":
    sys.exit(stand_in(sys.argv[1], sys.argv[2:]))
